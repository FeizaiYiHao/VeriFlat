#!/usr/bin/env python3
"""Reconcile same-revision theorem evidence with the exact lexical mutation-pair ledger."""
import argparse
import csv
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path


def read(path):
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def write(path, headers, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(headers)
        out.writerows(rows)


def normalize(path):
    if path.startswith("veriflat_monolith::"):
        return "veriflat_kernel_core::" + path.removeprefix("veriflat_monolith::")
    return path



def bare_defpath(path):
    return re.sub(r"\[[0-9a-f]+\](?=::)", "", path, count=1)


def projected_kernel_field(row):
    """Recognize explicit field projections with the corresponding compiled representation."""
    argument = re.fullmatch(r"(?:&mut )?(?:krnl|self)\.([A-Za-z_][A-Za-z_0-9]*)",
                            row.get("argument_source", ""))
    typ = row.get("mutable_type", "")
    if not argument or not row.get("field_indices") or not typ.startswith("&"):
        return None
    field = argument[1]
    if field == "pt_mp" and "LockedMap<usize, pagetable_concurrent::pagetable_concurrent_spec::PageTableBigLocked," in typ:
        return field
    if field == "pcid_needflush" and "LockedArray2D<cpu::pcid_needflush::PcidNeedFlush," in typ:
        return field
    for size, index in (("4k", 0), ("2m", 1), ("1g", 2)):
        if field == f"allc_{size}_mp" and f"UnLockedMap<usize, allocator::page_allocator::PageAllocator<{index}_usize>>" in typ:
            return field
    return None


def definition_body_roots(thir, roots):
    """Index one monolith's exact local DefIds. External bodies never create cross-crate edges."""
    rows = read(thir)
    names = defaultdict(set)
    body_paths = {}
    for row in rows:
        if row["event"] != "body":
            continue
        definition = row["caller_def_id"]
        path = bare_defpath(row["caller_def_path"])
        if definition.startswith("0:") and path.startswith("veriflat_monolith::"):
            if definition in body_paths and body_paths[definition] != path:
                raise ValueError(f"inconsistent DefPath for local DefId {definition}")
            body_paths[definition] = path
            names[path].add(definition)

    edges = defaultdict(set)
    projections = defaultdict(list)
    for row in rows:
        if row["event"] != "call":
            continue
        caller, callee = row["caller_def_id"], row["callee_def_id"]
        if (body_paths.get(caller) == bare_defpath(row["caller_def_path"])
                and body_paths.get(callee) == bare_defpath(row["callee_def_path_or_call_type"])):
            edges[caller].add(callee)
            field = projected_kernel_field(row)
            if field:
                projections[callee].append((caller, field, row["call_span"]))

    reached = defaultdict(set)
    roots_by_id = defaultdict(set)
    for row in read(roots):
        root_defs = names[row["kernel_def_path"]]
        if len(root_defs) == 1:
            roots_by_id[next(iter(root_defs))].add(row["root_id"])
    for seed, root_ids in roots_by_id.items():
        todo = [seed]
        seen = {seed}
        for definition in todo:
            reached[definition].update(root_ids)
            children = edges[definition] - seen
            seen.update(children)
            todo.extend(sorted(children))
    indexed = {path: next(iter(ids)) for path, ids in names.items() if len(ids) == 1}
    typed = defaultdict(set)
    for path, definition in indexed.items():
        for caller, field, site in projections[definition]:
            for root in reached[caller]:
                typed[path, field].add((root, site.split(" ", 1)[0]))
    return {path: reached[definition] for path, definition in indexed.items()}, typed

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("compiler_audit", type=Path)
    cli.add_argument("named_report", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--payload-report", type=Path)
    cli.add_argument("--monolith-thir", type=Path, help="same-source THIR TSV used by the compiler audit")
    args = cli.parse_args()
    base_meta = json.loads((args.compiler_audit / "metadata.json").read_text())
    named_meta = json.loads((args.named_report / "named-theorem-metadata.json").read_text())
    if base_meta["feature_commit"] != base_meta["lexical_source_commit"] or base_meta["feature_commit"] != named_meta["source_commit"]:
        cli.error("the compiler, lexical and verified theorem evidence must use one source revision")

    lexical = read(args.compiler_audit / "leaf-obligations.tsv")
    transitive, projected = {}, {}
    if args.monolith_thir:
        digest = hashlib.sha256(args.monolith_thir.read_bytes()).hexdigest()
        if digest != base_meta["input_sha256"]["monolith_thir"]:
            cli.error("monolith THIR does not match the compiler audit")
        transitive, projected = definition_body_roots(args.monolith_thir, args.compiler_audit / "roots.tsv")
    named = read(args.named_report / "named-theorem-bindings.tsv")
    if args.payload_report:
        payload_meta = json.loads((args.payload_report / "actor-payload-metadata.json").read_text())
        if payload_meta["source_commit"] != named_meta["source_commit"]:
            cli.error("payload and named evidence must use one source revision")
        for payload in read(args.payload_report / "actor-payload-bindings.tsv"):
            owner = bool(payload["production_direct_owner"] or payload["production_one_level_owner"]
                         or payload["production_two_level_owner"] or payload["production_three_level_owner"])
            named.append({
                "family": payload["family"],
                "raw_declaration": payload["payload_declaration"],
                "method": payload["payload_defpath"].rsplit("::", 1)[-1],
                "raw_defpath": payload["payload_defpath"],
                "theorem_scope": "whole-K carried direct fixture" if owner else "fixture without production owner binding",
                "verified_fixture": payload["fixture"],
                "fixture_call": payload["fixture_payload_site"],
                "fixture_requires": payload["fixture_requires"],
                "typed_production_calls": payload["production_direct_owner"],
                "typed_production_two_hop": ";".join(filter(None, (payload["production_one_level_owner"],
                                                                   payload["production_two_level_owner"],
                                                                   payload["production_three_level_owner"]))),
                "nested_field": payload["nested_field"],
            })
    lexical_keys = set()
    exact = defaultdict(list)
    for leaf in lexical:
        key = leaf["family"], leaf["baseline_definition"], leaf["producer"]
        if key in lexical_keys:
            cli.error(f"duplicate lexical mutation pair: {key}")
        lexical_keys.add(key)
        for path in filter(None, leaf["declaration_bound_def_paths"].split(";")):
            exact[(leaf["family"], leaf["feature_definition"], leaf["producer"], normalize(path))].append(key)

    bindings = defaultdict(list)
    unmatched = []
    for proof in named:
        lookup = proof["family"], proof["raw_declaration"], proof["method"], normalize(proof["raw_defpath"])
        candidates = exact[lookup]
        if len(candidates) == 1 and "erased" not in proof["theorem_scope"]:
            bindings[candidates[0]].append(proof)
        else:
            reason = "source-only tracked operation erased from THIR" if "erased" in proof["theorem_scope"] else (
                "no exact family/declaration/method/DefPath lexical pair" if not candidates else
                "multiple lexical pairs meet exact identity"
            )
            unmatched.append((*lookup, proof["theorem_scope"], proof["verified_fixture"], reason))

    names = ("independent full", "raw-call full", "carried only", "field/adapter only", "unresolved")
    counts = defaultdict(Counter)
    rooted = defaultdict(Counter)
    paired = []
    expanded = Counter()
    for leaf in lexical:
        family, location, operation = leaf["family"], leaf["baseline_definition"], leaf["producer"]
        evidence = bindings[family, location, operation]
        scopes = {p["theorem_scope"] for p in evidence}
        production = leaf["producer_evidence"]
        runtime_full = any(p["theorem_scope"] == "whole-K direct fixture" and
                           (p["typed_production_calls"] or p.get("typed_production_two_hop")) for p in evidence)
        runtime_carry = any(p["theorem_scope"] == "whole-K carried direct fixture" and
                            (p["typed_production_calls"] or p.get("typed_production_two_hop")) for p in evidence)

        if production == "production-whole-contract":
            status = names[0]
        elif runtime_full:
            status = names[1]
        elif runtime_carry or production == "production-whole-section-carry":
            status = names[2]
        elif production in {"production-field-only", "adapter-only-precondition-obligation"}:
            status = names[3]
        else:
            status = names[4]
        counts[family][status] += 1
        if leaf["boot_root_ids"]:
            rooted[family][status] += 1
        if "conditional negative" in scopes or production in {
            "production-whole-guard-obligation", "production-whole-pre-environment-snapshot",
        }:
            counts[family]["conditional pair"] += 1

        # JSON keeps each prerequisite, proof function and resolved call route associated.
        compact = [dict(scope=p["theorem_scope"], fixture=p["verified_fixture"], call=p["fixture_call"],
                        requires=p["fixture_requires"], member=p.get("nested_field", ""),
                        production_calls=p["typed_production_calls"],
                        two_hop=p.get("typed_production_two_hop", "")) for p in evidence]
        strict_roots = set(filter(None, leaf["boot_root_ids"].split(",")))
        body_roots = {root for path in leaf["declaration_bound_def_paths"].split(";")
                      for root in transitive.get(path, ())}
        field_bindings = {binding for path in leaf["declaration_bound_def_paths"].split(";")
                          for binding in projected.get((path, family), ())}
        field_roots = {root for root, _ in field_bindings}
        expanded["strict"] += bool(strict_roots)
        expanded["projected_only"] += bool(field_roots and not strict_roots)
        expanded["supplement_only"] += bool(body_roots and not strict_roots)
        expanded["union"] += bool(strict_roots or body_roots)
        paired.append((family, location, operation, leaf["feature_definition"],
                       leaf["declaration_bound_def_paths"], status, production, leaf["guard"],
                       leaf["adapter_candidates"], leaf["boot_root_ids"],
                       json.dumps(compact, separators=(",", ":")), ",".join(sorted(body_roots)),
                       ",".join(sorted(strict_roots | body_roots)), ",".join(sorted(field_roots)),
                       ";".join(sorted({site for _, site in field_bindings}))))

    args.output.mkdir(parents=True, exist_ok=True)
    write(args.output / "named-pair-reconciliation.tsv",
          ("family", "baseline_definition", "producer", "current_definition", "bound_defpaths",
           "exclusive_status", "production_evidence", "production_guard", "adapters", "boot_roots",
           "named_theorem_evidence", "definition_body_roots", "root_index_union",
           "typed_projected_family_roots", "typed_projected_family_sites"), sorted(paired))
    write(args.output / "named-evidence-outside-pairs.tsv",
          ("family", "raw_declaration", "method", "raw_defpath", "scope", "fixture", "reason"), sorted(unmatched))
    write(args.output / "named-pair-family-summary.tsv",
          ("family", *names, *(f"{name} rooted" for name in names), "conditional pair"),
          [(family, *(counts[family][name] for name in names), *(rooted[family][name] for name in names),
            counts[family]["conditional pair"]) for family in sorted(counts)] +
          [("<all>", *(sum(c[name] for c in counts.values()) for name in names),
            *(sum(c[name] for c in rooted.values()) for name in names),
            sum(c["conditional pair"] for c in counts.values()))])
    details = {
        "source_commit": named_meta["source_commit"],
        "lexical_pairs": len(lexical),
        "matched_theorem_rows": sum(len(items) for items in bindings.values()),
        "unmatched_theorem_rows": len(unmatched),
        "strict_call_site_root_pairs": expanded["strict"],
        "additional_definition_body_root_pairs": expanded["supplement_only"] if args.monolith_thir else None,
        "root_index_union_pairs": expanded["union"] if args.monolith_thir else None,
        "additional_typed_projected_family_pairs": expanded["projected_only"] if args.monolith_thir else None,
        "without_either_root_evidence": len(lexical) - expanded["union"] if args.monolith_thir else None,
    }
    (args.output / "named-reconciliation-metadata.json").write_text(json.dumps(details, indent=2) + "\n")


if __name__ == "__main__":
    main()
