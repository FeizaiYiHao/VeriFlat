#!/usr/bin/env python3
"""Join boot-reachable rustc THIR with the lexical KernelK mutation inventory."""
import argparse
import csv
import hashlib
import importlib.util
import json
import posixpath
import re
import subprocess
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path


CRATE_HASH = re.compile(r"^([A-Za-z0-9_]+)\[[^]]+\]")
COMPILER_SPAN = re.compile(r"^(.*?\.rs):(\d+):\d+:")
ELIMINATE_DIRECT = {"direct-write", "direct-external-write", "tracked-direct"}


def table(path):
    with path.open(newline="", encoding="utf-8") as source:
        yield from csv.DictReader(source, delimiter="\t")


def lexical(path):
    with path.open(newline="", encoding="utf-8") as source:
        yield from (row for row in csv.reader(source, delimiter="\t") if row and not row[0].startswith("#"))


def write_rows(path, columns, rows):
    with path.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(columns)
        writer.writerows(rows)


def key(value):
    return CRATE_HASH.sub(r"\1", value)


def name(value):
    return value.rsplit("::", 1)[-1]


def location(value, boot=False):
    if not (match := COMPILER_SPAN.match(value)):
        return ""
    path, line = match.groups()
    path = posixpath.normpath(path)
    if path.startswith("/"):
        return ""
    if boot and not path.startswith("boot/"):
        path = f"boot/{path}"
    return f"{path}:{line}"


def lex_line(site):
    return site.rsplit(":", 1)[0]


def by_caller(events):
    grouped = defaultdict(list)
    for event in events:
        grouped[key(event["caller_def_path"])].append(event)
    return grouped


def walk(calls, entry):
    pending = deque([entry])
    visited = set()
    while pending:
        caller = pending.popleft()
        if caller in visited or caller not in calls:
            continue
        visited.add(caller)
        for event in calls[caller]:
            if event["event"] == "call" and event["callee_def_id"]:
                pending.append(key(event["callee_def_path_or_call_type"]))
    return visited


def boot_entry_evidence(repo):
    entries = {"kernel::_start": "loader entry", "kernel::smp::ap_main": "AP startup trampoline"}
    irq = repo / "boot/kernel/src/interrupt/mod.rs"
    for number, line in enumerate(irq.read_text().splitlines(), 1):
        match = re.search(r"set_handler_fn\(wrap_\w+!\((\w+)\)\)", line)
        if match:
            entries[f"kernel::interrupt::{match[1]}"] = f"IDT registration at {irq.relative_to(repo)}:{number}"
    asm = repo / "boot/kernel/src/syscalls/mod.rs"
    for number, line in enumerate(asm.read_text().splitlines(), 1):
        match = re.search(r"\bsym (\w+),", line)
        if match:
            entries[f"kernel::syscalls::{match[1]}"] = f"assembly target at {asm.relative_to(repo)}:{number}"
    return entries


def boot_crossings(repo, boot, monolith):
    entry_evidence = boot_entry_evidence(repo)
    groups = by_caller(boot)
    reached = defaultdict(set)
    for entry in entry_evidence:
        for caller in walk(groups, entry):
            reached[caller].add(entry)
    crossings = []
    for caller, entries in reached.items():
        for call in groups[caller]:
            callee = key(call["callee_def_path_or_call_type"])
            if call["event"] != "call" or not call["callee_def_id"] or not callee.startswith("veriflat_monolith::"):
                continue
            for entry in entries:
                phase = "boot" if entry in ("kernel::_start", "kernel::smp::ap_main") else "runtime"
                crossings.append((callee, phase, caller, entry, location(call["call_span"], boot=True)))
    return sorted(set(crossings)), entry_evidence, set(reached), groups


def align(row, events):
    _, _, _, _, mode, role, operation, *_ = row
    calls = [event for event in events if event["event"] == "call" and name(event["callee_def_path_or_call_type"]) == operation]
    assignments = [event for event in events if event["event"] == "assignment"]
    if mode == "proof":
        return "ghost-proof-source", []
    if role == "tracked-direct":
        return "ghost-tracked-write-source", []
    if role in ELIMINATE_DIRECT:
        return ("typed-assignment", assignments) if assignments else ("direct-write-no-assignment-match", [])
    if typed := [call for call in calls if call["mutable_argument"]]:
        return "resolved-call-with-mutable-arg", typed
    if calls:
        return "resolved-call-no-mutable-arg", calls
    if events:
        return "location-only", []
    return "no-compiled-site", []


def ghost_reverse_map_row(repo, row, target, actual_site, events):
    if row[1] != "pg_arr" or not target or target[4] != "spec-result" or not actual_site:
        return None
    operation = row[6]
    if operation not in {"insert", "remove"}:
        return None
    source_path, number, _ = actual_site.rsplit(":", 2)
    line = int(number)
    source = (repo / source_path).read_text().splitlines()
    match = re.fullmatch(
        r"\s*page\.(mappings|iommu_mappings)\s*=\s*Ghost\(page\.\1\(\)\.(insert|remove)\(.*\)\);\s*", source[line - 1])
    if not match or operation != match[2]:
        return None
    field = match[1]
    page = (repo / "src/page/page_def.rs").read_text()
    if not re.search(rf"pub {field}: Ghost<Set<", page) or not re.search(
        rf"pub open spec fn {field}\(&self\) -> Set<", page
    ):
        return None
    direction = "+" if operation == "insert" else "-"
    if not re.fullmatch(rf"\s*page\.ref_count = page\.ref_count {re.escape(direction)} 1;\s*", source[line]):
        return None
    ref_site = f"{source_path}:{line + 1}"
    runtime_write = any(event["event"] == "assignment" and event["argument_source"].strip() == "page.ref_count"
                        for event in events[ref_site])
    return (row[2], target[3], f"vstd::set::Set::{operation}", field, f"{source_path}:{line}",
            ref_site, direction + "1", "typed ref_count assignment" if runtime_write else "source ref_count assignment only")


def fixture_tools():
    spec = importlib.util.spec_from_file_location("fixture_bindings", Path(__file__).with_name("fixture-bindings.py"))
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("monolith", type=Path)
    parser.add_argument("boot", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lexical-dir", type=Path, required=True)
    parser.add_argument("--rustc-version", default="")
    parser.add_argument("--boot-thir-target", default="host (default)")
    args = parser.parse_args()
    repo = args.checkout.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    inv = args.lexical_dir.resolve()
    commit = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    lexical_metadata = json.loads((inv / "metadata.json").read_text())
    if lexical_metadata["source_commit"] != commit or not lexical_metadata["source_tree_clean"]:
        raise ValueError("Lexical evidence must come from the same clean source commit")
    if subprocess.check_output(["git", "-C", repo, "diff", "--name-only", "HEAD", "--", "src", "crates", "boot"]):
        raise ValueError("Compiler source paths contain tracked changes")
    def relocate(site):
        return site

    lexical_rows = [row for row in lexical(inv / "inventory.tsv") if row[0] == "occurrence"]
    if len(lexical_rows) != lexical_metadata["lexical_occurrences"]:
        raise ValueError("Lexical metadata does not reconcile with input occurrences")
    resolved = list(lexical(inv / "leaves.tsv"))
    boot = list(table(args.boot))
    monolith = list(table(args.monolith))
    mono_graph = by_caller(monolith)
    crossing, boot_entries, reached_boot, boot_graph = boot_crossings(repo, boot, mono_graph)
    roots = sorted({record[0] for record in crossing})
    ids = {root: f"r{i:03}" for i, root in enumerate(roots, 1)}
    roots_for_caller = defaultdict(set)
    for root in roots:
        for caller in walk(mono_graph, root):
            roots_for_caller[caller].add(ids[root])
    write_rows(args.output / "roots.tsv", ["root_id", "kernel_def_path", "phase", "boot_caller", "boot_entry", "boot_call_site"],
               ((ids[callee], callee, phase, caller, entry, loc) for callee, phase, caller, entry, loc in crossing))
    untraced_crossings = {
        (key(call["callee_def_path_or_call_type"]), caller, location(call["call_span"], boot=True))
        for caller, calls in boot_graph.items() if caller not in reached_boot
        for call in calls if call["event"] == "call" and call["callee_def_id"]
        and key(call["callee_def_path_or_call_type"]).startswith("veriflat_monolith::")
    }
    write_rows(args.output / "untraced-boot-crossings.tsv", ["kernel_def_path", "boot_caller", "boot_call_site"],
               sorted(untraced_crossings))
    write_rows(args.output / "boot-entries.tsv", ["entry_def_path", "selection_evidence", "body_in_thir"],
               ((entry, evidence, entry in boot_graph) for entry, evidence in sorted(boot_entries.items())))

    events_at = defaultdict(list)
    for rows, is_boot in [(monolith, False), (boot, True)]:
        for event in rows:
            if event["event"] != "body":
                events_at[location(event["call_span"], boot=is_boot)].append(event)
    lexical_resolution = {(row[1], row[2], row[5]): row for row in resolved if row[0] == "site"}
    lexical_classes = defaultdict(set)
    for row in resolved:
        if row[0] == "site":
            lexical_classes[row[1], row[2]].add(row[4])
    source_classes = Counter()
    for row in lexical_rows:
        _, family, site, _, _, role, operation, *_ = row
        resolution = lexical_resolution.get((family, site, operation))
        class_name = resolution[4] if resolution else "unclassified occurrence"
        source_classes[role, class_name] += 1
    write_rows(args.output / "mutation-occurrence-kinds.tsv", ["lexical_role", "lexical_class", "count"],
               ((role, classification, count) for (role, classification), count in sorted(source_classes.items())))
    reverse_map_results = {}
    for row in lexical_rows:
        result = ghost_reverse_map_row(repo, row, lexical_resolution.get((row[1], row[2], row[6])),
                                       relocate(row[2]), events_at)
        if result:
            reverse_map_results[row[2]] = result
    write_rows(args.output / "ghost-reverse-map-results.tsv",
               ["lexical_site", "producer", "resolved_spec_operation", "ghost_page_field", "ghost_writeback",
                "runtime_ref_count_site", "ref_count_delta", "runtime_evidence"],
               (reverse_map_results[site] for site in sorted(reverse_map_results)))

    indices = defaultdict(list)
    alignment = Counter()
    by_role = Counter()
    for row in lexical_rows:
        _, family, site, _, _, role, operation, *_ = row
        status, matched = align(row, events_at[lex_line(relocate(site))] if relocate(site) else [])
        if site in reverse_map_results:
            status, matched = "ghost-set-result; counted at writeback", []
        alignment[status] += 1
        by_role[(role, status)] += 1
        indices[(family, site)].append((status, matched, operation))

    leaf_rows = []
    leaf_sites = defaultdict(set)
    leaf_details = {}
    for record in resolved:
        if record[0] != "leaf":
            continue
        _, family, def_site, operation, contract, subject, actor, raw_sites = record
        leaf_roots, defs, evidence = set(), set(), Counter()
        sites = raw_sites.split(",")
        pair = family, def_site, operation
        leaf_details[pair] = subject, actor
        for site in sites:
            resolution = lexical_resolution.get((family, site, operation))
            lexical_class = resolution[4] if resolution else ";".join(sorted(lexical_classes[family, site]))
            aligned = indices[(family, site)]
            if not aligned:
                leaf_sites[pair].add((site, "missing lexical occurrence", "", "", "", "", "", lexical_class))
            for status, matched, lex_operation in aligned:
                if not matched:
                    leaf_sites[pair].add((site, status, "", "", "", "", "", lexical_class))
                evidence[status] += 1
                for event in matched:
                    caller = key(event["caller_def_path"])
                    event_roots = roots_for_caller[caller]
                    leaf_roots.update(event_roots)
                    is_assignment = event["event"] == "assignment"
                    target = caller if is_assignment else key(event["callee_def_path_or_call_type"])
                    leaf_sites[pair].add((site, status, event["event"], caller, event["call_span"],
                                          target, ",".join(sorted(event_roots)), lexical_class))
                    if event["event"] == "assignment":
                        defs.add(caller)
                    elif lex_operation == operation:
                        defs.add(key(event["callee_def_path_or_call_type"]))
        leaf_rows.append((family, def_site, operation, contract, subject, len(sites),
                          ",".join(sorted(leaf_roots)), ";".join(sorted(defs)),
                          ";".join(f"{k}={v}" for k, v in sorted(evidence.items()))))
    write_rows(args.output / "leaf-evidence.tsv",
               ["family", "lexical_definition", "producer", "contract", "state_subject", "source_sites",
                "boot_root_ids", "compiler_def_paths", "lexical_site_evidence"],
               leaf_rows)
    fields = {row[1] for row in resolved if row[0] == "field"}
    field_pattern = re.compile(r"\b(?:krnl|kernel|self)\s*\.\s*([a-zA-Z_][a-zA-Z_0-9]*)")
    lexical_family_lines = {(row[1], lex_line(relocate(row[2]))) for row in lexical_rows if relocate(row[2])}
    triaged = defaultdict(list)
    proof_cache = {}
    tools = fixture_tools()
    for row in lexical_rows:
        _, family, site, _, _, role, operation, *_ = row
        status, matched = align(row, events_at[lex_line(relocate(site))] if relocate(site) else [])
        if site in reverse_map_results or status not in {"no-compiled-site", "location-only", "direct-write-no-assignment-match"}:
            continue
        target = lexical_resolution.get((family, site, operation), [""] * 13)
        source_path, line, column = (relocate(site) or site).rsplit(":", 2)
        if not relocate(site):
            triaged[(family, status, "lexical site missing a source location")].append(site)
            continue
        if source_path not in proof_cache:
            proof_cache[source_path] = tools.proof_blocks(repo, repo / source_path) if (repo / source_path).exists() else ([], [])
        lines, spans = proof_cache[source_path]
        if tools.in_block(lines, spans, int(line), int(column)):
            triage = "inside explicit source proof block"
        elif role == "lock-id-bookkeeping":
            triage = "LocalContext bookkeeping"
        elif target[4] in {"mutable-origin", "read-only-access", "boot-source"}:
            triage = target[4] + " (no claimed leaf)"
        elif role in {"mut-borrow", "alias-reborrow", "K-mutable-return"}:
            triage = "writable access flow"
        elif target[6]:
            triage = "lexically resolved producer; no agreeing typed event"
        elif role in ELIMINATE_DIRECT:
            triage = "write form without typed assignment"
        else:
            triage = "unresolved source operation"
        triaged[(family, status, triage)].append(site)
    write_rows(args.output / "unaligned-triage.tsv", ["family", "alignment", "triage", "count", "sample_sites"],
               ((family, status, triage, len(sites), ",".join(sites[:3]))
                for (family, status, triage), sites in sorted(triaged.items())))
    compiler_only = defaultdict(set)
    for event in monolith:
        caller = key(event["caller_def_path"])
        if not roots_for_caller[caller] or not event["mutable_argument"]:
            continue
        source_line = location(event["mutable_span"])
        if source_line and (match := field_pattern.search(event["argument_source"])):
            family = match[1]
            if family in fields and (family, source_line) not in lexical_family_lines:
                callee = key(event["callee_def_path_or_call_type"])
                compiler_only[(family, caller, callee, event["event"])].add(source_line)
    write_rows(args.output / "compiler-only-field-candidates.tsv",
               ["spelled_field", "compiler_caller", "compiler_callee", "event", "source_lines", "boot_root_ids"],
               ((family, caller, callee, event, ",".join(sorted(sites)), ",".join(sorted(roots_for_caller[caller])))
                for (family, caller, callee, event), sites in sorted(compiler_only.items())))
    write_rows(args.output / "alignment-counts.tsv", ["lexical_role", "alignment", "count"],
               ((role, status, n) for (role, status), n in sorted(by_role.items())))
    proof = tools.scans(repo, resolved, mono_graph, roots_for_caller, key, location, relocate)
    write_rows(args.output / "proof-bindings.tsv",
               ["theorem_site", "fixture", "production_site", "operation", "proof_kind",
                "fixture_call_site", "family_or_shared_operations", "boot_root_ids", "receiver_evidence"], proof)

    def counts(rows, indexed_bodies, reachable=None):
        selected = [
            row for row in rows
            if reachable is None or key(row["caller_def_path"]) in reachable
        ]
        call_sites = {(row["caller_def_path"], row["call_span"], row["callee_def_path_or_call_type"])
                      for row in selected if row["event"] == "call"}
        unresolved = {(row["caller_def_path"], row["call_span"], row["callee_def_path_or_call_type"])
                      for row in selected if row["event"] == "call" and not row["callee_def_id"]}
        known_no_body = {key(row["callee_def_path_or_call_type"]) for row in selected
                         if row["event"] == "call" and row["callee_def_id"]
                         and key(row["callee_def_path_or_call_type"]) not in indexed_bodies}
        return {"known_callee_defpaths_without_indexed_body": len(known_no_body), "call_span_keys": len(call_sites), "unresolved_call_span_keys": len(unresolved),
                "assignment_events": sum(row["event"] == "assignment" for row in selected)}
    production_spec = importlib.util.spec_from_file_location(
        "production_contracts", Path(__file__).with_name("production-contracts.py"))
    production = importlib.util.module_from_spec(production_spec)
    production_spec.loader.exec_module(production)
    direct_boot_roots = defaultdict(set)
    for callee, _, caller, _, site in crossing:
        direct_boot_roots[caller, callee, site].add(ids[callee])
    production_evidence = production.report(repo, tools.inventory_module, boot, mono_graph, roots_for_caller,
                                            direct_boot_roots, key, location, args.output, write_rows)
    ledger_spec = importlib.util.spec_from_file_location(
        "obligation_ledger", Path(__file__).with_name("obligation-ledger.py"))
    ledger = importlib.util.module_from_spec(ledger_spec)
    ledger_spec.loader.exec_module(ledger)
    definitions = ledger.definition_paths(repo, leaf_rows, mono_graph, relocate, location, tools.inventory_module)
    obligations = ledger.report(args.output, definitions, leaf_rows, leaf_sites, leaf_details, proof, monolith, boot,
                                roots_for_caller, direct_boot_roots, key, location, relocate, write_rows)
    metadata = {
        "schema": 2,
        "direct_production_contracts": production_evidence,
        "leaf_producer_obligations": obligations,
        "rustc_version": args.rustc_version or None,
        "boot_thir_target": args.boot_thir_target,
        "input_sha256": {label: hashlib.sha256(path.read_bytes()).hexdigest() for label, path in (
            ("lexical_inventory", inv / "inventory.tsv"), ("lexical_resolver", inv / "leaves.tsv"),
            ("boot_thir", args.boot), ("monolith_thir", args.monolith))},
        "feature_commit": commit,
        "lexical_source_commit": lexical_metadata["source_commit"],
        "boot_selected_entry_count": len(boot_entries),
        "boot_selected_entries_without_indexed_body": sorted(set(boot_entries) - set(boot_graph)),
        "boot_crossing_entries_count": len(roots),
        "boot_crossing_entries_without_indexed_body": sorted(set(roots) - set(mono_graph)),
        "boot_reachable_bodies": len(reached_boot),
        "untraced_boot_crossing_sites": len(untraced_crossings),
        "monolith_runtime_phase_unique_crossings": len({row[0] for row in crossing if row[1] == "runtime"}),
        "monolith_boot_phase_unique_crossings": len({row[0] for row in crossing if row[1] == "boot"}),
        "monolith_reachable_bodies": sum(bool(v) for v in roots_for_caller.values()),
        "lexical_occurrences": len(lexical_rows),
        "ghost_reverse_map_results": len(reverse_map_results),
        "unaligned_triage": dict(sum((Counter({triage: len(sites)})
                                       for (_, _, triage), sites in triaged.items()), Counter())),
        "compiler_only_spelled_field_candidate_groups": len(compiler_only),
        "alignment_counts": dict(sorted(alignment.items())),
        "leaf_producer_family_pairs": len(leaf_rows),
        "leaf_pairs_with_runtime_or_boot_evidence": sum(bool(row[6]) for row in leaf_rows),
        "proof_fixture_candidates": len({row[0] for row in proof}),
        "fixture_classification": dict(Counter(row[4] for row in proof)),
        "proof_bindings": sum(bool(row[2]) for row in proof),
        "proof_bindings_with_runtime_or_boot_evidence": sum(bool(row[7]) for row in proof),
        "reachable_positive_adapters": len({(row[0], row[2]) for row in proof
                                            if row[7] and "real-call adapter" in row[4]
                                            and not row[4].startswith("unclassified")}),
        "boot_thir": counts(boot, boot_graph),
        "boot_reachable_thir": counts(boot, boot_graph, reached_boot),
        "monolith_thir": counts(monolith, mono_graph),
        "monolith_reachable_thir": counts(monolith, mono_graph, {k for k, v in roots_for_caller.items() if v}),
    }
    (args.output / "metadata.json").write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    print(json.dumps(metadata, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
