#!/usr/bin/env python3
"""Record actual typed borrow/writeback cuts of ordinary page-table producers."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import ASSIGN, IDENT, Source

WRAPPERS = (
    "src/kernel/memory_management/subsystem_mutation_pagetable_map.rs",
    "src/kernel/memory_management/subsystem_mutation_pagetable_map_l3.rs",
)
READERS = {"pagetable_map_next_nonempty_leaf_from", "pagetable_map_next_structure_page"}
TRACKED_WRITES = {"tracked_insert", "tracked_remove", "tracked_swap", "tracked_take"}
BODY_WRAPPERS = {"Tracked", "Ghost", "Some", "None", "Ok", "Err"}
ROOT_BORROWS = {"borrow_typed", "borrow_mut_typed"}
LOWER_BORROWS = {"tracked_borrow", "tracked_borrow_mut"}


def write_tsv(path, columns, rows):
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(columns)
        writer.writerows(rows)


def call_arguments(source, name_at):
    following = name_at + 1
    instantiation = ""
    if source.t[following:following + 2] == ["::", "<"]:
        close = source.angle_close(following + 1)
        if close is None:
            return None
        instantiation = " ".join(source.t[following + 2:close])
        following = close + 1
    if source.t[following:following + 1] != ["("]:
        return None
    return following, source.pair[following], instantiation


def body_tokens(func, skip_proof):
    source = func.file
    tokens = source.t
    i = func.body + 1
    while i < func.end:
        if skip_proof and tokens[i:i + 2] == ["proof", "{"]:
            i = source.pair[i + 1] + 1
            continue
        if skip_proof and tokens[i:i + 2] == ["assert", "("]:
            i = source.pair[i + 1] + 1
            while i < func.end and tokens[i] != ";":
                i = source.pair.get(i, i) + 1
            i += 1
            continue
        yield i
        i += 1


def body_calls(func, skip_proof):
    source = func.file
    tokens = source.t
    for i in body_tokens(func, skip_proof):
        if IDENT.fullmatch(tokens[i]) and tokens[i] not in {"let", "if", "else", "match", "return"}:
            args = call_arguments(source, i)
            if args:
                yield i, args


def exact_before(source, at, tokens):
    return at >= len(tokens) and source.t[at - len(tokens):at] == tokens


def contains_tokens(tokens, pattern):
    return any(tokens[i:i + len(pattern)] == pattern for i in range(len(tokens) - len(pattern) + 1))


def proof_ranges(func):
    source = func.file
    return [(i + 1, source.pair[i + 1]) for i in range(func.body + 1, func.end)
            if source.t[i:i + 2] == ["proof", "{"]]


def direct_assignments(func):
    """Skip initializer bindings; capture explicit assignments to projected state."""
    source = func.file
    for i in range(func.body + 1, func.end):
        if source.t[i] not in ASSIGN:
            continue
        tokens = source.t
        if i >= 3 and tokens[i - 2] == ".":
            yield i - 3, ".".join((tokens[i - 3], tokens[i - 1]))
        elif tokens[i - 1] == "]":
            yield i, "indexed target"
        elif i >= 2 and tokens[i - 2] == "*":
            yield i - 2, "dereferenced target"
        elif source.t[i] != "=":
            yield i, "compound assignment"


def required_contract(func):
    source = func.file
    start = source.t.index("requires", func.index, func.body)
    end = source.t.index("ensures", start, func.body)
    return source.location(start), " ".join(source.t[start + 1:end])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--bindings", type=Path, help="Optional successful pagetable-writeback-bindings.tsv for this source")
    parser.add_argument("--ledger", type=Path, help="Optional named-pair-reconciliation.tsv for identity joins")
    parser.add_argument("--thir-calls", type=Path, help="Optional THIR call TSV from this exact checkout")
    args = parser.parse_args()
    repo = args.checkout.resolve()
    source_sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

    relevant = subprocess.check_output(
        ["git", "-C", str(repo), "status", "--porcelain", "--", *WRAPPERS, "src/pagetable_concurrent"],
        text=True,
    )
    if relevant.strip():
        parser.error("page-table sources differ from checkout HEAD")

    def clean(site):
        return site.removeprefix(str(repo) + "/")

    verification = {}
    if args.bindings:
        metadata = json.loads((args.bindings.parent / "pagetable-writeback-metadata.json").read_text())
        if metadata["source_commit"] != source_sha:
            parser.error("proof binding report was generated from a different checkout commit")
        with args.bindings.open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if row["evidence_scope"] == "complete call-bound carry" and row["definition_file"] in WRAPPERS:
                    key = (row["definition_file"], row["method"])
                    item = (row["fixture"], row["proof_log"])
                    if key in verification and verification[key] != item:
                        parser.error(f"conflicting fixture evidence for {key}")
                    verification[key] = item

    ledger = {}
    ledger_metadata = {}
    if args.ledger:
        meta = args.ledger.parent / "named-reconciliation-metadata.json"
        if meta.is_file():
            ledger_metadata = json.loads(meta.read_text())
        with args.ledger.open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="	"):
                definition = row["baseline_definition"]
                file, delimiter, line = definition.rpartition(":")
                if delimiter and line.isdigit():
                    ledger[(row["family"], file, row["producer"])] = row
    joined = []
    runtime = {}
    if args.thir_calls:
        with args.thir_calls.open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="	"):
                span = re.fullmatch(r"(.+\.rs):(\d+):(\d+): (\d+):(\d+) \(#\d+\)", row["call_span"])
                if row["event"] != "call" or span is None:
                    continue
                path = (repo / span[1]).resolve()
                if path.is_relative_to(repo):
                    runtime.setdefault(path.relative_to(repo).as_posix(), []).append((span.groups()[1:], row))
    runtime_rows = []

    higher_declarations = {}
    for file in sorted((repo / "src/pagetable_concurrent").glob("*.rs")):
        for function in Source(file).functions:
            if "PageTableHigher" in function.owner:
                higher_declarations.setdefault(function.name, []).append(function)

    raw_requirements = {}
    rows = []
    for path in WRAPPERS:
        for wrapper in Source(repo / path).functions:
            if not wrapper.name.startswith("pagetable_map_") or wrapper.name in READERS:
                continue
            source = wrapper.file
            calls = list(body_calls(wrapper, skip_proof=True))
            roots = [(i, x) for i, x in calls if source.t[i] in ROOT_BORROWS and exact_before(
                source, i, ["let", "pagetable", "=", "pagetable_map", "."])]
            lowers = [(i, x) for i, x in calls if source.t[i] in LOWER_BORROWS and exact_before(
                source, i, ["let", "tracked", "lower", "=", "pt_lower", "."])]
            children = [(i, x) for i, x in calls if exact_before(source, i, ["pagetable", ".", "higher", "."])]
            # remove_l3_entry also reads and unwraps the L4 descriptor before it writes.
            reads = {i for i, _ in children if source.t[i] == "get_nonempty_entry_l4"}
            for i, (left, right, _) in calls:
                if (source.t[i] == "unwrap" and source.t[i - 1] == "." and right == left + 1
                        and any(i == end + 2 for read, (_, end, _) in children if read in reads)):
                    reads.add(i)
            children = [item for item in children if item[0] not in reads]
            if len(roots) != 1 or len(lowers) != 1 or len(children) != 1:
                parser.error(f"ambiguous owner-borrow syntax in {wrapper.location()}")
            (root_at, root_args), (lower_at, lower_args), (child_at, child_args) = roots[0], lowers[0], children[0]
            root_name = source.t[root_at]
            lower_name = source.t[lower_at]
            child_name = source.t[child_at]
            left, right, instantiation = child_args
            if not (root_at < lower_at < child_at and source.t[lower_args[0] + 1:lower_args[1]] == ["pagetable_ptr"]
                    and source.t[root_args[0] + 1:root_args[0] + 3] == ["pagetable_ptr", ","]
                    and contains_tokens(source.t[left + 1:right], ["Tracked", "(", "lower", ")"])):
                parser.error(f"does not pass the same owner borrow to the child in {wrapper.location()}")
            definitions = higher_declarations.get(child_name, [])
            if len(definitions) != 1:
                parser.error(f"ambiguous PageTableHigher::{child_name} in {wrapper.location()}")
            leaf = definitions[0]
            receiver_type = " ".join(leaf.params[0])
            lower_type = " ".join(leaf.params[1])
            root_mode = "exclusive" if root_name == "borrow_mut_typed" else "shared"
            lower_mode = "mutable tracked" if lower_name == "tracked_borrow_mut" else "read-only tracked"
            root_param = ["pagetable_map", ":", "&"] + (["mut"] if root_mode == "exclusive" else []) + ["PageTableLockedMap"]
            lower_param = ["Tracked", "(", "pt_lower", ")", ":", "Tracked", "<", "&"]
            lower_param += (["mut"] if lower_name == "tracked_borrow_mut" else []) + ["PageTableLowerMap", ">"]
            if wrapper.params[:2] != [root_param, lower_param]:
                parser.error(f"wrapper parameters do not identify the expected typed owners in {wrapper.location()}")
            if ("mut" in leaf.params[0] and root_mode != "exclusive") or ("mut" in leaf.params[1]) != (lower_name == "tracked_borrow_mut"):
                parser.error(f"source borrow mode disagrees with PageTableHigher signature in {wrapper.location()}")

            ignored_calls = {root_at, lower_at, child_at} | reads
            other_exec = [(source.t[i], clean(source.site(i))) for i, _ in calls
                          if i not in ignored_calls and source.t[i] not in BODY_WRAPPERS
                          and not (source.t[i] == "pagetable_lock_map" and root_args[0] < i < root_args[1]
                                   and exact_before(source, i, ["lctx", "."]))]
            other_exec.extend((source.t[i], clean(source.site(i))) for i in body_tokens(wrapper, skip_proof=True)
                              if source.t[i] in {"if", "else", "match", "loop", "while", "for", "return"})
            assignments = [(i, projection) for i, projection in direct_assignments(wrapper)]
            proof = proof_ranges(wrapper)
            modeled = [f"{projection}@{clean(source.site(i))}" for i, projection in assignments
                       if any(begin < i < end for begin, end in proof)]
            other_assignments = [(i, projection) for i, projection in assignments
                                 if not any(begin < i < end for begin, end in proof)
                                 or projection != "pagetable.lower_backup"
                                 or source.t[i:i + 10] != ["pagetable", ".", "lower_backup", "=", "Ghost", "(", "*", "lower", ")", ";"]]
            proof_writes = [(source.t[i], clean(source.site(i))) for i, (left, right, _) in body_calls(wrapper, skip_proof=False)
                            if source.t[i] in TRACKED_WRITES or (i != child_at and contains_tokens(source.t[left + 1:right], ["&", "mut"])
                                                               and source.t[i] not in BODY_WRAPPERS)]
            unexpected = other_exec + proof_writes
            unexpected.extend((projection, clean(source.site(i))) for i, projection in other_assignments)
            if unexpected:
                scope = "unclassified or composite owner writeback"
            elif assignments:
                scope = "composite owner writeback (lower_backup assignment)"
            else:
                scope = "single child at owner-borrow cut"
            raw_body = [(leaf.file.t[i], clean(leaf.file.site(i))) for i, _ in body_calls(leaf, skip_proof=False)
                        if leaf.file.t[i] in TRACKED_WRITES]
            raw_assignments = [(projection, clean(leaf.file.site(i))) for i, projection in direct_assignments(leaf)]
            raw_exec = [(leaf.file.t[i], clean(leaf.file.site(i))) for i, _ in body_calls(leaf, skip_proof=True)
                        if leaf.file.t[i] not in BODY_WRAPPERS | LOWER_BORROWS | TRACKED_WRITES]
            site = clean(leaf.location())
            req_site, requires = required_contract(leaf)
            raw_requirements[site] = (child_name, site, receiver_type, lower_type, clean(req_site), requires,
                                      "owner evidence only; independent raw preconditions remain")
            fixture, proof_log = verification.get((path, wrapper.name), ("", ""))
            if args.thir_calls:
                child_location = tuple(map(int, source.site(child_at).rsplit(":", 2)[1:]))
                root_location = tuple(map(int, source.site(root_at).rsplit(":", 2)[1:]))
                matches = set()
                resolved_borrows = set()
                other_runtime = set()
                for span, event in runtime.get(path, []):
                    caller = event["caller_def_path"]
                    if not caller.endswith(f"::{Path(path).stem}::{wrapper.name}"):
                        continue
                    start_line, start_col, end_line, end_col = map(int, span)
                    start, end = (start_line, start_col), (end_line, end_col)
                    callee = event["callee_def_path_or_call_type"]
                    if start <= child_location < end and callee.endswith(f"::{child_name}") and (
                        f"::pagetable_concurrent::{Path(leaf.file.path).stem}::" in callee
                    ):
                        matches.add((event["caller_def_id"], caller, event["callee_def_id"], callee, event["call_span"]))
                    elif start <= root_location < end and "::locks::locked_map::" in callee and callee.endswith(f"::{root_name}"):
                        resolved_borrows.add((event["callee_def_id"], callee, event["call_span"]))
                    elif callee.startswith("verus_builtin[") and callee.endswith("::assume_new_fallback"):
                        # A Tracked/Ghost erasure marker remains visible in THIR.
                        continue
                    elif wrapper.name == "pagetable_map_remove_l3_entry" and (
                        callee.startswith("core[") and "::option::" in callee and callee.endswith("::unwrap")
                        or "::pagetable_concurrent::" in callee and callee.endswith("::get_nonempty_entry_l4")
                    ):
                        continue
                    else:
                        other_runtime.add(f"{callee}@{event['call_span']}")
                status = "missing from supplied THIR"
                if matches:
                    status = "exact child and typed borrow" if len(matches) == len(resolved_borrows) == 1 and not other_runtime else "ambiguous or additional THIR operations"
                for match in sorted(matches) or [("", "", "", "", "")]:
                    runtime_rows.append((wrapper.name, child_name, clean(source.site(child_at)), *match,
                                         "; ".join(f"{callee}@{span}" for _, callee, span in sorted(resolved_borrows)),
                                         "; ".join(sorted(other_runtime)), status))
            if args.ledger:
                owners = (["pt_mp"] if root_mode == "exclusive" else []) + (["pt_lower"] if lower_name == "tracked_borrow_mut" else [])
                raw = (["pt_mp"] if "mut" in leaf.params[0] else []) + (["pt_lower"] if "mut" in leaf.params[1] else [])
                for role, file, method, families in (
                    ("owner", path, wrapper.name, owners),
                    ("raw child", clean(str(leaf.file.path)), child_name, raw),
                ):
                    for family in families:
                        match = ledger.get((family, file, method), {})
                        joined.append((wrapper.name, role, family, file, method, scope,
                                       match.get("baseline_definition", ""), match.get("bound_defpaths", ""),
                                       match.get("exclusive_status", "")))
            rows.append((wrapper.name, clean(wrapper.location()), root_mode, root_name, clean(source.site(root_at)),
                         lower_mode, lower_name, clean(source.site(lower_at)), child_name, site, clean(source.site(child_at)),
                         instantiation, scope, "; ".join(modeled), "; ".join(f"{name}@{loc}" for name, loc in unexpected),
                         "; ".join(f"{name}@{loc}" for name, loc in raw_body + raw_assignments),
                         "; ".join(f"{name}@{loc}" for name, loc in raw_exec), fixture, proof_log))
    if not rows:
        parser.error("no page-table owner cuts found in checkout")
    args.out.mkdir(parents=True, exist_ok=True)
    write_tsv(args.out / "pagetable-owner-cuts.tsv",
              ("wrapper", "wrapper_site", "root_mode", "root_borrow", "root_borrow_site",
               "lower_mode", "lower_borrow", "lower_borrow_site", "raw_method", "raw_site", "raw_call",
               "const_arguments", "owner_cut_kind", "owner_modeled_mutations", "other_owner_operations",
               "raw_direct_source_mutations", "raw_exec_source_calls", "verified_fixture", "proof_log"), sorted(rows))
    write_tsv(args.out / "pagetable-raw-obligations.tsv",
              ("raw_method", "raw_site", "receiver", "lower_argument", "requires_site", "existing_requires", "proof_scope"),
              sorted(raw_requirements.values()))
    if args.thir_calls:
        write_tsv(args.out / "pagetable-owner-thir.tsv",
                  ("wrapper", "raw_method", "raw_call", "caller_def_id", "caller_def_path", "callee_def_id",
                   "callee_def_path", "thir_span", "resolved_root_borrow", "other_runtime_calls", "status"), sorted(runtime_rows))
    if args.ledger:
        write_tsv(args.out / "pagetable-owner-lexical-join.tsv",
                  ("wrapper", "role", "family", "definition_file", "method", "owner_cut_kind",
                   "baseline_definition", "historical_bound_defpaths", "historical_exclusive_status"), sorted(joined))
    (args.out / "pagetable-owner-cut-metadata.json").write_text(json.dumps({
        "source_commit": source_sha, "extractor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "ordinary_writers": len(rows), "distinct_raw_methods": len(raw_requirements),
        "owner_cut_kinds": dict(Counter(row[12] for row in rows)),
        "matched_fixture_rows": sum(bool(row[17]) for row in rows),
        "runtime_root_attribution": False,
        "thir_rows_matched": sum(row[-1] == "exact child and typed borrow" for row in runtime_rows),
        "thir_sha256": hashlib.sha256(args.thir_calls.read_bytes()).hexdigest() if args.thir_calls else None,
        "ledger_sha256": hashlib.sha256(args.ledger.read_bytes()).hexdigest() if args.ledger else None,
        "ledger_source_commit": ledger_metadata.get("source_commit"),
        "ledger_lexical_pairs": ledger_metadata.get("lexical_pairs"),
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
