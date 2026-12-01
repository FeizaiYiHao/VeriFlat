#!/usr/bin/env python3
"""Trace exact incoming THIR edges to the existing audit's boot roots."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from collections import defaultdict, deque
from pathlib import Path

from verified_functions import verified_functions


BASE = "veriflat_monolith::"
PT_REMOVE = BASE + "pagetable_concurrent::pagetable_concurrent_impl_remove_base::{impl#0}::"
TARGETS = (
    PT_REMOVE + "remove_l2_entry",
    PT_REMOVE + "remove_l4_entry",
    BASE + "iommu::iotlb::{impl#0}::invalidate_domain",
)
FIXTURE = "raw_pagetable_directory_writebacks::pagetable_map_remove_table_page_carries_holdings"


def records(path):
    with path.open(newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def path_name(name):
    return re.sub(r"\[[0-9a-f]+\](?=::)", "", name, count=1)


def incoming_edges(path):
    incoming = defaultdict(set)
    bodies = set()
    for row in records(path):
        caller = path_name(row["caller_def_path"])
        if row["event"] == "body":
            bodies.add(caller)
        if row["event"] == "call" and row["callee_def_id"]:
            callee = path_name(row["callee_def_path_or_call_type"])
            if caller.startswith(BASE) and callee.startswith(BASE):
                incoming[callee].add((caller, row["call_span"]))
    return incoming, bodies


def upstream(incoming, target):
    seen = {target}
    todo = deque([target])
    while todo:
        child = todo.popleft()
        for caller, span in sorted(incoming[child]):
            yield child, caller, span
            if caller not in seen:
                seen.add(caller)
                todo.append(caller)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("monolith", "roots", "proof"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    incoming, bodies = incoming_edges(args.monolith)
    roots = defaultdict(set)
    for row in records(args.roots):
        roots[row["kernel_def_path"]].add(row["root_id"])
    proof = [
        function for function in verified_functions(json.loads(args.proof.read_text()))
        if function["function"].endswith(FIXTURE)
    ]
    result = {
        "source_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "input_sha256": {
            name: hashlib.sha256(getattr(args, name).read_bytes()).hexdigest()
            for name in ("monolith", "roots", "proof")
        },
        "page_table_completed_owner_verification": proof,
        "targets": {},
    }
    def reached_roots(node):
        ancestors = {node} | {caller for _, caller, _ in upstream(incoming, node)}
        return sorted({root for ancestor in ancestors for root in roots[ancestor]})

    for target in TARGETS:
        edges = list(upstream(incoming, target))
        result["targets"][target] = {
            "compiled_body": target in bodies,
            "incoming_edges": [
                {"caller": caller, "callee": child, "span": span}
                for child, caller, span in edges
            ],
            "boot_root_ids": reached_roots(target),
            "direct_sites": [
                {"caller": caller, "span": span, "boot_root_ids": reached_roots(caller)}
                for caller, span in sorted(incoming[target])
            ],
            "direct_call_sites": len(incoming[target]),
        }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
