#!/usr/bin/env python3
"""Record private CPU mutations as members of a compiler-resolved, verified sequence."""
import argparse
import csv
import re
from collections import defaultdict
from pathlib import Path


def read(path):
    with path.open(newline="", encoding="utf-8") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def normalize(path):
    return re.sub(r"^veriflat_monolith\[[0-9a-f]+\]::", "veriflat_kernel_core::", path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("named_report", type=Path)
    cli.add_argument("monolith_thir", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    supported = {"block_current", "switch_to_thread"}
    fixtures = {r["raw_defpath"]: r["verified_fixture"] for r in read(args.named_report)
                if r["family"] == "cpu_arr" and r["method"] in supported
                and r["theorem_scope"] == "whole-K carried direct fixture"}
    if len(fixtures) != len(supported):
        cli.error("missing verified CPU outer bindings")
    calls = defaultdict(list)
    for r in read(args.monolith_thir):
        if r["event"] != "call" or r["mutable_argument"] != "0" or not r["callee_def_id"]:
            continue
        calls[normalize(r["caller_def_path"])].append(
            (normalize(r["callee_def_path_or_call_type"]), r["call_span"], r["argument_source"]))
    rows = set()
    for outer, proof in fixtures.items():
        for lower, site, receiver in calls[outer]:
            if re.fullmatch(r"veriflat_kernel_core::primitive::bitmap::\{impl#\d+\}::update", lower):
                if receiver == "cpu.tlb_dirty_bitmap":
                    rows.add(("cpu_arr", lower, outer, site, proof, "private bitmap field; sequence only"))
            if re.fullmatch(r"veriflat_kernel_core::cpu::cpu_cr3_pcid::\{impl#\d+\}::write", lower):
                if receiver != "cpu.cr3_pcid":
                    continue
                rows.add(("cpu_arr", lower, outer, site, proof, "private CR3/PCID write; sequence only"))
                for raw, inner_site, inner_receiver in calls[lower]:
                    if (re.fullmatch(r"veriflat_kernel_core::cpu::cpu_tlb_def::\{impl#\d+\}::write_cr3_pcid", raw)
                            and inner_receiver == "tlb"):
                        rows.add(("cpu_arr", raw, outer, f"{site} -> {inner_site}", proof, "private TLB CR3 load; sequence only"))
    if {r[1].rsplit("::", 1)[-1] for r in rows} != {"write", "write_cr3_pcid", "update"}:
        cli.error("compiler evidence is incomplete for the expected CPU sequence")
    with args.out.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("family", "inner_defpath", "verified_outer_defpath", "call_chain", "verified_fixture", "scope"))
        writer.writerows(sorted(rows))


if __name__ == "__main__":
    main()
