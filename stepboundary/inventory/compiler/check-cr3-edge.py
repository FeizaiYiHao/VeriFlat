#!/usr/bin/env python3
"""Check that both CR3/PCID writers resolve self.atomic.store to the trusted atomic method."""
import csv
import re
import sys

MODULE = r"::cpu::atomic_pcid_cr3::\{impl#\d+\}::"
TARGET = r"::cpu::cpu_hw_cr3_pcid_cells_t::\{impl#\d+\}::store$"

with open(sys.argv[1], encoding="utf-8", newline="") as source:
    rows = list(csv.DictReader(source, delimiter="\t"))

for method in ("store", "ipi_remote_running_to_idle_raw"):
    callers = [row for row in rows if re.search(MODULE + method + "$", row["caller_def_path"])]
    candidates = [
        row for row in callers if row["argument_source"] == "self.atomic"
        and row["mutable_argument"] == "0" and row["mutable_type"].endswith("::TrustedAtomicUsize")
    ]
    if len(candidates) != 1:
        raise SystemExit(f"{method}: expected exactly one mutable self.atomic receiver, found {len(candidates)}")
    edge = candidates[0]
    if not edge["callee_def_id"] or not re.search(TARGET, edge["callee_def_path_or_call_type"]):
        raise SystemExit(f"{method}: unexpected callee {edge['callee_def_path_or_call_type']}")
    if edge["callee_def_id"] == edge["caller_def_id"]:
        raise SystemExit(f"{method}: compiler resolved a recursive call")
    print(f"{method} -> {edge['callee_def_path_or_call_type']} ({edge['callee_def_id']}) at {edge['call_span']}")
