#!/usr/bin/env python3
"""Bind the proved PCI intermediate endpoint to both actual typed PCI branches."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from pathlib import Path

from verified_functions import verified_functions

SOURCE = "src/kernel/iommu_tlb_management/pci_ownership_mutation.rs"
OWNER = "::update_pci_entry"
CALLEES = {
    "insert": "::pagetable_concurrent::pci_function_array::{impl#0}::insert",
    "remove": "::pagetable_concurrent::pci_function_array::{impl#0}::remove",
    "claim": "::iommu::root_table::{impl#1}::claim",
    "release": "::iommu::root_table::{impl#1}::release",
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("checkout", "compiler", "thir", "profile"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--proof-source", required=True, help="source revision attested by the verifier run")
    args = cli.parse_args()

    def git(*words):
        return subprocess.check_output(["git", "-C", args.checkout, *words], text=True)

    def require(condition, error):
        if not condition:
            cli.error(error)

    audit = json.loads((args.compiler / "metadata.json").read_text())
    typed_revision = audit["feature_commit"]
    typed_hash = hashlib.sha256(args.thir.read_bytes()).hexdigest()
    require(typed_hash == audit["input_sha256"]["monolith_thir"], "THIR digest differs from the recorded compiler audit")
    profile_bytes = args.profile.read_bytes()
    profile = json.loads(profile_bytes)
    result = profile["verification-results"]
    proof_rows = [f for f in verified_functions(profile) if f["function"].endswith("::KernelK" + OWNER)]
    require(not result.get("encountered-error") and not result["errors"] and len(proof_rows) == 1,
            "expected a successful nonzero verifier result for the actual KernelK owner")

    typed_src = git("show", f"{typed_revision}:{SOURCE}").splitlines()
    proof_src = git("show", f"{args.proof_source}:{SOURCE}").splitlines()
    delta = len(proof_src) - len(typed_src)
    if typed_revision == args.proof_source:
        # This input already contains the checkpoint, so no proof-only offset applies.
        insertion = 0
    else:
        insertion = next((i for i, (a, b) in enumerate(zip(typed_src, proof_src)) if a != b), len(typed_src))
        require(delta > 0 and proof_src[:insertion] + proof_src[insertion + delta:] == typed_src,
                "proof source differs by more than one contiguous private checkpoint")
    seen = {}
    with args.thir.open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["event"] != "call" or not row["caller_def_path"].endswith(OWNER):
                continue
            for operation, path in CALLEES.items():
                if row["callee_def_path_or_call_type"].endswith(path):
                    require(operation not in seen and row["call_span"].startswith(SOURCE + ":"),
                            f"expected exactly one mutable {operation} call")
                    require("mut " in row["mutable_type"], f"missing concrete mutable receiver at {operation}")
                    line = int(re.search(r"\.rs:(\d+):", row["call_span"])[1])
                    seen[operation] = line, row
    require(set(seen) == set(CALLEES), "typed audit is missing a PCI or IRT branch")
    cutoff = max(seen[operation][0] for operation in ("insert", "remove"))
    following = min(seen[operation][0] for operation in ("claim", "release"))
    if typed_revision != args.proof_source:
        require(cutoff <= insertion < following, "checkpoint insertion falls outside the PCI-to-IRT cut")
        following += delta
    checks = [(i + 1, line) for i, line in enumerate(proof_src)
              if cutoff <= i < following - 1 and
              "assert(other_threads_holdings_kept(*old(self), *self, lctx.thread_id())) by {" in line]
    require(len(checks) == 1, "missing unique checked R between both PCI returns and both IRT calls")
    print(json.dumps({
        "typed_source": typed_revision, "typed_sha256": typed_hash, "proof_source_attestation": args.proof_source,
        "proof_sha256": hashlib.sha256(profile_bytes).hexdigest(), "verified_owner_smt_us": proof_rows[0]["time-micros"],
        "checkpoint": f"{SOURCE}:{checks[0][0]}",
        "scope": "owner-entry R after returned PCI array mutation and before IRT borrow; no intermediate invariant needed",
        "operations": [{"pci": seen[x][1]["call_span"], "pci_defpath": seen[x][1]["callee_def_path_or_call_type"],
                        "next_irt_call": seen[y][1]["call_span"]} for x, y in (("insert", "claim"), ("remove", "release"))],
    }, indent=2))


if __name__ == "__main__":
    main()
