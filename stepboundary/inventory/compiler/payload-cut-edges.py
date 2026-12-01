#!/usr/bin/env python3
"""Join reviewed payload pairs to their typed calls or erased source bindings."""
import argparse
import csv
import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path

TARGETS = {
    "pg_arr": {"remove_shared_1g_mapping", "remove_last_1g_mapping_to_global_pool", "set_4k_staging_next"},
    "pcid_allc_mp": {"set", "alloc", "release"},
    "cpu_arr": {"write", "take_kernel_call_perm", "put_kernel_call_perm"},
}
ERASED_CPU = {"take_kernel_call_perm", "put_kernel_call_perm"}


def table(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def metadata(directory, stem):
    return json.loads((directory / (stem + "-metadata.json")).read_text())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("compiler", "reconciled", "source_pairs", "thir", "output"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    compiler = json.loads((args.compiler / "metadata.json").read_text())
    reconciled = metadata(args.reconciled, "named-reconciliation")
    source = metadata(args.source_pairs, "source-pair-bindings")
    revision = compiler["feature_commit"]
    thir_hash = hashlib.sha256(args.thir.read_bytes()).hexdigest()
    if (revision != reconciled["source_commit"] or revision != source["source_commit"]
            or thir_hash != compiler["input_sha256"]["monolith_thir"]):
        cli.error("inputs must use one frozen compiler audit")

    by_pair = defaultdict(list)
    for row in table(args.source_pairs / "source-pair-bindings.tsv"):
        by_pair[row["family"], row["current_definition"], row["method"]].append(row)

    typed = defaultdict(list)
    for call in table(args.thir):
        if call["event"] != "call" or not call["mutable_type"]:
            continue
        match = re.match(r"(.+\.rs):(\d+):", call["call_span"])
        if match:
            callee = re.sub(r"^veriflat_monolith\[[^]]+\]", "veriflat_monolith", call["callee_def_path_or_call_type"])
            typed[f"{match[1]}:{match[2]}", callee].append(call)

    pairs = table(args.reconciled / "named-pair-reconciliation.tsv")
    rows = []
    for pair in pairs:
        family, method = pair["family"], pair["producer"]
        if method not in TARGETS.get(family, ()):
            continue
        target = pair["bound_defpaths"]
        wanted = (family, pair["current_definition"], method)
        evidence = by_pair[wanted]
        if not evidence:
            cli.error(f"missing source evidence for {wanted}")
        for record in evidence:
            site = record["source_site"].rsplit(":", 1)[0]
            candidates = typed[site, target]
            hits = {(r["caller_def_path"], r["call_span"]) for r in candidates}
            if family == "cpu_arr" and method in ERASED_CPU:
                if target or hits or not record["scope"].startswith("verified owner sequence with CPU phase change"):
                    cli.error(f"expected exact erased CPU handoff at {site}")
                caller, span, types, representation = "", "", "", "erased source call"
            else:
                if len(hits) != 1:
                    cli.error(f"expected a unique typed call to {target} on {site}")
                caller, span = hits.pop()
                types = " | ".join(sorted({r["mutable_type"] for r in candidates}))
                representation = "typed call"
            rows.append((family, method, pair["baseline_definition"], pair["boot_roots"], pair["exclusive_status"],
                         record["scope"], record["fixture_status"], record["fixture"], record["source_site"],
                         caller, target, span, types, representation))
    if {(r[0], r[1]) for r in rows} != {(f, op) for f, ops in TARGETS.items() for op in ops}:
        cli.error("expected all nine reviewed payload pairs")

    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "payload-cut-edges.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("family", "producer", "baseline_definition", "boot_roots", "strict_typed_status",
                         "source_scope", "proof_status", "proof_owner", "source_site", "typed_caller",
                         "typed_callee", "typed_call_span", "mutable_argument_types", "representation"))
        writer.writerows(sorted(rows))
    (args.output / "payload-cut-edges-metadata.json").write_text(json.dumps({
        "source_commit": revision, "monolith_thir_sha256": thir_hash, "rows": len(rows),
        "target_pairs": sum(map(len, TARGETS.values())), "page_and_pcid_pairs": 6, "reconciled_pair_denominator": len(pairs),
        "original_pair_denominator": compiler["lexical_revision_comparison"]["baseline_leaf_pairs"],
        "changes_typed_coverage": False,
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
