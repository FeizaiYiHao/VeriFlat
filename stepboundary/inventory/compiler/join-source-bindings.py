#!/usr/bin/env python3
"""Attach exact source-only evidence to the typed ledger without promoting its coverage."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path


def tsv(path):
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("typed_report", type=Path)
    parser.add_argument("modeled_report", type=Path)
    parser.add_argument("pagetable_report", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--additional-modeled", nargs=2, action="append", default=[],
                        metavar=("REPORT_DIR", "REPORT_STEM"))
    args = parser.parse_args()
    additional = [(Path(folder), stem) for folder, stem in args.additional_modeled]
    sources = [
        (args.typed_report, "named-reconciliation"),
        (args.modeled_report, "modeled-write"),
        (args.pagetable_report, "pagetable-writeback"),
        *additional,
    ]
    commits = {
        json.loads((folder / f"{stem}-metadata.json").read_text())["source_commit"]
        for folder, stem in sources
    }
    if len(commits) != 1:
        parser.error("source reports must all refer to one frozen revision")

    by_current = {}
    for row in tsv(args.typed_report / "named-pair-reconciliation.tsv"):
        definition = row["current_definition"]
        if not definition:
            continue
        key = row["family"], row["producer"], definition
        if key in by_current:
            parser.error(f"ambiguous current declaration in typed ledger: {key}")
        by_current[key] = row

    rows = []
    matched_pairs = set()
    for evidence, folder, table in (
        ("modeled", args.modeled_report, "modeled-write-bindings.tsv"),
        ("pagetable", args.pagetable_report, "pagetable-writeback-bindings.tsv"),
        *(("modeled", folder, f"{stem}-bindings.tsv") for folder, stem in additional),
    ):
        for raw in tsv(folder / table):
            definition = raw["definition"] if evidence == "modeled" else raw["definition_site"]
            source_site = raw["production_call"] if evidence == "modeled" else raw["call_site"]
            scope = raw["scope"] if evidence == "modeled" else raw["evidence_scope"]
            status = raw["fixture_status"] if evidence == "modeled" else "fixture verified"
            key = raw["family"], raw["method"], definition
            ledger = by_current.get(key)
            if ledger is not None:
                matched_pairs.add(key)
            rows.append((*key, evidence, source_site, raw["fixture"], status, scope,
                         ledger["baseline_definition"] if ledger else "",
                         ledger["exclusive_status"] if ledger else "",
                         ledger["boot_roots"] if ledger else ""))

    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "source-pair-bindings.tsv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("family", "method", "current_definition", "evidence", "source_site", "fixture",
                         "fixture_status", "scope", "baseline_definition", "exclusive_status", "pair_boot_roots"))
        writer.writerows(sorted(rows))
    metadata = {
        "source_commit": commits.pop(),
        "source_rows": len(rows),
        "source_rows_outside_lexical_pairs": sum(not row[8] for row in rows),
        "matched_pairs_by_exclusive_status": dict(sorted(Counter(by_current[key]["exclusive_status"] for key in matched_pairs).items())),
        "runtime_root_attribution_from_source_rows": False,
    }
    (args.output / "source-pair-bindings-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
