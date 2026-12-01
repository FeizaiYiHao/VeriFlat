#!/usr/bin/env python3
"""Generate lexical KernelK mutation records for a VeriFlat source checkout."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def git(source, *arguments):
    return subprocess.check_output(["git", "-C", source, *arguments])


def scan(source, output):
    scripts = Path(__file__).resolve().parent
    revision = git(source, "rev-parse", "HEAD").decode().strip()
    rust_delta = git(source, "diff", "--no-ext-diff", "--binary", "HEAD", "--", "src", "crates", "boot")
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output, prefix=".lexical-") as work:
        run = Path(work)
        inventory, leaves = run / "inventory.tsv", run / "leaves.tsv"
        with inventory.open("w", encoding="utf-8") as stream:
            result = subprocess.run([sys.executable, "-B", scripts / "inventory.py"], cwd=source, stdout=stream,
                                    stderr=subprocess.PIPE, text=True, check=True)
        match = re.fullmatch(r"Scanned (\d+) files, (\d+) function definitions\n?", result.stderr)
        if match is None:
            raise RuntimeError(f"Scanner did not report source counts: {result.stderr.strip()}")
        with leaves.open("w", encoding="utf-8") as stream:
            subprocess.run([sys.executable, "-B", scripts / "resolve.py", inventory],
                           cwd=source, stdout=stream, check=True)
        with inventory.open(encoding="utf-8", newline="") as stream:
            occurrence_keys = Counter((row[1], row[2], row[6]) for row in csv.reader(stream, delimiter="\t")
                                      if row and row[0] == "occurrence")
        kinds, site_classes = Counter(), Counter()
        site_keys, leaf_keys = Counter(), Counter()
        families = defaultdict(Counter)
        with leaves.open(encoding="utf-8", newline="") as stream:
            for row in csv.reader(stream, delimiter="\t"):
                if not row or row[0].startswith("#"):
                    continue
                kinds[row[0]] += 1
                if row[0] == "field":
                    families.setdefault(row[1], Counter())
                elif row[0] == "site":
                    site_keys[row[1], row[2], row[5]] += 1
                    site_classes[row[4]] += 1
                    families[row[1]]["sites"] += 1
                    if row[6]:
                        families[row[1]]["selected_definition_sites"] += 1
                elif row[0] == "leaf":
                    leaf_keys[row[1], row[2]] += 1
                    families[row[1]]["leaf_pairs"] += 1
                elif row[0] == "primitive":
                    families[row[1]]["primitive_pairs"] += 1
        if occurrence_keys != site_keys or any(n != 1 for n in leaf_keys.values()):
            raise RuntimeError("Resolver output failed occurrence or leaf identity reconciliation")
        if (git(source, "rev-parse", "HEAD").decode().strip() != revision
                or git(source, "diff", "--no-ext-diff", "--binary", "HEAD", "--", "src", "crates", "boot") != rust_delta):
            raise RuntimeError("Source changed during scan")
        summary = {
            "source_commit": revision,
            "source_tree_clean": not rust_delta,
            "source_diff_sha256": hashlib.sha256(rust_delta).hexdigest(),
            "rust_files_scanned": int(match[1]),
            "function_definitions_scanned": int(match[2]),
            "lexical_occurrences": sum(occurrence_keys.values()),
            "records": dict(sorted(kinds.items())),
            "site_classes": dict(sorted(site_classes.items())),
            "scanner_sha256": {name: hashlib.sha256((scripts / name).read_bytes()).hexdigest()
                               for name in ("audit-lexical.py", "inventory.py", "resolve.py")},
            "families": {family: dict(sorted(counts.items())) for family, counts in sorted(families.items())},
        }
        metadata = run / "metadata.json"
        metadata.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        for artifact in (inventory, leaves, metadata):
            artifact.replace(output / artifact.name)
    print(json.dumps(summary, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="path to the VeriFlat source checkout")
    parser.add_argument("output", type=Path, help="directory for inventory.tsv, leaves.tsv and metadata.json")
    args = parser.parse_args()
    scan(args.source.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
