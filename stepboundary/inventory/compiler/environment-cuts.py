#!/usr/bin/env python3
"""Inventory direct source environment calls in the selected kernel paths."""
import argparse
import csv
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import Source

ROOT = "src/kernel/implementation/"
SCOPE = (
    ROOT + "syscall_kill_process",
    ROOT + "syscall_kill_container",
    ROOT + "syscall_thread_exit",
    ROOT + "map_4k",
    ROOT + "free_4k_page/drain_4k_cache_batch.rs",
)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("checkout", "compiler", "thir", "sections", "output"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()

    def git(*cmd):
        return subprocess.check_output(["git", "-C", args.checkout, *cmd], text=True).strip()

    revision = git("rev-parse", "HEAD")
    if git("status", "--porcelain", "--untracked-files=no", "--", *SCOPE):
        cli.error("verify the frozen source with no tracked changes in the selected paths")
    auditor = json.loads((args.compiler / "metadata.json").read_text())
    sections = json.loads((args.sections / "section-boundaries-metadata.json").read_text())
    thir_sha = hashlib.sha256(args.thir.read_bytes()).hexdigest()
    if (revision != auditor["feature_commit"] or revision != sections["source_commit"]
            or thir_sha != auditor["input_sha256"]["monolith_thir"]
            or thir_sha != sections["monolith_thir_sha256"]):
        cli.error("source, compiler and section reports must use one exact frozen audit")
    with (args.sections / "section-boundaries.tsv").open(newline="") as stream:
        bound = {r["section_end"]: r for r in csv.DictReader(stream, delimiter="\t")
                 if "environment" in r["detail"]}
    with args.thir.open(newline="") as stream:
        typed = defaultdict(list)
        for row in csv.DictReader(stream, delimiter="\t"):
            span = row["call_span"].split(":", 2)
            if span[0].startswith(SCOPE) and span[1].isdigit():
                typed[span[0]].append((int(span[1]), row))
    rows = []
    for name in git("ls-files", "--", *SCOPE).splitlines():
        if not name.endswith(".rs"):
            continue
        src = Source(args.checkout / name)
        for i, token in enumerate(src.t):
            if not token.startswith("kernel_step_boundary_") or src.t[i-1] != "." or src.t[i+1] != "(":
                continue
            owner = next((f for f in src.functions if f.body < i < f.end), None)
            cut = int(src.location(i).rsplit(":", 1)[-1])
            site = f"{name}:{cut}"
            record = bound.get(site)
            if not owner:
                rows.append((site, token, "", "", "source owner unresolved", "", ""))
                continue
            first = int(src.location(owner.body).rsplit(":", 1)[-1])
            end = int(src.location(owner.end).rsplit(":", 1)[-1])
            after = [(line, r) for line, r in typed[name] if cut < line <= end and r["event"] != "body"]
            effects = sorted({f"{line} {r['callee_def_path_or_call_type'].rsplit('::', 1)[-1] or r['event']}"
                              for line, r in after if r["mutable_type"]})
            rows.append((site, token, owner.name, f"{name}:{first}-{end}",
                         record["evidence"] if record else "unclassified cut",
                         record["detail"] if record else "",
                         " | ".join(effects)))
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "environment-cuts.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("site", "boundary", "source_owner", "owner_span", "actor_section_evidence", "detail",
                         "typed_mutable_events_lexically_later_in_owner"))
        writer.writerows(sorted(rows))
    (args.output / "environment-cuts-metadata.json").write_text(json.dumps({
        "source_commit": revision, "monolith_thir_sha256": thir_sha, "scope": SCOPE,
        "status_counts": dict(Counter(r[4] for r in rows)),
        "lexically_later_events_are_not_path_claims": True,
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
