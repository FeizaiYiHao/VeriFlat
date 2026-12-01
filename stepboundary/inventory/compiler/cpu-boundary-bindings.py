#!/usr/bin/env python3
"""Bind CPU terminal scope to exact source sites and checked producer profiles."""
import argparse
import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path

from verified_functions import verified_functions

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import Source

CPU = "src/cpu/cpu_def.rs"
LOCK = "src/locks/lock_array.rs"
OP = "src/cpu/cpu_op.rs"
ATOM = "src/cpu/atomic_pcid_cr3.rs"
HW = "src/cpu/cpu_hw_cr3_pcid_cells_t.rs"
TLB = "src/cpu/cpu_tlb_def.rs"
DEFINITIONS = {
    **dict.fromkeys(("wlock_unless_killed_cli", "wunlock_sti", "set_ghost", "mark_kill", "unkill"), LOCK),
    **dict.fromkeys(("take_kernel_call_perm", "put_kernel_call_perm", "Cpu::new_boot_array"), CPU),
    **dict.fromkeys(("enter_step", "exit_step", "ipi_running_to_idle", "mark_idle_after_wake"), OP),
    **dict.fromkeys(("ipi_remote_running_to_idle_raw", "AtomicPcidCr3::store", "AtomicPcidCr3::new"), ATOM),
    **dict.fromkeys(("store", "TrustedAtomicUsize::store"), HW),
    **dict.fromkeys(("write_cr3_pcid", "CpuTLB::new_empty"), TLB),
    "finish_init_from_boot": "src/kernel/init.rs",
    "CpuCr3Pcid::write": "src/cpu/cpu_cr3_pcid.rs",
    "BitMap::update": "src/primitive/bitmap.rs",
    "ipi_wake": "src/cpu/cpu_ipi.rs",
    **dict.fromkeys(("wake_remote", "publish_idle_from_off", "publish_off_from_idle", "switch_to_thread_same_process"), CPU),
}


def table(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--profile", nargs=2, action="append", required=True, metavar=("SOURCE_SHA", "JSON"))
    cli.add_argument("--thir", nargs=2, action="append", default=[], metavar=("SOURCE_SHA", "TSV"))
    args = cli.parse_args()
    repo = args.checkout.resolve()
    revision = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    sources = {}
    inputs = {}

    def checked_input(declared, path):
        path = Path(path)
        if declared != revision:
            cli.error(f"input SHA differs from checkout: {path}")
        inputs[str(path)] = sha256(path)
        return path

    verified = set()
    for declared, profile in args.profile:
        data = json.loads(checked_input(declared, profile).read_text())
        status = data["verification-results"]
        if status["errors"] or status.get("encountered-error") or status.get("success") is False:
            cli.error(f"profile failed: {profile}")
        verified.update(row["function"].rsplit("::", 1)[-1] for row in verified_functions(data))

    typed = set()
    for declared, thir in args.thir:
        for row in table(checked_input(declared, thir)):
            if row["event"] in ("call", "assignment"):
                location = row["call_span"].split(":", 2)
                if len(location) != 3 or not location[1].isdigit():
                    continue
                file, line, _ = location
                path = repo / file
                if not path.is_file() and (repo / "boot" / file).is_file():
                    path = repo / "boot" / file
                file = path.resolve().as_posix().removeprefix(repo.as_posix() + "/")
                owner = row["caller_def_path"].rsplit("::", 1)[-1]
                callee = row["callee_def_path_or_call_type"].rsplit("::", 1)[-1]
                typed.add((file, line, owner, callee))

    def function(file, name, owner=None):
        if file not in sources:
            sources[file] = Source(repo / file)
        matches = [item for item in sources[file].functions if item.name == name and (owner is None or owner in item.owner)]
        if len(matches) != 1:
            cli.error(f"expected one declaration of {name} in {file}, got {len(matches)}")
        return matches[0]

    def relative(site):
        return site.removeprefix(str(repo) + "/")

    manifest = repo / "stepboundary/inventory/cpu-mutation-boundaries.tsv"
    result = []
    for row in table(manifest):
        family, terminal, disposition = (row[key] for key in ("root", "terminal", "disposition"))
        source, parent = row["source"], row["parent"]
        producer = function(source, parent)
        tokens = producer.file.t
        evidence = function(row["evidence_source"], row["evidence_function"])
        name = terminal.rsplit("::", 1)[-1]
        if terminal.endswith(" assignment"):
            name = name.removesuffix(" assignment")
            expression = [".", name, "="]
            mode = "exec"
            kind = "CPU payload assignment"
        else:
            expression = [name, "("]
            if disposition == "boot_construction" and "::" in terminal:
                expression = [terminal.partition("::")[0], "::", name, "("]
            decl = function(DEFINITIONS[terminal], name, terminal.partition("::")[0] if "::" in terminal else None)
            mode = decl.mode
            kind = "CPU terminal call"
        matches = [i for i in range(producer.body + 1, producer.end)
                   if tokens[i:i + len(expression)] == expression]
        if len(matches) != 1:
            cli.error(f"expected one terminal in {source}::{parent} for {terminal}, got {len(matches)}")
        site = relative(producer.file.site(matches[0]))
        file, line, _ = site.split(":")
        definition = file + ":" + line if kind == "CPU payload assignment" else relative(decl.location())
        scope = disposition.replace("_", " ")
        if disposition == "trusted_event_internal":
            if "external_body" not in tokens[max(0, producer.index - 16):producer.index]:
                cli.error(f"missing external body at {source}::{parent}")
            status = "trusted atomic/internal event"
        elif disposition == "boot_construction":
            status = "boot construction"
        elif evidence.name not in verified:
            status = "no verified fixture in log"
        else:
            evidence_body = evidence.file.t[evidence.body + 1:evidence.end]
            if "other_threads_holdings_kept" not in evidence_body:
                cli.error(f"missing holdings check in {row['evidence_source']}::{evidence.name}")
            if disposition in ("direct_guarded_fixture", "trusted_event_direct_fixture") and name not in evidence_body:
                cli.error(f"fixture {evidence.name} does not use {name}")
            status = "fixture verified"
        if evidence.name in verified and disposition != "boot_construction":
            scope += "; checked owner " + relative(evidence.location())
        callee = "" if kind == "CPU payload assignment" else name
        if (file, line, parent, callee) in typed:
            scope += "; exact THIR site"
        result.append((family, name, definition, mode, kind, parent, site, evidence.name, status, scope))

    files = [*sources, manifest.relative_to(repo).as_posix()]
    if subprocess.run(["git", "-C", repo, "diff", "--quiet", revision, "--", *files]).returncode:
        cli.error("CPU binding inputs differ from the recorded source revision")
    result = sorted(set(result))
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "modeled-write-bindings.tsv").open("w", newline="") as stream:
        output = csv.writer(stream, delimiter="\t", lineterminator="\n")
        output.writerow(("family", "method", "definition", "definition_mode", "write_kind", "production_owner",
                         "production_call", "fixture", "fixture_status", "scope"))
        output.writerows(result)
    metadata = {
        "source_commit": revision,
        "extractor_sha256": sha256(Path(__file__)),
        "manifest_sha256": sha256(manifest),
        "input_sha256": inputs,
        "modeled_rows": len(result),
        "runtime_root_attribution": False,
    }
    (args.output / "modeled-write-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
