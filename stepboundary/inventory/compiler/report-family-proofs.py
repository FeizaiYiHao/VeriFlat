#!/usr/bin/env python3
"""Report lexical leaf proofs and exact function timings on one frozen source revision."""

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from verified_functions import verified_functions
from terminal_boundaries import terminal_rows

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import Source

FORMS = ("named", "inline", "mixed", "no-ensures")
COVERAGE = ("production-old-final", "raw-full", "carry", "guarded", "pre-environment", "field", "unresolved")
# These are exact, checked call bindings in the source appendix. Do not infer
# an independent result from words such as "verified", "writeback" or "owner".
DIRECT_SOURCE_SCOPES = {
    "complete call-bound carry", "complete raw cut carry",
    "independent raw section carry", "independent typed owner section carry", "single concrete writeback",
    "section-entry carry reflected over sole actor backup write",
    "section-entry carry after replaying the raw backup value",
    "raw section carry; allocator invariant false until ghost writeback",
    "standalone guarded raw carry",
}
DEPENDENT_OWNER_REMOVALS = {
    "veriflat_stepboundary::process_retire::retired_container_remove_with_perm_implies_other_threads_holdings_kept",
    "veriflat_stepboundary::locked_map_membership::prc_mp_remove_with_perm_carries_holdings",
    "veriflat_stepboundary::locked_map_membership::ctn_mp_remove_with_perm_carries_holdings",
}
PRODUCTION = {
    "production-whole-contract": "production-old-final",
    "production-whole-guard-obligation": "guarded",
    "production-whole-pre-environment-snapshot": "pre-environment",
    "production-whole-section-carry": "carry",
    "production-field-only": "field",
    "adapter-only-precondition-obligation": "field",
    "unresolved": "unresolved",
}


def read_json(path):
    return json.loads(path.read_bytes())


def tsv(path):
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def write_tsv(path, fields, records):
    with path.open("w", newline="", encoding="utf-8") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(fields)
        out.writerows(records)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def path_key(path):
    """Compare monolith compiler and Verus paths without dropping implementation identities."""
    prefix, separator, name = path.partition("::")
    if separator and prefix in {"lib", "VeriFlat", "veriflat_monolith"}:
        return "veriflat_monolith::" + name
    return path


def leaf_key(row):
    return row["family"], row["baseline_definition"], row["producer"]


def classify(pair, named):
    scope = PRODUCTION[pair["production_evidence"]]
    if scope == "production-old-final":
        return scope
    if pair["exclusive_status"] == "raw-call full":
        return "raw-full"
    if scope in {"guarded", "pre-environment"}:
        return scope
    if any(p["scope"] == "whole-K guarded direct fixture" and p["requires"]
           for p in named):
        return "guarded"
    if pair["exclusive_status"] == "carried only":
        if (scope != "carry" and any(p["fixture"] in DEPENDENT_OWNER_REMOVALS
                                    and p["requires"] for p in named)):
            return "guarded"
        return "carry"
    return scope


def load_profiles(cli, runs, revision, accepted_theorem_hashes):
    timing = {"kernel": defaultdict(list), "theorem": defaultdict(list)}
    manifests = []
    for role, commit, argument in runs:
        path = Path(argument)
        if role not in timing or commit != revision:
            cli.error(f"profile requires role kernel/theorem and frozen SHA {revision}: {argument}")
        data = read_json(path)
        status = data["verification-results"]
        if status["errors"] or not status["verified"]:
            cli.error(f"expected a successful nonempty verifier profile: {path}")
        sha = digest(path)
        accepted = role == "theorem" and sha in accepted_theorem_hashes
        provenance = "hash-matched to binding metadata" if accepted else "caller-declared SHA; raw Verus JSON has no source SHA"
        label = f"{role}:{len(manifests) + 1}:{path.name}"
        samples = defaultdict(lambda: [0, 0])
        for result in verified_functions(data):
            value = samples[result["function"]]
            value[0] += result["time-micros"]
            if value[1] is not None:
                value[1] = value[1] + result["rlimit"] if "rlimit" in result else None
        if not samples:
            cli.error(f"no successful nonzero --time-expanded function records in {path}")
        for function, (micros, limit) in samples.items():
            timing[role][path_key(function)].append((label, function, micros, limit, provenance))
        manifests.append({"label": label, "source_commit": commit, "path": str(path), "sha256": sha,
                          "provenance": provenance, "measured_functions": len(samples)})
    return timing, manifests


def suggested_post(source, leaf, category, sites, parsed):
    """Offer only an old/final goal at an identified mutable KernelK producer."""
    if category not in {"field", "unresolved", "raw-full", "carry"}:
        return ""
    if leaf["state_subject"] != "whole KernelK" or not leaf["declaration_bound_def_paths"]:
        return ""
    filename, _, location = leaf["feature_definition"].rpartition(":")
    if not filename or not location.isdecimal():
        return ""
    if any(site["enclosing_contract_scope"] == "full-K-pre-environment-snapshot" for site in sites):
        return ""
    if filename not in parsed:
        parsed[filename] = Source(source / filename)
    candidates = [fn for fn in parsed[filename].functions
                  if fn.location().rsplit(":", 1)[-1] == location and fn.name == leaf["producer"]]
    if len(candidates) != 1 or candidates[0].mode != "exec":
        return ""
    fn = candidates[0]
    body = fn.file.t[fn.body:fn.end]
    if any(token.startswith("kernel_step_boundary_") or token.endswith("_and_end_step") for token in body):
        return ""
    subject = "self" if "KernelK" in fn.owner and fn.mutable_self() else None
    contexts = []
    for param in fn.params:
        if subject is None and param[1:] == [":", "&", "mut", "KernelK"]:
            subject = param[0]
        if param[:2] == ["Tracked", "("] and param[4:8] == [":", "Tracked", "<", "&"]:
            if param[8:] == ["LocalContext", ">"]:
                contexts.append(f"{param[2]}.thread_id()")
            elif param[8:] == ["mut", "LocalContext", ">"]:
                contexts.append(f"old({param[2]}).thread_id()")
    if subject is None or len(contexts) != 1:
        return ""
    return f"ensures other_threads_holdings_kept(*old({subject}), *final({subject}), {contexts[0]})"


def source_pair_view(output, pairs, source_rows, owner_contracts, kernel_timing, families):
    by_pair = defaultdict(list)
    for row in source_rows:
        if row["baseline_definition"]:
            by_pair[row["family"], row["baseline_definition"], row["method"]].append(row)
    counts = {name: Counter() for name in families}
    records = []
    columns = ("source old/final R", "source carry", "only non-direct source evidence", "no source evidence",
               "source direct outside typed full/carry")
    for pair in sorted(pairs, key=leaf_key):
        key = leaf_key(pair)
        same = [row for row in by_pair[key] if row["current_definition"] == pair["current_definition"]]
        direct = [row for row in same if row["fixture_status"] == "fixture verified"
                  and row["scope"] in DIRECT_SOURCE_SCOPES]
        own_post = any(row["contract_scope"] == "full-K" and row["compiler_resolution"] == "unique DefPath"
                       and path_key(row["compiler_callee"]) in kernel_timing
                       for row in owner_contracts[pair["current_definition"], pair["producer"]])
        category = ("source old/final R" if direct and own_post else "source carry" if direct
                    else "only non-direct source evidence" if same else "no source evidence")
        extra = bool(direct) and pair["exclusive_status"] not in {"independent full", "raw-call full", "carried only"}
        counts[key[0]][category] += 1
        counts[key[0]]["source direct outside typed full/carry"] += extra
        records.append((*key, pair["current_definition"], pair["exclusive_status"], category, extra,
                        " | ".join(sorted({row["source_site"] for row in direct})),
                        " | ".join(sorted({row["fixture"] for row in direct}))))
    write_tsv(output / "source-only-pair-view.tsv",
              ["family", "lexical_definition", "producer", "current_definition", "typed_status",
               "model_source_status", "source_direct_outside_typed_full_or_carry", "source_sites", "verified_fixtures"],
              records)
    summary = [(name, *(count[column] for column in columns)) for name, count in sorted(counts.items())]
    total = sum(counts.values(), Counter())
    summary.append(("<all>", *(total[column] for column in columns)))
    write_tsv(output / "source-only-family-summary.tsv", ["family", *columns], summary)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("checkout", "lexical", "compiler", "reconciled", "output"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--source-pairs", type=Path)
    cli.add_argument("--section-evidence", type=Path, help="replayed retirement and window section appendix")
    cli.add_argument("--monolith-thir", type=Path, help="enable checked boot and unused-producer exclusions")
    cli.add_argument("--named-evidence", type=Path, help="original named report with verifier hash")
    cli.add_argument("--modeled-evidence", type=Path, help="original modeled report with verifier hash")
    cli.add_argument("--pagetable-evidence", type=Path, help="original page-table report with verifier hashes")
    cli.add_argument("--profile", nargs=3, metavar=("ROLE", "SOURCE_SHA", "JSON"), action="append", default=[])
    args = cli.parse_args()
    revision = git(args.checkout, "rev-parse", "HEAD")
    if git(args.checkout, "status", "--porcelain", "--untracked-files=no", "--", "src", "crates", "boot",
           "stepboundary/src", "stepboundary/Cargo.toml", "stepboundary/Cargo.lock"):
        cli.error("checkout has tracked changes to verified source")
    lexical = read_json(args.lexical / "metadata.json")
    compiler = read_json(args.compiler / "metadata.json")
    reconciliation = read_json(args.reconciled / "named-reconciliation-metadata.json")
    if (not lexical["source_tree_clean"] or
        {lexical["source_commit"], compiler["feature_commit"], compiler["lexical_source_commit"],
         reconciliation["source_commit"]} != {revision}):
        cli.error("checkout, clean lexical scan, compiler audit and reconciliation must share one source SHA")
    if digest(args.lexical / "leaves.tsv") != compiler["input_sha256"]["lexical_resolver"]:
        cli.error("compiler audit used a different lexical resolver output")
    accepted = set()
    for directory, name, selector in (
        (args.named_evidence, "named-theorem", lambda d: [d["verification_sha256"] if "verification_sha256" in d else d["input_sha256"]["proof.json"]]),
        (args.modeled_evidence, "modeled-write", lambda d: [d["proof_log_sha256"]]),
        (args.pagetable_evidence, "pagetable-writeback", lambda d: d["proof_logs_sha256"].values()),
    ):
        if directory:
            meta = read_json(directory / f"{name}-metadata.json")
            if meta["source_commit"] != revision:
                cli.error(f"{name} metadata belongs to a different source SHA")
            accepted.update(selector(meta))
    timing, profiles = load_profiles(cli, args.profile, revision, accepted)
    source_rows = []
    source_owner_sites = defaultdict(set)
    if args.source_pairs:
        meta = read_json(args.source_pairs / "source-pair-bindings-metadata.json")
        if meta["source_commit"] != revision:
            cli.error("source-only appendix belongs to a different source SHA")
        source_rows = tsv(args.source_pairs / "source-pair-bindings.tsv")
        for row in source_rows:
            if row["baseline_definition"] and row["source_site"]:
                source_owner_sites[row["family"], row["method"], row["current_definition"]].add(
                    row["source_site"] + " (" + row["scope"] + ")")

    forms = {}
    counts = defaultdict(Counter)
    rooted_counts = defaultdict(Counter)
    boundary = []
    with (args.lexical / "leaves.tsv").open(newline="", encoding="utf-8") as stream:
        for row in csv.reader(stream, delimiter="\t"):
            if row and row[0] == "leaf":
                forms[(row[1], row[2], row[3])] = row[4].partition(":")[0]
            elif row and row[0] == "field":
                counts[row[1]]
                rooted_counts[row[1]]
            elif row and row[0] == "site" and row[4] == "trusted-boundary":
                boundary.append((row[1], row[2], row[3], row[5], row[7], row[10]))
    pairs = tsv(args.reconciled / "named-pair-reconciliation.tsv")
    leaves = {leaf_key(row): row for row in tsv(args.compiler / "leaf-obligations.tsv")}
    if set(forms) != set(leaves) or set(leaves) != {leaf_key(pair) for pair in pairs} or len(pairs) != len(leaves):
        cli.error("lexical, compiler and reconciled pair identities disagree")
    sites = defaultdict(list)
    for row in tsv(args.compiler / "leaf-obligation-sites.tsv"):
        sites[leaf_key(row)].append(row)
    production_contracts = tsv(args.compiler / "production-contracts.tsv")
    contract_at = defaultdict(list)
    for row in production_contracts:
        contract_at[row["declaration"], row["producer"]].append(row)

    leaf_rows, measurement_rows = [], []
    parsed = {}
    for pair in sorted(pairs, key=leaf_key):
        key = leaf_key(pair)
        leaf = leaves[key]
        family, _, method = key
        named = json.loads(pair["named_theorem_evidence"])
        category = classify(pair, named)
        tallies = [counts[family]]
        if pair["boot_roots"]:
            tallies.append(rooted_counts[family])
        for tally in tallies:
            tally.update((forms[key], category))
        owner_sites = sorted({r["compiler_caller"] + " @ " + r["compiler_span"] for r in sites[key]
                              if r["site_origin"] == "direct-family-call" and r["compiler_caller"]})
        contracts = contract_at[pair["current_definition"], method]
        subject = pair["current_definition"]
        paths = set(filter(None, pair["bound_defpaths"].split(";")))
        paths.update(row["compiler_callee"] for row in contracts if row["compiler_resolution"] == "unique DefPath")
        kernel_samples = {sample for path in paths for sample in timing["kernel"].get(path_key(path), ())}
        fixture_samples = {(p["scope"], sample) for p in named for sample in timing["theorem"].get(p["fixture"], ())}
        for tally in tallies:
            if kernel_samples:
                tally["kernel timed"] += 1
            if fixture_samples:
                tally["fixture timed"] += 1
        for scope, samples in (("exact production function", [("", x) for x in kernel_samples]),
                               ("theorem fixture total", fixture_samples)):
            for evidence, sample in sorted(samples):
                label, function, micros, limit, provenance = sample
                measurement_rows.append((*key, scope, evidence, function, f"{micros / 1000:.3f}", limit, label, provenance))
        proposal = suggested_post(args.checkout, leaf, category, sites[key], parsed)
        if proposal:
            next_step = "Potential post at this producer, subject to proving the original preconditions and checking the environment cut"
        elif category in {"guarded", "pre-environment"}:
            next_step = "Use the original guard or saved endpoint at the owning transition"
        elif category == "production-old-final":
            next_step = "Existing original old/final contract"
        else:
            next_step = "Use the owning transition and its tracked permission or guard; resolve owner if no site is bound"
        guard = pair["production_guard"]
        if not guard and category == "guarded":
            guard = " | ".join(p["requires"] for p in named if p["fixture"] in DEPENDENT_OWNER_REMOVALS)
        leaf_rows.append((*key, subject, forms[key], category, pair["production_evidence"], pair["boot_roots"],
                          leaf["state_subject"], leaf["lexical_actor"], guard,
                          leaf["snapshot_endpoint"], leaf["holding_obligation"], " | ".join(owner_sites),
                          " | ".join(sorted(source_owner_sites[family, method, subject])),
                          proposal, next_step, "measured" if kernel_samples else "missing exact timing",
                          "measured" if fixture_samples else "missing exact timing", pair["named_theorem_evidence"]))
    args.output.mkdir(parents=True, exist_ok=True)
    columns = (*FORMS, *COVERAGE, "kernel timed", "fixture timed")
    def summarize(table, filename):
        total = sum(table.values(), Counter())
        records = [(family, *(counter[name] for name in columns)) for family, counter in sorted(table.items())]
        records.append(("<all>", *(total[name] for name in columns)))
        write_tsv(args.output / filename, ["family", *columns], records)
        return records
    summary = summarize(counts, "family-summary.tsv")
    summarize(rooted_counts, "family-rooted-summary.tsv")
    write_tsv(args.output / "per-leaf.tsv",
              ["family", "lexical_definition", "producer", "current_definition", "contract_form", "coverage",
               "production_evidence", "boot_roots", "state_subject", "actor", "guard", "snapshot_endpoint",
               "existing_obligation", "typed_owning_calls", "source_sites_and_scope", "candidate_ensures", "next_step",
               "kernel_timing",
               "fixture_timing", "exact_theorem_evidence"], leaf_rows)
    write_tsv(args.output / "leaf-timings.tsv",
              ["family", "lexical_definition", "producer", "scope", "evidence", "measured_function",
               "smt_ms", "rlimit", "profile", "provenance"], measurement_rows)
    owner_fields = list(production_contracts[0]) if production_contracts else []
    owner_rows = []
    for owner in production_contracts:
        samples = timing["kernel"].get(path_key(owner["compiler_callee"]), ()) if owner["compiler_resolution"] == "unique DefPath" else ()
        for sample in samples or [("", "", None, "", "missing exact timing")]:
            label, function, micros, limit, provenance = sample
            owner_rows.append((*(owner[key] for key in owner_fields), function,
                               "" if micros is None else f"{micros / 1000:.3f}", limit, label, provenance))
    write_tsv(args.output / "production-owners.tsv",
              [*owner_fields, "measured_function", "smt_ms", "rlimit", "profile", "provenance"], owner_rows)
    write_tsv(args.output / "model-boundaries.tsv",
              ["family", "site", "owner", "operation", "actor", "reason"], boundary)
    if args.source_pairs:
        source_pair_view(args.output, pairs, source_rows, contract_at, timing["kernel"], counts)
        fixture_paths = defaultdict(set)
        for name in timing["theorem"]:
            fixture_paths[name.rsplit("::", 1)[-1]].add(name)
        if source_rows:
            fields = list(source_rows[0])
            source_rows_out = []
            for row in source_rows:
                kind = ("historical/negative" if "boundary F is false" in row["scope"] else
                        "pre-environment section" if row["scope"].startswith("actual pre-environment section") else
                        "nested/owner" if "sequence" in row["scope"] or "owner" in row["scope"] else
                        "direct source cut")
                name = row["fixture"]
                if name.startswith("lib::"):
                    samples = timing["kernel"].get(path_key(name), ())
                else:
                    candidates = {name} if name in timing["theorem"] else fixture_paths[name]
                    samples = timing["theorem"].get(next(iter(candidates)), ()) if len(candidates) == 1 else ()
                if row["fixture_status"] != "fixture verified":
                    samples = ()
                for sample in samples or [("", "", None, "", "missing exact timing")]:
                    label, function, micros, limit, provenance = sample
                    timing_scope = "whole production owner" if name.startswith("lib::") else "fixture"
                    source_rows_out.append((*(row[key] for key in fields), kind, timing_scope, function,
                                            "" if micros is None else f"{micros / 1000:.3f}", limit, label, provenance))
            write_tsv(args.output / "source-only.tsv",
                      [*fields, "reported_scope", "timing_scope", "measured_function", "smt_ms", "rlimit", "profile", "provenance"],
                      source_rows_out)
    sections = []
    section_count = 0
    if args.section_evidence:
        meta = read_json(args.section_evidence / "section-boundaries-metadata.json")
        if (meta["source_commit"] != revision or meta["changes_typed_coverage"]
                or meta["monolith_thir_sha256"] != compiler["input_sha256"]["monolith_thir"]):
            cli.error("section appendix must use this frozen compiler audit without changing typed coverage")
        sections = tsv(args.section_evidence / "section-boundaries.tsv")
        if len(sections) != meta["rows"] or not sections:
            cli.error("section appendix row count differs from metadata")
        section_count = len(sections)
        write_tsv(args.output / "section-boundaries.tsv", list(sections[0]), [tuple(r.values()) for r in sections])
        (args.output / "section-boundaries-metadata.json").write_text(json.dumps(meta, indent=2) + "\n")
    if args.monolith_thir and digest(args.monolith_thir) != compiler["input_sha256"]["monolith_thir"]:
        cli.error("terminal accounting must use the compiler audit's monolith THIR")
    terminal = terminal_rows(pairs, source_rows, sections, args.compiler, args.monolith_thir,
                             DIRECT_SOURCE_SCOPES, classify)
    if len(terminal) != reconciliation["lexical_pairs"]:
        cli.error("terminal accounting dropped lexical pairs")
    write_tsv(args.output / "level1-terminal.tsv", list(terminal[0]), [tuple(row.values()) for row in terminal])
    terminal_counts = defaultdict(Counter)
    for row in terminal:
        for family in (row["family"], "<all>"):
            for column, selected in (("all", True), ("strict root", row["strict_roots"]), ("root index union", row["root_index_union"])):
                if selected:
                    terminal_counts[family, column][row["status"]] += 1
    write_tsv(args.output / "level1-terminal-summary.tsv",
              ("family", "population", "status", "pairs"),
              [(family, population, status, count)
               for (family, population), summary in sorted(terminal_counts.items())
               for status, count in sorted(summary.items())])
    (args.output / "report-metadata.json").write_text(json.dumps(
        {"source_commit": revision, "source_only_rows": len(source_rows), "model_boundary_rows": len(boundary),
         "lexical_leaf_pairs": len(leaf_rows), "profiles": profiles,
         "missing_kernel_profile": not timing["kernel"],
         "missing_theorem_profile": not timing["theorem"],
         "missing_source_appendix": args.source_pairs is None, "section_evidence_rows": section_count}, indent=2) + "\n")
    print(" | ".join(("family", *columns)))
    for row in summary:
        print(" | ".join(map(str, row)))


if __name__ == "__main__":
    main()
