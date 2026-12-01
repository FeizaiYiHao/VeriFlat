#!/usr/bin/env python3
"""Summarize per-leaf obligations without inheriting coverage from callers."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path


STATUSES = {
    "production-whole-contract": "whole",
    "production-whole-section-carry": "carried",
    "production-whole-guard-obligation": "guarded",
    "production-whole-pre-environment-snapshot": "pre_environment",
    "production-field-only": "field",
    "adapter-only-precondition-obligation": "adapter",
    "unresolved": "unresolved",
}


def rows(directory, name):
    with (directory / name).open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def write(directory, name, fields, records):
    with (directory / name).open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(fields)
        writer.writerows(records)


def lexical_counts(directory):
    with (directory / "leaves.tsv").open(newline="", encoding="utf-8") as stream:
        return Counter((row[1], row[2].rsplit(":", 1)[0], row[3]) for row in csv.reader(stream, delimiter="\t")
                       if row and row[0] == "leaf")


def compare(directory, feature, baseline):
    current, prior = lexical_counts(feature), lexical_counts(baseline)
    write(directory, "lexical-identity-delta.tsv", ["family", "definition_file", "operation", "baseline", "feature"],
          ((*site, prior[site], current[site]) for site in sorted(prior.keys() | current.keys())
           if prior[site] != current[site]))
    return {
        "baseline_commit": json.loads((baseline / "metadata.json").read_text())["source_commit"],
        "baseline_leaf_pairs": sum(prior.values()),
        "added_operation_identities_and_multiplicities": sum((current - prior).values()),
        "removed_operation_identities_and_multiplicities": sum((prior - current).values()),
    }


def summarize(directory, lexical, main):
    leaves = rows(directory, "leaf-obligations.tsv")
    sites = rows(directory, "leaf-obligation-sites.tsv")
    fixtures = rows(directory, "proof-bindings.tsv")
    family_counts = defaultdict(Counter)
    unproved = defaultdict(set)
    leaf_status = {}
    leaf_actors = {}
    for leaf in leaves:
        family = leaf["family"]
        status = STATUSES[leaf["producer_evidence"]]
        family_counts[family][status] += 1
        identity = family, leaf["baseline_definition"], leaf["producer"]
        leaf_status[identity] = status
        leaf_actors[identity] = leaf["lexical_actor"]
        if leaf["reachability"] == "root-evidence":
            family_counts[family][status + "_rooted"] += 1
        if status == "unresolved":
            unproved[leaf["baseline_definition"], leaf["producer"]].add(family)
    counts = sum(family_counts.values(), Counter())
    columns = [v + suffix for v in STATUSES.values() for suffix in ("", "_rooted")]
    write(directory, "family-summary.tsv", ["family", *columns],
          [(family, *(count[column] for column in columns)) for family, count in sorted(family_counts.items())]
          + [("<all>", *(counts[column] for column in columns))])

    nested = set()
    typed_calls = defaultdict(set)
    nested_calls = defaultdict(set)
    targets = defaultdict(set)
    rooted_families = defaultdict(set)
    for site in sites:
        if not site["boot_root_ids"] or site["event"] != "call":
            continue
        family = site["family"]
        definition, producer = site["baseline_definition"], site["producer"]
        key = definition, producer
        status = leaf_status[(family, *key)]
        provenance = site["site_origin"]
        caller, span, target = site["compiler_caller"], site["compiler_span"], site["compiler_target"]
        contract = site["enclosing_contract_scope"]
        if family in unproved.get(key, set()) and provenance == "direct-family-call":
            typed_calls[key].add((caller, span, target))
            targets[key].add(target)
            rooted_families[key].add(family)
            if contract == "full-K":
                nested_calls[key].add((caller, span, target))
        if status != "whole" and contract.startswith("full-K") and provenance != "lexical":
            nested.add((family, definition, producer, status, provenance, caller, span, target,
                        contract, site["enclosing_contract_source"], site["boot_root_ids"]))
    bound_edges = {(r["compiler_caller"], r["compiler_span"], r["compiler_target"])
                   for r in sites if r["site_origin"] == "direct-family-call" and r["boot_root_ids"]}
    nested = {r for r in nested if r[4] == "direct-family-call" or r[5:8] not in bound_edges}
    write(directory, "outer-contract-subcalls.tsv",
          ["family", "leaf_definition", "leaf_producer", "leaf_contract", "binding", "caller", "span", "callee",
           "enclosing_contract_scope", "enclosing_contract_source", "root_ids"], sorted(nested))
    ranked = sorted(typed_calls, key=lambda k: (-len(typed_calls[k]), k))
    ranking_columns = ["definition", "producer", "bound_families", "resolved_targets", "distinct_rooted_direct_calls",
                       "calls_with_full_K_enclosing_contract", "lexical_actor_expressions"]
    ranking = [(*k, ";".join(sorted(rooted_families[k])), ";".join(sorted(targets[k])),
                len(typed_calls[k]), len(nested_calls[k]),
                ";".join(sorted({leaf_actors[(family, *k)] for family in rooted_families[k]})))
               for k in ranked]
    write(directory, "remaining-producers.tsv", ranking_columns, ranking)
    write(directory, "priority-producers.tsv", ["rank", *ranking_columns, "sample_rooted_caller", "sample_typed_span"],
          [(index, *row, *min(typed_calls[key])[:2])
           for index, (key, row) in enumerate(zip(ranked[:10], ranking[:10]), 1)])
    negative = [(r["theorem_site"], r["fixture"], r["proof_kind"], r["production_site"], r["operation"],
                 r["fixture_call_site"], r["receiver_evidence"])
                for r in fixtures if "no positive coverage" in r["proof_kind"]]
    write(directory, "conditional-evidence.tsv", ["theorem", "fixture", "evidence", "target", "operation", "call", "scope"],
          sorted(negative))
    diagnostics = {
        "family_leaf_counts": {column: counts[column] for column in columns},
        "distinct_calls_to_leaves_without_whole_contract_under_whole_caller": len({(r[5], r[6], r[7]) for r in nested}),
        "conditional_regression_rows": len(negative),
        "unresolved_producers_with_rooted_direct_family_calls": len(ranked),
    }
    if main:
        diagnostics["lexical_revision_comparison"] = compare(directory, lexical, main)
    path = directory / "metadata.json"
    metadata = json.loads(path.read_text())
    metadata.update(diagnostics)
    path.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("lexical", type=Path)
    parser.add_argument("--main-lexical", type=Path)
    args = parser.parse_args()
    summarize(args.report, args.lexical, args.main_lexical)


if __name__ == "__main__":
    main()
