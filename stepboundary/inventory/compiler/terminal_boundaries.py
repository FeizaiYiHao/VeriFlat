"""Account for each lexical pair at its strongest verified cut."""

import csv
import json
import re
from collections import defaultdict


def read_tsv(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def key(row, op):
    return row["family"], row["baseline_definition"], row[op]


def joined(values):
    return " | ".join(sorted(set(filter(None, values))))


def location(site):
    match = re.match(r"(.+\.rs:\d+)", site)
    return match[1] if match else site


def terminal_rows(pairs, source_rows, sections, compiler, monolith, direct_scopes, classify):
    verified_source = defaultdict(list)
    for row in source_rows:
        if row["baseline_definition"] and row["fixture_status"] == "fixture verified":
            verified_source[key(row, "method")].append(row)

    trusted_source = defaultdict(list)
    for row in source_rows:
        if row["baseline_definition"] and row["fixture_status"] == "trusted atomic/internal event":
            if row["scope"].endswith("; exact THIR site"):
                trusted_source[key(row, "method")].append(row)

    callers = defaultdict(set)
    for row in read_tsv(compiler / "leaf-obligation-sites.tsv"):
        if row["site_origin"] == "direct-family-call":
            callers[key(row, "producer")].add(location(row["compiler_span"]))

    phase = defaultdict(set)
    for row in read_tsv(compiler / "roots.tsv"):
        phase[row["root_id"]].add(row["phase"])

    cold_target = "pagetable_concurrent::pagetable_concurrent_impl_remove_base::{impl#0}::remove_l2_entry"
    process_target = "proc::thread_util_t::{impl#0}::retype_region_and_insert"
    process_boot = "proc::thread_util_t::retype_process_region_as_unlocked_singleton"
    dead_checked = False
    boot_checked = False
    if monolith:
        typed = read_tsv(monolith)
        def suffix(row, field):
            return row[field].partition("::")[2]

        cold = [r for r in typed if r["event"] == "body" and suffix(r, "caller_def_path") == cold_target]
        if len(cold) == 1:
            dead_checked = not any(r["event"] == "call" and r["callee_def_id"] == cold[0]["caller_def_id"] for r in typed)
        process_calls = [r for r in typed if r["event"] == "call" and suffix(r, "callee_def_path_or_call_type") == process_target
                         and r["mutable_argument"] == "0" and r["argument_source"] == "prc_mp"]
        boot_checked = len(process_calls) == 1 and suffix(process_calls[0], "caller_def_path") == process_boot

    checked_sections = defaultdict(list)
    raw_page_releases = []
    for row in sections:
        if row["evidence"] == "exact raw page release R via verified exclusive slot contract":
            raw_page_releases.append(row)
        elif row["evidence"] == "exact raw removal R with verified production guards":
            checked_sections["remove_with_perm"].append(row)
        elif row["evidence"] == "direct scoped R in verified actor body":
            checked_sections[row["owner"].rsplit("::", 1)[-1]].append(row)
        elif row["evidence"] in {"exact immediate child with R at verified owner", "raw R reflected over sole actor backup write"}:
            checked_sections[row["typed_edges"].rsplit("::", 1)[-1]].append(row)
        elif row["evidence"] == "guarded direct R with checked live caller writer premises":
            checked_sections["kill_container_retire_detach"].append(row)
        elif row["evidence"] in {
            "external T over two guarded producer edges", "external T over adjacent verified producer edges",
        }:
            checked_sections["kill_container_retire_fill_pools"].append(row)

    rows = []
    for pair in sorted(pairs, key=lambda row: key(row, "producer")):
        identity = key(pair, "producer")
        family, _, operation = identity
        named = json.loads(pair["named_theorem_evidence"])
        category = classify(pair, named)
        modeled = verified_source[identity]
        independent = [
            r for r in modeled if r["scope"] in direct_scopes
            or ("; checked owner " in r["scope"] and r["scope"].endswith("; exact THIR site")
                and r["scope"].partition(";")[0] in {
                    "direct guarded fixture", "trusted event direct fixture",
                })
        ]
        limits = [r for r in modeled if r["scope"] in {
            "raw section carry; allocator invariant false until ghost writeback",
            "write-root backup invariant fails until refresh",
            "ownership invariant false at raw cut when the ownership bit changes",
            "page permission invariant false until payload writeback",
        }]
        declared_targets = {target.partition("::")[2] for target in pair["bound_defpaths"].split(";") if target}
        locally_verified = [
            row for row in checked_sections[operation] if row["owner"] in declared_targets
            or (row["typed_edges"] in declared_targets
                and (row["evidence"] != "exact raw removal R with verified production guards" or row["family"] == family))
            or pair["current_definition"] in row["direct_contract_sites"].split(" | ")
        ]
        all_roots = set(filter(None, pair["root_index_union"].split(",")))
        root_phases = set().union(*(phase[r] for r in all_roots))
        strict_phases = set().union(*(phase[r] for r in pair["boot_roots"].split(",") if r))
        status = {
            "production-old-final": "production old/final",
            "raw-full": "raw fixture with resolved production route",
            "carry": "carry with resolved production route",
            "guarded": "guarded producer or fixture; caller discharge pending",
            "pre-environment": "pre-environment endpoint; caller continuation pending",
            "field": "field contract or adapter; whole-K binding pending",
            "unresolved": "unresolved",
        }[category]

        trusted = trusted_source[identity]
        trusted_sites = {location(r["source_site"]) for r in trusted}
        if strict_phases == {"boot"} and boot_checked and (family, operation) == ("prc_mp", "retype_region_and_insert"):
            status = "boot-only process instantiation"
        elif dead_checked and not all_roots and (family, operation) == ("pt_lower", "remove_l2_entry"):
            status = "no direct caller of CPU page-table method"
        elif locally_verified:
            status = "verified scoped endpoint" if category != "guarded" else "verified guarded call-site endpoint"
        elif category in {"field", "unresolved"}:
            if trusted_sites and callers[identity] == trusted_sites and not independent:
                status = "trusted event boundary; no independent raw R"
            elif independent:
                unclosed = any(r["scope"] == "sole typed child then actor lower-backup refresh" for r in modeled)
                status = ("verified exact path; other raw path pending" if unclosed else "verified exact source writeback")
            elif modeled:
                status = "verified owner or modeled evidence only"

        evidenced_calls = {
            location(route.rsplit(" -> ", 1)[-1])
            for p in named if p["scope"] in {"whole-K direct fixture", "whole-K carried direct fixture"}
            for field in ("production_calls", "two_hop")
            for route in p[field].split(";") if route
        }
        evidenced_calls.update(location(r["source_site"]) for r in independent)
        evidenced_calls.update(location(r["section_end"]) for r in locally_verified
                                if r["evidence"] == "exact raw removal R with verified production guards")
        page_release_sites = {
            r["section_end"] for r in raw_page_releases
            if r["family"] == family and r["typed_edges"] in declared_targets and operation == "wunlock"
        }
        evidenced_calls.update(location(site) for site in page_release_sites)
        pending_typed = callers[identity] - evidenced_calls
        if independent and pending_typed and category in {"field", "unresolved"}:
            status = (
                "verified exact writeback and trusted event boundary"
                if pending_typed <= trusted_sites
                else "verified exact path; other typed route pending"
            )
        rows.append(dict(family=family, definition=pair["current_definition"], producer=operation,
                         strict_roots=pair["boot_roots"], root_index_union=pair["root_index_union"],
                         root_phases=",".join(sorted(root_phases)), strict_proof_category=category, status=status,
                         guard=pair["production_guard"], compiler_defpaths=pair["bound_defpaths"],
                         typed_direct_sites=joined(callers[identity]),
                         direct_sites_without_fixture_route=joined(pending_typed) if category != "production-old-final" else "",
                         exact_source_sites=joined([*(r["source_site"] for r in independent), *page_release_sites]),
                         raw_invariant_failure_sites=joined(r["source_site"] for r in limits),
                         raw_invariant_failure=joined(r["scope"] for r in limits),
                         modeled_scope=joined(r["scope"] for r in [*modeled, *trusted]),
                         section_cut=joined([*(r["section_end"] for r in locally_verified), *page_release_sites])))
    return rows
