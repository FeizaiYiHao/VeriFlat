"""Record what each mutation pair and its typed edges still need to prove."""
import csv
import re
from collections import Counter, defaultdict


CALL_SPAN = re.compile(r"^.*?\.rs:(\d+):(\d+): (\d+):(\d+)")


def call_contains_site(compiler_span, source_site):
    if not source_site or not (match := CALL_SPAN.match(compiler_span)):
        return False
    _, line, column = source_site.rsplit(":", 2)
    start_line, start_column, end_line, end_column = map(int, match.groups())
    return (start_line, start_column) <= (int(line), int(column)) < (end_line, end_column)


def production_by_defpath(output):
    with (output / "production-contracts.tsv").open(newline="", encoding="utf-8") as source:
        return {
            row["compiler_callee"]: row
            for row in csv.DictReader(source, delimiter="\t")
            if row["compiler_resolution"] == "unique DefPath"
        }


def definition_paths(repo, leaves, graph, relocate, location, inventory_module):
    requested = defaultdict(set)
    for _, baseline, operation, *_ in leaves:
        if (site := relocate(baseline)) and site.startswith(("src/", "crates/", "boot/")):
            file, line = site.rsplit(":", 1)
            requested[file].add((int(line), operation))

    by_operation = defaultdict(list)
    inv = inventory_module(repo)
    for file, targets in requested.items():
        if not (repo / file).is_file():
            continue
        for fn in inv.Source(repo / file).functions:
            start = int(fn.location().rsplit(":", 1)[1])
            if (start, fn.name) in targets:
                end = int(fn.file.location(fn.end).rsplit(":", 1)[1])
                by_operation[fn.name].append((file, start, end))

    resolved = defaultdict(set)
    for caller, events in graph.items():
        operation = caller.rsplit("::", 1)[-1]
        if operation not in by_operation:
            continue
        for event in events:
            if site := location(event["call_span"]):
                file, raw_line = site.rsplit(":", 1)
                line = int(raw_line)
                for source, start, end in by_operation[operation]:
                    if source == file and start <= line <= end:
                        resolved[(f"{source}:{start}", operation)].add(caller)
    return resolved


def report(output, definitions, leaves, sites, details, proof, monolith, boot, roots, boot_roots, key, location, relocate, write_rows):
    contracts = production_by_defpath(output)
    adapters = defaultdict(set)
    for theorem, fixture, declaration, operation, kind, _, families, _, _ in proof:
        if declaration and "real-call adapter" in kind and not kind.startswith("unclassified"):
            for family in families.split(","):
                adapters[family.strip(), declaration, operation].add(f"{theorem} {fixture} ({kind})")

    calls = defaultdict(set)
    for events, is_boot in [(monolith, False), (boot, True)]:
        for event in events:
            if event["event"] != "call" or not event["callee_def_id"]:
                continue
            caller = key(event["caller_def_path"])
            callee = key(event["callee_def_path_or_call_type"])
            span = event["call_span"]
            site = location(span, boot=is_boot)
            root_ids = boot_roots[caller, callee, site] if is_boot else roots[caller]
            calls[callee].add((caller, span, site, ",".join(sorted(root_ids))))

    producer_rows = []
    site_rows = set()
    for family, declaration, operation, named_contract, _, _, root_ids, defpaths, _ in leaves:
        actual = relocate(declaration)
        paths = sorted(definitions[actual, operation])
        strict_paths = paths
        if not paths and defpaths:
            paths = defpaths.split(";")
        pair = family, declaration, operation
        subject, actor = details[pair]
        candidates = sorted(adapters[family, declaration, operation] | adapters[family, actual, operation])
        contract = contracts.get(strict_paths[0], {}) if len(strict_paths) == 1 else {}
        scope = contract.get("contract_scope", "") if contract.get("declaration") == actual else ""
        guard = contract.get("guard", "") if scope else ""
        endpoint = contract.get("snapshot_endpoint", "") if scope else ""
        if scope == "full-K":
            proof_status = "production-whole-contract"
        elif scope == "full-K-guarded":
            proof_status = "production-whole-guard-obligation"
        elif scope == "full-K-carried":
            proof_status = "production-whole-section-carry"
        elif scope == "full-K-pre-environment-snapshot":
            proof_status = "production-whole-pre-environment-snapshot"
        elif scope.startswith("local-"):
            proof_status = "production-field-only"
        elif candidates:
            proof_status = "adapter-only-precondition-obligation"
        else:
            proof_status = "unresolved"
        reachability = "root-evidence" if root_ids else "no-root-evidence"
        holding_obligation = {
            "production-whole-contract": "ordinary callee preconditions; no additional guard",
            "production-whole-guard-obligation": "callee preconditions and guard at this call",
            "production-whole-section-carry": "bind section-start snapshot and discharge carried input relation",
            "production-whole-pre-environment-snapshot": "use the returned pre-environment KernelK snapshot as the post-state; establish framing across environment separately",
            "production-field-only": "callee preconditions and whole-K lift with actor ownership and other-field framing",
            "adapter-only-precondition-obligation": "bind production call to adapter and discharge adapter premises",
            "unresolved": "establish actor, target holdings, and whole-K effect at a verified boundary",
        }[proof_status]
        if contract.get("named_postcondition") == "other_thread_cells_kept" and scope:
            holding_obligation = "bind actor and retained cells; establish ordering-ID constraints and whole-K lift separately"
        if scope == "local-LockedMap-peer-alignment":
            holding_obligation = "bind the real actor and establish peer pre-alignment, concrete holdings framing, and whole-K lift separately"
        if declaration.startswith("src/locks/locked_map.rs:") and len(strict_paths) == 1:
            if operation == "insert_with_perm":
                holding_obligation = "bind actor to supplied permission; every other observer must lack a token at the inserted key"
            elif operation == "remove_with_perm":
                holding_obligation = "prove no other observer held the removed entry before the call"
        lexical_classes = sorted({row[-1] for row in sites[pair] if row[-1]})
        if declaration.startswith("src/locks/") and named_contract != "inline":
            obligation_kind = "named-reusable-lock-primitive"
        elif subject == "whole KernelK":
            obligation_kind = "whole-K producer"
        else:
            obligation_kind = "field-or-payload producer"
        producer_rows.append((*pair, actual, ";".join(paths), proof_status, guard, "; ".join(candidates),
                              reachability, root_ids, subject, actor, holding_obligation, ";".join(strict_paths), obligation_kind, ";".join(lexical_classes), endpoint))
        family_calls = set()
        for lexical_site, evidence, event, caller, span, target, event_roots, lexical_class in sites[pair]:
            feature_site = relocate(lexical_site)
            matches_call = event == "call" and call_contains_site(span, feature_site)
            if matches_call:
                family_calls.add((caller, span, target))
            edge_status = proof_status if len(strict_paths) == 1 and target == strict_paths[0] and matches_call else "unresolved"
            enclosing = contracts.get(caller, {})
            site_rows.add((*pair, "lexical", lexical_site, feature_site, evidence, event,
                           caller, span, target, edge_status, event_roots, enclosing.get("contract_scope", ""),
                           enclosing.get("declaration", ""), lexical_class,
                           endpoint if edge_status == proof_status else ""))
        for callee in paths:
            for caller, span, site, event_roots in calls[callee]:
                matched_family = (caller, span, callee) in family_calls
                if len(strict_paths) != 1:
                    kind = "candidate-direct-call"
                elif matched_family:
                    kind = "direct-family-call"
                else:
                    kind = "direct-callee-call-family-unbound"
                edge_status = proof_status if matched_family or scope.startswith("full-K") else "unresolved"
                enclosing = contracts.get(caller, {})
                site_rows.add((*pair, kind, "", site, "typed call", "call", caller, span, callee,
                               edge_status, event_roots, enclosing.get("contract_scope", ""),
                               enclosing.get("declaration", ""), "", endpoint if edge_status == proof_status else ""))
    write_rows(output / "leaf-obligations.tsv",
               ["family", "baseline_definition", "producer", "feature_definition", "compiler_def_paths",
                "producer_evidence", "guard", "adapter_candidates", "reachability", "boot_root_ids",
                "state_subject", "lexical_actor", "holding_obligation", "declaration_bound_def_paths", "obligation_kind", "lexical_classes", "snapshot_endpoint"],
               producer_rows)
    write_rows(output / "leaf-obligation-sites.tsv",
               ["family", "baseline_definition", "producer", "site_origin", "baseline_site", "feature_site",
                "alignment", "event", "compiler_caller", "compiler_span", "compiler_target",
                "producer_evidence", "boot_root_ids", "enclosing_contract_scope", "enclosing_contract_source", "lexical_class", "snapshot_endpoint"],
               sorted(site_rows))
    return dict(sorted(Counter(row[5] for row in producer_rows).items()))
