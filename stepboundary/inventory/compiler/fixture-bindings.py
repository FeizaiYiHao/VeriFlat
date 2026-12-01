"""Find fixture-to-production edges using the same receiver parser as the lexical inventory."""
import importlib.util
import re
import sys
from collections import defaultdict
from pathlib import Path

SUFFIX = re.compile(r"(?:_with_(?:full_)?holdings_kept|_implies_other_threads_holdings_kept)$")


def inventory_module(repo):
    spec = importlib.util.spec_from_file_location("stepboundary_inventory_source", Path(__file__).resolve().parents[1] / "inventory.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    return module


MEMBERSHIP_FAMILIES = {
    "SchedulerUnLockedMap": ("sched_mp", "shards"),
    "PageAllocatorUnLockedMap < ALLOCATOR_SIZE_4K >": ("allc_4k_mp", "cpu_caches"),
    "CpuOfflineFlagsUnLockedMap": ("cpu_offline_mp", "flags"),
}


def observer_membership_fixture(fn, ensures, relative):
    if relative != "stepboundary/src/unlocked_map_membership.rs" or fn.mode != "exec":
        return None
    for alias, (family, member) in MEMBERSHIP_FAMILIES.items():
        if ("map : & mut " + alias).split() not in fn.params:
            continue
        if (
            f"final ( map ) . spec_index ( peer_key ) . {member} . spec_index ( cpu ) == old ( map ) . spec_index ( peer_key ) . {member} . spec_index ( cpu )" not in ensures
            or f"final ( map ) . spec_index ( peer_key ) . {member} . lock_id_by_index ( cpu ) == old ( map ) . spec_index ( peer_key ) . {member} . lock_id_by_index ( cpu )" not in ensures
        ):
            return None
        source = fn.file
        candidates = []
        for i in range(fn.body + 1, fn.end - 3):
            head = source.t[i:i + 4]
            if head[:2] == ["map", "."] and head[2] in {"insert_with_perm", "remove_with_perm"} and head[3] == "(":
                candidates.append((family, source.site(i), head[2]))
        return candidates[0] if len(candidates) == 1 else None
    return None


def observer_quota_fixture(fn, ensures, relative):
    if relative != "stepboundary/src/allocator_quota.rs" or fn.mode != "exec":
        return None
    if "map : & mut PageAllocatorUnLockedMap < ALLOCATOR_SIZE_4K >".split() not in fn.params:
        return None
    target = "( peer_key ) . quota"
    if (
        f"final ( map ) . spec_index {target} == old ( map ) . spec_index {target}" not in ensures
        or f"final ( map ) . spec_index {target} . lock_id ( ) == old ( map ) . spec_index {target} . lock_id ( )" not in ensures
    ):
        return None
    source = fn.file
    sites = [
        source.site(i) for i in range(fn.body + 1, fn.end - 3)
        if source.t[i:i + 4] == ["map", ".", "wlock_quota", "("] and i + 3 in source.pair
        and source.t[i + 4:source.pair[i + 3]] == "target , Tracked ( lctx ) , Ghost ( PageSize :: SZ4k )".split()
    ]
    return sites[0] if len(sites) == 1 else None


def proof_blocks(repo, path):
    inv = inventory_module(repo)
    source = inv.Source(path)
    spans = [(source.offsets[i + 1], source.offsets[source.pair[i + 1]])
             for i, word in enumerate(source.t[:-1]) if word == "proof"
             and source.t[i + 1] == "{" and i + 1 in source.pair]
    return source.lines, spans


def in_block(lines, spans, line, column):
    if not 0 < line <= len(lines):
        return False
    offset = lines[line - 1] + column
    return any(start <= offset <= end for start, end in spans)


def declared_fixture_sources(repo, inventory):
    root = repo / "stepboundary/src/lib.rs"
    pending = [root] if root.is_file() else []
    visited = set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        source = inventory.Source(path)
        yield source
        base = path.parent if path.stem in {"lib", "mod"} else path.parent / path.stem
        for i, token in enumerate(source.t[:-2]):
            if token != "mod" or source.t[i + 2] != ";" or not inventory.IDENT.fullmatch(source.t[i + 1]):
                continue
            name = source.t[i + 1]
            files = [p for p in (base / f"{name}.rs", base / name / "mod.rs") if p.is_file()]
            if len(files) == 1:
                pending.append(files[0])


def scans(repo, resolved, graph, roots, key, location, relocate):
    inv = inventory_module(repo)
    field_names = {row[1]: row[2] for row in resolved if row[0] == "field"}
    payload = defaultdict(set)
    for row in resolved:
        if row[0] == "field":
            for token in re.findall(r"\b[A-Z][A-Za-z_0-9]*\b", row[2]):
                payload[token].add(row[1])
    definitions, from_source = defaultdict(list), {}
    for path in sorted((repo / "src").rglob("*.rs")):
        production_file = inv.Source(path)
        for fn in production_file.functions:
            if fn.mode == "spec":
                continue
            definitions[fn.name].append(fn)
            from_source[fn.location().removeprefix(str(repo) + "/")] = fn

    site_targets = defaultdict(set)
    producer_fields = defaultdict(set)
    for row in resolved:
        if row[0] == "site" and row[6]:
            family, producer, operation, target = row[1], row[3], row[5], row[6]
            site_targets[(family, operation)].add(relocate(target) or target)
            if family in field_names:
                producer_fields[relocate(producer) or producer].add(family)
        elif row[0] == "leaf":
            producer_fields[relocate(row[2]) or row[2]].add(row[1])

    caller_sources = defaultdict(set)
    for caller, calls in graph.items():
        for event in calls:
            site = location(event["call_span"])
            if site:
                file, line = site.rsplit(":", 1)
                caller_sources[(caller.rsplit("::", 1)[-1], file)].add((caller, int(line)))

    def producer_roots(fn):
        site = fn.location().removeprefix(str(repo) + "/")
        file, line = site.rsplit(":", 1)
        lo = int(line)
        hi = int(fn.file.location(fn.end).rsplit(":", 1)[-1])
        return set().union(*(roots[caller] for caller, at in caller_sources[(fn.name, file)] if lo <= at <= hi))

    def calls(fn):
        file = fn.file
        found = {}
        for occurrence, defs in inv.collect(fn, definitions, field_names, payload, payload, {}):
            family, absolute, _, _, role, operation, _, _, expression = occurrence
            if role not in {"K-delegation", "field-delegation", "borrow-consumer", "method-candidate",
                             "ambiguous-method", "mut-borrow", "interleaving-boundary"}:
                continue
            position = absolute.removeprefix(str(repo) + "/")
            choices = {candidate.location().removeprefix(str(repo) + "/") for candidate in defs}
            known = site_targets[(family, operation)]
            if family == "<KernelK>":
                choices = {d.location().removeprefix(str(repo) + "/") for d in defs if "KernelK" in d.owner}
            elif known:
                choices = (choices & known) or known
            if family == "thrd_mp" and operation in {"borrow_mut_typed", "insert_with_perm", "remove_with_perm"}:
                choices = {d.location().removeprefix(str(repo) + "/") for d in definitions[operation]
                           if "LockedMap" in d.owner and d.mutable_self()}
            if family == "cpu_hw_cr3_pcid" and operation == "store" and "[" in expression:
                choices = {d.location().removeprefix(str(repo) + "/") for d in definitions[operation]
                           if d.owner == ["AtomicPcidCr3"]}
            if not choices:
                continue
            receiver = re.split(r"\s+(?:\.|\[|\()", expression, maxsplit=1)[0].strip()
            found[position, family, operation] = (choices, receiver, role)
        return found

    facts = []
    for source in declared_fixture_sources(repo, inv):
        for fn in source.functions:
            if fn.mode == "spec":
                continue
            site = fn.location().removeprefix(str(repo) + "/")
            ensures = [" ".join(clause) for clause in fn.ensures]
            negative = any(text.startswith("! other_threads_holdings_kept") for text in ensures)
            refuses_membership = (
                site.startswith("stepboundary/src/unlocked_map_membership.rs:")
                and "! map . spec_index ( key ) . nested_locks_free_or_write_held_by ( Some ( actor . thread_id ( ) ) )" in ensures
            )
            if refuses_membership:
                facts.append((site, fn.name, "", "", "membership guard refusal; no positive coverage",
                              "", "", "", "proved membership guard is false"))
                continue
            membership = observer_membership_fixture(fn, ensures, site.rsplit(":", 1)[0])
            if membership:
                family, call_site, operation = membership
                candidates = [d for d in definitions[operation] if "UnLockedMap" in d.owner and d.mutable_self()
                              and d.location().removeprefix(str(repo) + "/").startswith("src/locks/unlocked_map.rs:")]
                if len(candidates) == 1:
                    definition = candidates[0]
                    target = definition.location().removeprefix(str(repo) + "/")
                    facts.append((site, fn.name, target, operation, "observer-cell real-call adapter",
                                  call_site.removeprefix(str(repo) + "/"), family,
                                  ",".join(sorted(producer_roots(definition))), "typed map alias; concrete observer cell and lock id"))
                    continue
            quota = observer_quota_fixture(fn, ensures, site.rsplit(":", 1)[0])
            if quota:
                candidates = [d for d in definitions["wlock_quota"] if "UnLockedMap" in d.owner
                              and "PageAllocator" in d.owner and d.mutable_self()
                              and d.location().removeprefix(str(repo) + "/").startswith("src/allocator/page_allocator_map.rs:")]
                if len(candidates) == 1:
                    definition = candidates[0]
                    target = definition.location().removeprefix(str(repo) + "/")
                    facts.append((site, fn.name, target, "wlock_quota", "observer-cell real-call adapter",
                                  quota.removeprefix(str(repo) + "/"), "allc_4k_mp",
                                  ",".join(sorted(producer_roots(definition))), "4K quota alias; concrete observer cell and lock id"))
                    continue
            whole = any(text.startswith("other_threads_holdings_kept ( * old") for text in ensures)
            carried = any(text.startswith("other_threads_holdings_kept (") for text in ensures)
            thread = any(text.startswith("other_threads_thread_holdings_kept (") for text in ensures)
            shape = "whole-K" if whole else ("whole-K carried from section start" if carried else ("thread-map" if thread else "unclassified-contract"))
            if fn.mode == "proof":
                facts.append((site, fn.name, "", "", "proof function; no executable binding", "", "", "", ""))
                continue
            if not (negative or whole or carried or thread or SUFFIX.search(fn.name)):
                continue
            edges = calls(fn)
            stem = SUFFIX.sub("", fn.name)
            relevant = {entry: value for entry, value in edges.items() if entry[2] == stem}
            if negative:
                # A preparatory lock call is not evidence for a failed membership transition.
                membership = {"insert_with_perm", "remove_with_perm", "remove_process_and_reclaim_4k_page_perm"}
                relevant = {entry: value for entry, value in edges.items() if entry[2] in membership}
                if len(relevant) != 1 or any(len(targets) != 1 or not targets <= from_source.keys()
                                             for targets, _, _ in relevant.values()):
                    facts.append((site, fn.name, "", "", "negative witness; no positive coverage",
                                  "", "", "", "no uniquely attributable direct membership call"))
                    continue
            if not relevant:
                mutable_return = any("mut" in item for item in fn.ret) and "borrow" in fn.name
                direct = {entry: value for entry, value in edges.items()
                          if entry[2] not in {"borrow_mut", "borrow_mut_typed"} or mutable_return}
                mirrors = []
                semantic = {(x[1], x[2]) for x in edges}
                for candidate in definitions[stem]:
                    shared = semantic & {(x[1], x[2]) for x in calls(candidate)}
                    if shared:
                        mirrors.append((candidate, shared))
                if len(mirrors) == 1:
                    candidate, shared = mirrors[0]
                    production = candidate.location().removeprefix(str(repo) + "/")
                    detail = ";".join(f"{f}:{op}" for f, op in sorted(shared))
                    facts.append((site, fn.name, production, stem, f"{shape} mirror; shared body operations", "",
                                  detail, ",".join(sorted(producer_roots(candidate))), ""))
                    continue
                relevant = direct if not any(definitions[stem]) or len(direct) == 1 else {}
            if not relevant:
                facts.append((site, fn.name, "", stem, "unbound executable fixture", "", "", "", ""))
            for (call_site, family, operation), (targets, receiver, role) in sorted(relevant.items()):
                if len(targets) != 1:
                    facts.append((site, fn.name, "", operation, "ambiguous receiver candidate", call_site,
                                  family, "", ";".join(sorted(targets))))
                    continue
                target = next(iter(targets))
                definition = from_source.get(target)
                reaches = producer_roots(definition) if definition else set()
                if negative:
                    kind = "negative witness; no positive coverage"
                elif definition and definition.mode == "proof":
                    kind = f"{shape} tracked-call adapter; erased at runtime"
                elif definition and operation in {"borrow_mut", "borrow_mut_typed"}:
                    kind = f"{shape} real-call mutable-return adapter; access only"
                elif definition:
                    kind = f"{shape} real-call adapter"
                else:
                    kind = "target declaration unavailable"
                evidence = family if family != "<KernelK>" else ",".join(sorted(producer_fields[target])) or family
                facts.append((site, fn.name, target, operation, kind, call_site, evidence,
                              ",".join(sorted(reaches)), f"{receiver}; {role}"))
    return facts
