"""Join a producer's top-level postconditions with resolved executable call sites."""
from collections import defaultdict
from hashlib import sha256

from field_contracts import (FIELD_POSTCONDITIONS, FIELD_SCOPES, PEER_ALIGNMENT, PEER_ALIGNMENT_SCOPE,
                             container_peer_cells_contract, named_field_contract, peer_alignment_contract)

FULL = "other_threads_holdings_kept"
IOMMU = "iommu_table_actor_write_frame"
ALLOCATOR_K_FIELDS = {f"allocator_{size}_kept": f"local-Allocator-{size}-KProjection" for size in ("4k", "2m", "1g")}



SNAPSHOT_SCOPE = "full-K-pre-environment-snapshot"


def canonical_full_call(tokens):
    """Accept the relation's actual kernel export and its defining module."""
    for prefix in (["crate", "::", "kernel", "::", "step_boundary_holdings", "::"],
                   ["crate", "::", "kernel", "::"]):
        end = len(prefix)
        if tokens[:end + 2] == prefix + [FULL, "("]:
            return tokens[end:]
    return tokens


def guarded_consequent(tokens):
    """Accept a direct post, or a parenthesized reflexivity/transition pair."""
    direct = canonical_full_call(tokens)
    if direct[:1] == [FULL]:
        return direct
    if tokens[:1] != ["("] or tokens[-1:] != [")"]:
        return []
    depth = 0
    for i, token in enumerate(tokens[1:-1], 1):
        if depth == 0 and tokens[i:i + 2] == ["&", "&"]:
            reflexive = canonical_full_call(tokens[1:i])
            transition = canonical_full_call(tokens[i + 2:-1])
            if transition[:2] == [FULL, "("] and transition[8:10] == ["*", "final"]:
                if reflexive == transition[:9] + ["old"] + transition[10:]:
                    return transition
            return []
        depth += (token in ("(", "[", "{")) - (token in (")", "]", "}"))
    return []


def mutable_kernel(fn, subject):
    return (subject == "self" and "KernelK" in fn.owner and fn.mutable_self()
            or any(subject in param and "&" in param and "mut" in param and "KernelK" in param
                   for param in fn.params))


def actor_matches_tracked_context(fn, expression):
    for param in fn.params:
        if param[:2] != ["Tracked", "("] or len(param) < 3:
            continue
        name = param[2]
        prefix = ["Tracked", "(", name, ")", ":", "Tracked", "<", "&"]
        suffix = [".", "thread_id", "(", ")"]
        if param == prefix + ["LocalContext", ">"] and expression == [name] + suffix:
            return True
        if param == prefix + ["mut", "LocalContext", ">"] and expression == ["old", "(", name, ")"] + suffix:
            return True
    return False


def returned_pre_environment_snapshot(fn, clause):
    if len(clause) < 15 or clause[:5] != [FULL, "(", "*", "old", "("]:
        return ""
    subject = clause[5]
    if clause[6:8] != [")", ","] or not mutable_kernel(fn, subject):
        return ""
    ret = fn.ret
    if ret[:2] != ["->", "("] or ret[3:4] != [":"]:
        return ""
    name = ret[2]
    ghost_kernel = ["Ghost", "<", "KernelK", ">"]
    direct = ret[4:] == ghost_kernel + [")"]
    tuple_head = ret[4:10] == ["("] + ghost_kernel + [","] and ret[-2:] == [")", ")"]
    projection = [name] if direct else [name, ".", "0"]
    endpoint = projection + [".", "view", "(", ")", ","]
    if (not (direct or tuple_head) or clause[8:8 + len(endpoint)] != endpoint
            or not actor_matches_tracked_context(fn, clause[8 + len(endpoint):-1])):
        return ""

    body = fn.file.t[fn.body:fn.end]
    if body[-1:] == ["}"]:
        body = body[:-1]
    tail = body[-4:] if direct else body[-11:]
    if direct and (tail[:2] != ["Ghost", "("] or tail[-1:] != [")"]):
        return ""
    if tuple_head and (tail[:3] != ["(", "Ghost", "("] or tail[4:8] != [")", ",", "Ghost", "("] or tail[9:] != [")", ")"]):
        return ""
    value = tail[2] if direct else tail[3]
    capture = ["let", "ghost", value, "=", "*", subject, ";"]
    captures = [i for i in range(len(body)) if body[i:i + len(capture)] == capture]
    if len(captures) != 1:
        return ""
    for i in range(captures[0] + len(capture), len(body) - len(tail) - 3):
        if body[i:i + 2] == [subject, "."] and body[i + 2].startswith("kernel_step_boundary_") and body[i + 3] == "(":
            return "".join(endpoint[:-1])
    return ""


def section_carry(fn, before, after):
    """Match the same snapshot, mutable K, and actor on both sides of the implication."""
    bound = None
    if before[:2] == ["forall", "|"] and before[3:6] == [":", "KernelK", "|"]:
        bound = before[2]
        before = before[6:]
        if before[:4] == ["#", "!", "[", "trigger"]:
            try:
                end = before.index("]", 4)
            except ValueError:
                return False
            before = before[end + 1:]
    if len(before) < 12 or before[:2] != [FULL, "("] or before[3:7] != [",", "*", "old", "("]:
        return False
    snapshot, subject = before[2], before[7]
    if before[8:10] != [")", ","] or before[-1] != ")":
        return False
    if bound is not None:
        if bound != snapshot:
            return False
    elif ["Ghost", "(", snapshot, ")", ":", "Ghost", "<", "KernelK", ">"] not in fn.params:
        return False
    return (mutable_kernel(fn, subject) and actor_matches_tracked_context(fn, before[10:-1])
            and after == before[:5] + ["final"] + before[6:])


def named_contract(fn):
    if fn.mode != "exec":
        return None
    guarded = snapshot = None
    local = peer_alignment_contract(fn) or container_peer_cells_contract(fn)
    for assertion in fn.ensures:
        clause = canonical_full_call(assertion)
        guard = ""
        if field := named_field_contract(fn, clause):
            local = (*field, "")
            continue
        antecedent = []
        depth = 0
        for index, token in enumerate(assertion):
            if token == "==>" and depth == 0:
                consequent = guarded_consequent(assertion[index + 1:])
                if consequent[:1] == [FULL]:
                    antecedent = assertion[:index]
                    guard = " ".join(antecedent)
                    clause = consequent
                    break
            depth += (token in ("(", "[", "{")) - (token in (")", "]", "}"))
        if section_carry(fn, antecedent, clause):
            guarded = "full-K-carried", FULL, guard, ""
            continue
        if not guard and (endpoint := returned_pre_environment_snapshot(fn, clause)):
            snapshot = SNAPSHOT_SCOPE, FULL, "", endpoint
            continue
        if len(clause) < 14 or clause[1:5] != ["(", "*", "old", "("]:
            continue
        depth = 0
        for index, token in enumerate(clause[1:], 1):
            depth += (token == "(") - (token == ")")
            if depth == 0:
                break
        if index != len(clause) - 1:
            continue
        subject = clause[5]
        if clause[6:13] != [")", ",", "*", "final", "(", subject, ")"]:
            continue
        if clause[0] == FULL and mutable_kernel(fn, subject) and actor_matches_tracked_context(fn, clause[14:-1]):
            if not guard:
                return "full-K", FULL, "", ""
            guarded = "full-K-guarded", FULL, guard, ""
        if (not guard and clause[0] in ALLOCATOR_K_FIELDS and mutable_kernel(fn, subject)
                and actor_matches_tracked_context(fn, clause[14:-1])):
            local = ALLOCATOR_K_FIELDS[clause[0]], clause[0], "", ""
        if clause[0] == IOMMU and any(subject in param and "&" in param and "mut" in param
                                      and "IommuTableLockedMap" in param for param in fn.params):
            local = "local-IOMMU", IOMMU, "", ""
    return guarded or snapshot or local


def declarations(repo, inventory_module):
    inv = inventory_module(repo)
    for source in sorted((repo / "src").rglob("*.rs")):
        text = source.read_text()
        if (source.name != "process_subsystem_mutation_container.rs"
                and not any(name in text for name in (FULL, IOMMU, PEER_ALIGNMENT, *FIELD_POSTCONDITIONS))):
            continue
        for fn in inv.Source(source).functions:
            if contract := named_contract(fn):
                low = int(fn.location().rsplit(":", 1)[-1])
                high = int(fn.file.location(fn.end).rsplit(":", 1)[-1])
                yield (source.relative_to(repo).as_posix(), fn.name, low, high, *contract)


def matching_targets(declared, graph, location):
    candidates = defaultdict(set)
    for caller, events in graph.items():
        simple_name = caller.rsplit("::", 1)[-1]
        if simple_name not in declared:
            continue
        for event in events:
            ref = location(event["call_span"])
            if not ref:
                continue
            file, raw_line = ref.rsplit(":", 1)
            line = int(raw_line)
            for target in declared[simple_name]:
                if target[0] == file and target[2] <= line <= target[3]:
                    candidates[target].add(caller)
    return candidates


def report(repo, inventory_module, boot, mono_graph, roots, boot_roots, key, location, output, write_rows):
    selected = list(declarations(repo, inventory_module))
    declared = defaultdict(list)
    for target in selected:
        declared[target[1]].append(target)
    resolved = matching_targets(declared, mono_graph, location)
    identity = {next(iter(identities)): target for target, identities in resolved.items() if len(identities) == 1}
    sites = {}
    for events, is_boot in [(boot, True), ([r for batch in mono_graph.values() for r in batch], False)]:
        for row in events:
            callee = key(row.get("callee_def_path_or_call_type", ""))
            if row.get("event") != "call" or not row.get("callee_def_id") or callee not in identity:
                continue
            caller = key(row["caller_def_path"])
            if caller.startswith("veriflat_stepboundary::"):
                continue
            path = location(row["call_span"], boot=is_boot)
            identity_key = (caller, row["call_span"], callee)
            _, _, _, _, kind, spec, guard, endpoint = identity[callee]
            origin = boot_roots.get((caller, callee, path), ()) if is_boot else roots.get(caller, ())
            item = sites.setdefault(identity_key, [kind, spec, path, caller, callee, row["call_span"], set(),
                                                    ",".join(sorted(origin)), guard, endpoint])
            if row.get("mutable_argument"):
                item[6].add(f"{row['mutable_argument']}:{row.get('argument_source', '')}")
    target_counts = defaultdict(int)
    reachable_counts = defaultdict(int)
    for _, _, _, _, callee, _, _, origin, _, _ in sites.values():
        target_counts[callee] += 1
        reachable_counts[callee] += bool(origin)
    write_rows(output / "production-contracts.tsv",
               ["contract_scope", "named_postcondition", "producer", "declaration", "compiler_callee",
                "direct_call_sites", "reachable_call_sites", "compiler_resolution", "guard", "snapshot_endpoint"],
               ((target[4], target[5], target[1], f"{target[0]}:{target[2]}",
                 ";".join(sorted(resolved[target])), sum(target_counts[c] for c in resolved[target]),
                 sum(reachable_counts[c] for c in resolved[target]),
                 "unique DefPath" if len(resolved[target]) == 1 else "ambiguous or missing body evidence", target[6], target[7])
                for target in sorted(selected)))
    write_rows(output / "production-contract-calls.tsv",
               ["contract_scope", "named_postcondition", "call_site", "compiler_caller", "compiler_callee",
                "compiler_span", "mutable_arguments", "boot_root_ids", "guard", "snapshot_endpoint"],
               ((*item[:6], ";".join(sorted(item[6])), item[7], item[8], item[9]) for item in sorted(sites.values(), key=lambda item: item[:6])))
    counts = {
        kind: {
            "production_contracts": sum(row[4] == kind for row in selected),
            "compiler_bound_producers": sum(row[4] == kind and len(resolved[row]) == 1 for row in selected),
            "direct_call_sites": sum(item[0] == kind for item in sites.values()),
            "reachable_call_sites": sum(item[0] == kind and bool(item[7]) for item in sites.values()),
        }
        for kind in ("full-K", "full-K-guarded", "full-K-carried", SNAPSHOT_SCOPE, "local-IOMMU", *FIELD_SCOPES, PEER_ALIGNMENT_SCOPE, *ALLOCATOR_K_FIELDS.values())
    }
    counts["producer_source_sha256"] = {path: sha256((repo / path).read_bytes()).hexdigest()
                                        for path in sorted({target[0] for target in selected})}
    return counts
