#!/usr/bin/env python3
"""Resolve the occurrence audit into section mutation and delegation records."""
import argparse
import bisect
from collections import Counter, defaultdict
import csv
from pathlib import Path
import re
import sys

from inventory import DIRECT_ROLES, Source, field_types, mut_reference

METHOD = {"method-candidate", "ambiguous-method", "unresolved-method"}
HARDWARE = {
    "src/cpu/atomic_pcid_cr3.rs", "src/cpu/cpu_hw_cr3_pcid_cells_t.rs", "src/cpu/cpu_op.rs",
    "src/cpu/cpu_tlb_def.rs", "src/cpu/cpu_tlb_def/cpu_tlb_flush.rs",
    "src/iommu/iotlb.rs", "src/cpu/cpu_trap_frame.rs",
}
LOCK_API = {
    "src/locks/locked_map.rs", "src/locks/lock_array.rs",
    "src/locks/lock_array_2d.rs", "src/locks/unlocked_map.rs",
    "src/locks/token_lock.rs",
}

# Receiver projections in the source. Ghost map updates construct a spec
# value; their enclosing assignment is the state mutation.
PROJECTIONS = {
    "atomic": ("TrustedAtomicUsize", "src/cpu/cpu_hw_cr3_pcid_cells_t.rs"),
    "cr3_pcid": ("CpuCr3Pcid", "src/cpu/cpu_cr3_pcid.rs"),
    "owned_cpus": ("ArraySet", "src/primitive/array_set.rs"),
    "children": ("LinkedList", "src/linkedlist/spec_impl/"),
    "queue": ("LinkedList", "src/linkedlist/spec_impl/"),
    "owned_threads": ("LinkedList", "src/linkedlist/spec_impl/"),
    "owned": ("Array", "src/primitive/array.rs"),
    "ref_counters": ("Array", "src/primitive/array.rs"),
    "endpoint_descriptors": ("Array", "src/primitive/array.rs"),
    "free_list_node_storage": ("ExternalNode", "src/linkedlist/node.rs"),
    "parent_linkedlist_node": ("ExternalNode", "src/linkedlist/node.rs"),
    "proc_linkedlist_node": ("ExternalNode", "src/linkedlist/node.rs"),
    "endpoint_linkedlist_node": ("ExternalNode", "src/linkedlist/node.rs"),
    "scheduler_linkedlist_node": ("ExternalNode", "src/linkedlist/node.rs"),
    "trap_frame": ("TrapFrameSlot", "src/proc/trap_frame_def.rs"),
    "higher": ("PageTableHigher", "src/pagetable_concurrent/"),
    "pci": ("PciFunctionArray", "src/pagetable_concurrent/pci_function_array.rs"),
}
GHOST_MAPS = {"l1_rev_map", "mapping_4k", "mapping_2m", "pagetable_window_locks"}
MAP_KILL = {
    "ctn_mp": "CONTAINER", "prc_mp": "PROCESS", "thrd_mp": "THREAD",
    "cpu_set_mp": "CPU_SET", "pt_mp": "PAGE_TABLE", "it_mp": "PAGE_TABLE",
    "ep_mp": "ENDPOINT", "pcid_allc_mp": "PCID_ALLOCATOR",
}

class Sources:
    def __init__(self):
        self.files = {}
        self.definitions = {}

    def load(self, path):
        if path not in self.files:
            src = self.files[path] = Source(path)
            for fn in src.functions:
                self.definitions[fn.location()] = fn
        return self.files[path]

    def get(self, location):
        self.load(location.rsplit(":", 1)[0])
        return self.definitions[location]

    def caller(self, site, name):
        path, line, _ = site.rsplit(":", 2)
        src = self.load(path)
        return next(fn for fn in src.functions if fn.name == name
                    and int(fn.location().rsplit(":", 1)[1]) <= int(line)
                    <= int(src.location(fn.end).rsplit(":", 1)[1]))


def actor(fn):
    for parameter in fn.params:
        if "LocalContext" in parameter and "Ghost" not in parameter and ":" in parameter:
            prefix = parameter[:parameter.index(":")]
            name = next(word for word in reversed(prefix) if word.isidentifier())
            subject = "old(" + name + ")" if mut_reference(parameter) is not None else name
            return subject + ".thread_id()"
        if ":" in parameter and "LockThreadId" in parameter:
            prefix = parameter[:parameter.index(":")]
            return next(word for word in reversed(prefix) if word.isidentifier())
    return "caller must supply actor"


def scope(fn):
    path = fn.file.path
    if path.startswith(("boot/", "src/kernel/init/", "src/boot/")):
        return "boot-source"
    if fn.name.startswith(("boot_", "retype_boot_", "init_boot_")):
        return "boot-helper"
    return "section"


def site_index(src, site):
    _, line, column = site.rsplit(":", 2)
    offset = src.lines[int(line) - 1] + int(column)
    return bisect.bisect_left(src.offsets, offset)


def receiver_projections(caller, site):
    src = caller.file
    i = site_index(src, site) - 2
    projections = []
    while i > caller.body:
        if src.t[i] in {")", "]"}:
            i = src.pair[i] - 1
        elif src.t[i - 1] == ".":
            projections.append(src.t[i])
            i -= 2
        else:
            break
    return projections


def projection_candidates(sources, owner, path, operation):
    paths = [Path(path)] if path.endswith(".rs") else sorted(Path(path).glob("*.rs"))
    return [
        fn for member_file in paths for fn in sources.load(str(member_file)).functions
        if fn.name == operation and owner in fn.owner and fn.mode != "spec"
    ]


def resolve_method(family, operation, projections, definitions, map_kill, sources):
    if any(word in GHOST_MAPS for word in projections) or (
        family == "pg_arr" and any(word in {"mappings", "iommu_mappings"} for word in projections)
        and operation in {"insert", "remove"}
    ):
        return None, "spec-result", "persistent spec map/set expression, writeback recorded at assignment"
    member = next((word for word in projections if word in PROJECTIONS), None)
    if member:
        owner, path = PROJECTIONS[member]
        matches = projection_candidates(sources, owner, path, operation)
        if len(matches) == 1:
            return matches[0], "resolved", member + " has receiver " + owner
        if not matches:
            return None, "unresolved", member + " has receiver " + owner + " absent from candidates"
    if len(definitions) == 1:
        fn = definitions[0]
        return fn, "single-candidate", "unique mutable receiver candidate in baseline"
    matches = definitions
    reason = "receiver owner or generic specialization ambiguous"
    if family in MAP_KILL:
        specialization = map_kill[family]
        matches = [
            fn for fn in matches
            if fn.file.path == "src/locks/locked_map.rs" and specialization in fn.owner
        ]
        reason = "LockedMap specialization " + specialization
    if family in {"cpu_arr", "pg_arr"}:
        owner = {"cpu_arr": "Cpu", "pg_arr": "Page"}[family]
        matches = [
            fn for fn in matches
            if fn.file.path == "src/locks/lock_array.rs" and owner in fn.owner
        ]
        reason = "LockedArray payload specialization " + owner
    if len(matches) == 1:
        return matches[0], "resolved", reason
    return None, "unresolved", reason


def resolve_delegation(caller, site, family, operation, candidates, sources):
    if len(candidates) == 1:
        return candidates[0], "delegation-edge", "unique mutable argument candidate"
    src = caller.file
    _, opening = src.enclosing_call(site_index(src, site), caller.body)
    if opening < 0:
        return None, "delegation-unresolved", "mutable consumer target is unbound"
    head = src.t[max(caller.body, opening - 14):opening]
    matches = candidates
    if operation == "new" and "Merge2mScanner" in head:
        names = [Path("src/kernel/implementation/merge_2m/merge_2m_scanner.rs")]
        for path in dict.fromkeys(names):
            for fn in sources.load(str(path)).functions:
                if fn.name == operation and "Merge2mScanner" in fn.owner:
                    if all(mut_reference(param) is None for param in fn.params):
                        return fn, "shared-argument", "Merge2mScanner::new takes shared KernelK"
                    return fn, "delegation-edge", "qualified Merge2mScanner constructor"
    if family == "pt_lower":
        matches = [fn for fn in matches if "PageTableHigher" in fn.owner]
    if operation == "write" and family == "cpu_tlb" and "cr3_pcid" in head:
        matches = [fn for fn in matches if "CpuCr3Pcid" in fn.owner]
    if family.startswith("allc_"):
        qualifier = "PageAllocator" in head and "::" in head
        matches = [
            fn for fn in matches
            if ("PageAllocator" in fn.owner and "UnLockedMap" not in fn.owner)
        ] if qualifier else [fn for fn in matches if not fn.owner]
    if (len(matches) > 1 and src.path.endswith(("_map.rs", "_lock_t.rs"))
            and not family.startswith("allc_")):
        matches = [fn for fn in matches if not fn.owner]
    if len(matches) > 1 and src.path == "src/locks/lock_array.rs":
        matches = [fn for fn in matches if not fn.owner]
    local = [fn for fn in matches if fn.file.path == src.path]
    if len(local) == 1:
        matches = local
    if len(matches) == 1:
        return matches[0], "delegation-edge", "call qualifier, caller module, or typed field argument"
    return None, "delegation-unresolved", "need exact mutable argument binding"


# Mutation evidence for implementations below an already tracked field or
# payload receiver. Keep these path/name assertions narrow.
WRITES = {
    "src/linkedlist/node.rs": {"take", "put"},
    "src/pagetable_concurrent/pagetable_concurrent_impl_remove_base.rs": {"hide_l3_entry"},
    "src/linkedlist/spec_impl/mod.rs": {"push_tail", "pop_head"},
    "src/linkedlist/spec_impl/remove_impl.rs": {"remove"},
    "src/primitive/array.rs": {"set"},
    "src/primitive/array_set.rs": {"insert", "insert_closed", "remove", "mark_closed", "mark_open"},
    "src/primitive/bitmap.rs": {"update"},
    "src/proc/trap_frame_def.rs": {"take", "put"},
    "src/cpu/cpu_def.rs": {"take_kernel_call_perm", "put_kernel_call_perm"},
    "src/cpu/cpu_cr3_pcid.rs": {"write"},
    "src/pagetable_concurrent/pci_function_array.rs": {"insert", "remove", "add_mapping", "remove_mapping"},
}
FIELD_BOUNDARIES = {
    "src/allocator/page_allocator_merge_2m.rs": {"merge_2m_sort_source", "merge_2m_remove_source"},
    "src/proc/thread_util_t.rs": {"retype_4k_and_insert", "retype_2m_and_insert", "retype_region_and_insert"},
    "src/proc/scheduler_map.rs": {"wlock_shard", "wunlock_shard"},
    "src/cpu/cpu_offline_flags_map.rs": {"wlock_flag", "wunlock_flag", "set_flag"},
    "src/allocator/page_allocator_map.rs": {
        "wlock_quota", "wunlock_quota", "wlock_cache", "wunlock_cache",
        "wlock_global_pool", "wunlock_global_pool", "push_cache_page_typed",
        "pop_cache_page_typed", "push_global_pool_page_typed", "pop_global_pool_page_typed",
    },
}


def contained_primitive_effect(fn, sources):
    if fn.file.path not in LOCK_API:
        return []
    words = fn.file.t
    pointer_source = sources.load("src/locks/locked_points_to.rs")
    names = {d.name for d in pointer_source.functions if not d.owner and d.mode != "spec"}
    return sorted({
        words[i] for i in range(fn.body + 1, fn.end - 1)
        if words[i] in names and words[i] not in {"borrow", "borrow_mut", "borrow_rodata"}
        and words[i + 1] in {"(", "::"} and words[i - 1] != "."
    })


def emit(args):
    fields, _ = field_types()
    constants = Path("src/define/constants.rs").read_text()
    map_kill = {
        field: re.search(r"\b" + typename + r"_HAS_KILL_STATE:\s*bool\s*=\s*(\w+)", constants)[1]
        for field, typename in MAP_KILL.items()
    }
    sources = Sources()
    occurrence_rows = []
    primitive_rows = []
    for entry in csv.reader(args.inventory, delimiter="\t"):
        if entry[0] == "occurrence":
            occurrence_rows.append(entry[1:])
        elif entry[0] == "operation" and entry[4] in {"permission-primitive", "hardware-primitive"}:
            primitive_rows.append(entry[1:])
    site_rows = []
    leaf_evidence = defaultdict(set)
    primitive_evidence = defaultdict(set)
    primitive_totals = Counter()
    for family, location, name, role, contract in primitive_rows:
        if args.path:
            continue
        if name in {"take", "put", "update_ghost"} and location.startswith("src/locks/locked_points_to.rs:"):
            # Require an actual field-compatible call after resolving the
            # receiver. The old name-only baseline had payload false matches.
            continue
        primitive_evidence[family, location].add("baseline compatible " + role)
    for family, site, caller, mode, role, operation, evidence, locations, expression in occurrence_rows:
        if args.path and site.rsplit(":", 2)[0] != args.path:
            continue
        fn = sources.caller(site, caller)
        where = scope(fn)
        baseline = [sources.get(loc) for loc in locations.split(",") if loc]
        selected = None
        label = role
        reason = ""
        if where != "section":
            label, reason = where, "source is initialization or runtime glue; candidate callees retained for section audit"
        elif role in DIRECT_ROLES:
            selected = fn
            label, reason = "direct-leaf", "assignment or write in producer body"
        elif role in METHOD:
            selected, status, reason = resolve_method(family, operation, receiver_projections(fn, site), baseline, map_kill, sources)
            if not selected:
                label = status
            elif not selected.mutable_self():
                label = "shared-receiver"
                reason += "; receiver is shared, mutation through other arguments"
            elif mut_reference(selected.ret) is not None:
                label = "mutable-origin"
            elif selected.file.path in LOCK_API or selected.name in FIELD_BOUNDARIES.get(selected.file.path, set()):
                label = "field-leaf"
                effects = contained_primitive_effect(selected, sources)
                if effects:
                    reason += "; internal permission calls " + ", ".join(effects)
                    for name in effects:
                        lookup = sources.load("src/locks/locked_points_to.rs")
                        for internal in lookup.functions:
                            if internal.name == name:
                                primitive_evidence[family, internal.location()].add(selected.location())
            elif selected.file.path in HARDWARE:
                label = "hardware-leaf"
            elif selected.name in WRITES.get(selected.file.path, set()):
                label = "payload-leaf"
                reason += "; primitive body changes the projected receiver"
            elif selected.name in {"flush_current", "flush_current_tlb"} and selected.file.path in {
                "src/cpu/cpu_cr3_pcid.rs", "src/cpu/cpu_def.rs",
            }:
                label = "read-only-receiver"
                reason += "; contract preserves receiver, delegates TLB write"
            else:
                label = "mutable-receiver-edge"
        elif role in {"mut-borrow", "alias-reborrow", "K-mutable-return"}:
            label, reason = "mutable-origin", "borrow/reborrow supplies mutable access"
        elif role in {"K-delegation", "field-delegation", "borrow-consumer"}:
            selected, label, reason = resolve_delegation(fn, site, family, operation, baseline, sources)
            if selected and mut_reference(selected.ret) is not None:
                label = "mutable-origin"
        elif role == "lock-id-bookkeeping":
            label, reason = "context-only", "LocalContext mutation; inspect paired lock-state update"
        elif role == "interleaving-boundary":
            label, reason = "trusted-boundary", "other-actor model transition"
        if fn.mode == "proof":
            reason += "; modeled effect in tracked proof code"
        if selected and label in {"direct-leaf", "field-leaf", "hardware-leaf", "payload-leaf"}:
            leaf_evidence[family, selected.location()].add(site)
        excluded = [item.location() for item in baseline if
                    (selected and item != selected) or label == "spec-result"]
        site_rows.append((family, site, fn.location(), label, operation,
                          selected.location() if selected else "", actor(fn), locations,
                          ",".join(excluded), reason, expression))

    # Resolve ordinary mutable methods by concrete body evidence if the
    # lexical audit located a direct write in the same subject.
    body_edges = defaultdict(set)
    for family, site, parent, label, operation, selected, origin, *_ in site_rows:
        if selected and label in {
            "mutable-receiver-edge", "field-leaf", "hardware-leaf", "payload-leaf",
            "read-only-receiver",
        }:
            body_edges[family, parent].add(selected)
    for row in site_rows:
        family, site, parent, label, operation, selected, origin, candidates, excluded, reason, expression = row
        if label == "mutable-receiver-edge":
            if (family, selected) in leaf_evidence:
                label = "direct-leaf-call"
            elif (family, selected) in body_edges:
                label = "delegation-edge"
            else:
                label = "unproven-receiver"
        signature = ""
        if selected:
            fn = sources.get(selected)
            signature = " ".join(fn.owner) + " :: " + fn.name + "("
            signature += ", ".join(" ".join(p) for p in fn.params) + ")"
        yield ("site", family, site, parent, label, operation, selected,
               origin, candidates, excluded, reason, expression, signature)

    totals = Counter()
    for (family, loc), sites in sorted(leaf_evidence.items()):
        fn = sources.get(loc)
        totals[family, fn.kind().split(":")[0]] += 1
        target = "whole KernelK" if "KernelK" in fn.owner or any(
            "KernelK" in param and mut_reference(param) is not None for param in fn.params
        ) else "field/payload"
        yield ("leaf", family, loc, fn.name, fn.kind(), target, actor(fn), ",".join(sorted(sites)))
    for (family, loc), evidence in sorted(primitive_evidence.items()):
        fn = sources.get(loc)
        primitive_totals[family, fn.kind().split(":")[0]] += 1
        yield ("primitive", family, loc, fn.name, fn.kind(), actor(fn), ",".join(sorted(evidence)))
    for (family, contract), count in sorted(primitive_totals.items()):
        yield ("primitive-total", family, contract, count)
    for family in fields.keys() - {family for family, _ in totals}:
        totals[family, "none"] = 0
    for (family, contract), count in sorted(totals.items()):
        yield ("leaf-total", family, contract, count)
    observed = {row[0] for row in site_rows if row[3] not in {"boot-source", "boot-helper"}}
    for family, field_type in sorted(fields.items()):
        yield ("field", family, field_type, "sections observed" if family in observed else "no section rows")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=argparse.FileType("r"), help="inventory.tsv generated from the source checkout being resolved")
    parser.add_argument("--path", help="resolve occurrence rows from a single source")
    args = parser.parse_args()
    print("# site\tfamily\tsite\tproducer\tclassification\toperation\tdefinition\tactor\tnamed candidates\texcluded definitions\treason\texpression\tresolved signature")
    print("# leaf\tfamily\tdefinition\toperation\tcontract\tstate subject\tactor\tsites")
    print("# primitive\tfamily\tdefinition\toperation\tcontract\tactor\tcompatibility")
    print("# primitive-total\tfamily\tcontract\tunique definitions")
    print("# leaf-total\tfamily\tcontract\tunique definitions")
    print("# field\tfamily\ttype\tcoverage")
    csv.writer(sys.stdout, delimiter="\t", lineterminator="\n").writerows(emit(args))


if __name__ == "__main__":
    main()
