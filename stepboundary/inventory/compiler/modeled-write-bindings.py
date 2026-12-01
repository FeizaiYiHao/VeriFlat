#!/usr/bin/env python3
"""Trace source-only modeled writes and private effects without assigning runtime reachability."""
import argparse
import csv
import hashlib
import json
from collections import defaultdict
import subprocess
import sys
from pathlib import Path
from verified_functions import verified_functions

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import Source

ROOT = "stepboundary/src/"
CPU = "src/cpu/cpu_def.rs"
CPU_HW = "src/cpu/cpu_hw_cr3_pcid_cells_t.rs"
WINDOW_API = "src/kernel/implementation/locker_unlocker/locker_unlocker_pagetable_window.rs"
LOWER_API = "src/pagetable_seq/pagetable_util_t.rs"


def source_revision(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("verified_json", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--kernel-profile", nargs=2, metavar=("SOURCE_SHA", "JSON"))
    cli.add_argument("--compiler-evidence", nargs=2, metavar=("AUDIT_DIR", "MONOLITH_THIR"))
    args = cli.parse_args()
    repo = args.checkout.resolve()
    proof = json.loads(args.verified_json.read_text())
    status = proof["verification-results"]
    if status["errors"] or not status["verified"] or status.get("encountered-error") or status.get("success") is False:
        cli.error("proof log does not record successful verification")
    verified = {item["function"].rsplit("::", 1)[-1] for item in verified_functions(proof)}
    revision = source_revision(repo)
    kernel_verified = set()
    kernel_hash = None
    if args.kernel_profile:
        declared, profile_path = args.kernel_profile
        if declared != revision:
            cli.error("kernel profile declared for a different source revision")
        payload = Path(profile_path).read_bytes()
        kernel = json.loads(payload)
        status = kernel["verification-results"]
        if not status.get("success") or not status.get("is-verifying-entire-crate") or status["errors"]:
            cli.error("kernel profile must record full successful verification")
        kernel_verified = {item["function"] for item in verified_functions(kernel)}
        kernel_hash = hashlib.sha256(payload).hexdigest()
    monolith_hash = None
    typed_mutations = defaultdict(list)
    if args.compiler_evidence:
        audit, thir = map(Path, args.compiler_evidence)
        metadata = json.loads((audit / "metadata.json").read_text())
        monolith_hash = hashlib.sha256(thir.read_bytes()).hexdigest()
        if metadata["feature_commit"] != revision or metadata["input_sha256"]["monolith_thir"] != monolith_hash:
            cli.error("compiler evidence must be from the same source revision and audit")
        with thir.open(newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if row["mutable_type"] or row["event"] == "assignment":
                    caller = row["caller_def_path"].split("::", 1)[-1]
                    typed_mutations[caller.rsplit("::", 1)[-1]].append(row)
    sources = {}

    def source(file):
        if file not in sources:
            sources[file] = Source(repo / file)
        return sources[file]

    def declare(file, name, owner=None):
        matches = [f for f in source(file).functions
                   if f.name == name and (owner is None or owner in f.owner)]
        if len(matches) != 1:
            cli.error(f"expected one source declaration for {file} {owner}::{name}, got {len(matches)}")
        return matches[0]

    def subcalls(fn, expr):
        tokens = expr.split()
        words = fn.file.t
        return [fn.file.site(i).removeprefix(str(repo) + "/")
                for i in range(fn.body + 1, fn.end) if words[i:i + len(tokens)] == tokens]

    def calls(file, expr, function=None, required=True):
        found = []
        for term in source(file).functions:
            if function is None or term.name == function:
                found.extend((term.name, site) for site in subcalls(term, expr))
        if required and not found:
            cli.error(f"source call missing: {file} {function}: {expr}")
        return found

    def executable_mutations(file, owner):
        declaration = declare(file, owner)
        start = int(declaration.location().rsplit(":", 1)[-1])
        end = int(declaration.file.location(declaration.end).rsplit(":", 1)[-1])
        events = []
        for row in typed_mutations[owner]:
            path, line, _ = row["call_span"].split(": ", 1)[0].rsplit(":", 2)
            if path == file and start <= int(line) <= end:
                events.append((int(line), row))
        return events

    def sole_executable_mutation(file, owner, member, site, receiver):
        if not monolith_hash:
            return False
        wanted_line = int(site.rsplit(":", 2)[1])
        events = executable_mutations(file, owner)
        if len(events) != 1:
            cli.error(f"expected only one typed mutation in {file} {owner}, got {len(events)}")
        line, row = events[0]
        if (line != wanted_line or row["event"] != "call" or not row["callee_def_id"]
                or row["callee_def_path_or_call_type"].rsplit("::", 1)[-1] != member
                or row["mutable_argument"] != "0" or row["argument_source"] != receiver):
            cli.error(f"typed mutation disagrees with the source call in {file} {owner}")
        return True

    result = []

    def record(family, definition, name, owner, kind, proof_name, scope, producers, mode=None):
        decl = declare(definition, name, owner)
        declaration = decl.location().removeprefix(str(repo) + "/")
        if proof_name == "":
            binding = "no fixture"
        elif proof_name in verified or proof_name in kernel_verified:
            binding = "fixture verified"
        else:
            binding = "no verified fixture in log"
        if not producers:
            cli.error(f"no source call for {family}::{name}")
        for caller, site in sorted(set(producers)):
            result.append((family, name, declaration, mode or decl.mode, kind, caller, site, proof_name, binding, scope))

    ghost_files = {
        "ctn_mp": ("src/kernel/process_management/container_tree.rs",
                   "src/kernel/process_management/process_subsystem_mutation_container.rs"),
        "prc_mp": ("src/kernel/process_management/process_tree.rs",),
        "thrd_mp": ("src/kernel/process_management/thread_dangling_chain_end_spec.rs",),
    }
    for family, files in ghost_files.items():
        sites = [entry for f in files for entry in calls(f, f"{family} . update_ghost (")]
        proof_name = f"{family}_update_ghost_carries_holdings"
        calls(ROOT + "modeled_ghost_writebacks.rs", f"krnl . {family} . update_ghost (", proof_name)
        record(family, "src/locks/locked_map.rs", "update_ghost", "LockedMap", "erased proof call",
               proof_name, "independent raw section carry", sites)

    table_file = "src/kernel/memory_management/subsystem_mutation_iommu_table.rs"
    table_producers = tuple(path.relative_to(repo).as_posix()
                            for path in (repo / "src/kernel/implementation").rglob("*.rs"))
    table_producers += ("src/kernel/iommu_tlb_management/iommu_subsystem_mutation.rs",)
    for operation in ("clear_4k_present", "set_did", "unmap_4k_kernel", "insert_4k", "create_entry_l4",
                      "create_entry_l3", "create_entry_l2", "remove_table_page"):
        name = f"iommu_table_map_{operation}"
        sites = [entry for f in table_producers for entry in calls(f, f"{name} (", required=False)]
        proof_name = f"{name}_carries_holdings"
        calls(ROOT + "modeled_iommu_writebacks.rs", f"{name} ( & mut krnl . it_mp", proof_name)
        record("it_mp", table_file, name, None, "executable modeled writer", proof_name,
               "independent raw section carry", sites)

    # Check the isolated typed writeback separately from its whole map wrapper.
    raw_iommu_fixtures = ROOT + "raw_iommu_payload_writebacks.rs"
    if (repo / raw_iommu_fixtures).exists():
        for operation, outer in (
            ("create_entry_l4", "iommu_table_map_create_entry_l4"),
            ("create_entry_l3", "iommu_table_map_create_entry_l3"),
            ("create_entry_l2", "iommu_table_map_create_entry_l2"),
            ("map_4k_page", "iommu_table_map_insert_4k"),
            ("unmap_4k_page_user_view", "iommu_table_map_clear_4k_present"),
            ("unmap_4k_page_kernel", "iommu_table_map_unmap_4k_kernel"),
            ("remove_l2_entry", "remove_structure_page"),
            ("remove_l3_entry", "remove_structure_page"),
            ("remove_l4_entry", "remove_structure_page"),
        ):
            proof_name = f"iommu_raw_{operation}_carries_holdings"
            if proof_name not in verified:
                continue
            calls(raw_iommu_fixtures, "krnl . it_mp . borrow_mut_typed (", proof_name)
            calls(raw_iommu_fixtures, f"table . {operation} (", proof_name)
            if outer == "remove_structure_page":
                calls(table_file, "iommu_table . remove_structure_page (", "iommu_table_map_remove_table_page")
                producers = calls("src/iommu_table/iommu_structure_scan.rs", f"self . {operation} (", outer)
            else:
                producers = calls(table_file, f"iommu_table . {operation} (", outer)
            file = ("iommu_impl_remove_base.rs" if operation.startswith(("remove_", "unmap_"))
                    else "iommu_impl_base.rs")
            record("it_mp", "src/iommu_table/" + file, operation, "IommuTable", "typed IOMMU payload writeback",
                   proof_name, "independent raw section carry", producers)

    backup_fixture = ROOT + "pagetable_backup_writeback.rs"
    if (repo / backup_fixture).exists():
        assignment = "pagetable . lower_backup = Ghost ( * lower ) ;"
        field = "src/pagetable_concurrent/pagetable_concurrent_spec.rs"
        words = source(field).t
        field_tokens = "pub lower_backup : Ghost < PageTableLower >".split()
        locations = [i for i in range(len(words)) if words[i:i + len(field_tokens)] == field_tokens]
        if len(locations) != 1:
            cli.error("ambiguous PageTableBigLocked.lower_backup declaration")
        declaration = source(field).site(locations[0]).removeprefix(str(repo) + "/")
        producers = []
        for file in ("subsystem_mutation_pagetable_map.rs", "subsystem_mutation_pagetable_map_l3.rs"):
            file = "src/kernel/memory_management/" + file
            for owner, site in calls(file, assignment):
                calls(file, "pagetable_map . borrow_mut_typed (", owner)
                calls(file, "pt_lower . tracked_borrow_mut (", owner)
                producers.append((owner, site))
        for fixture, direction in (
            ("refresh_actor_pagetable_lower_backup", "preserves holdings"),
            ("refresh_actor_pagetable_lower_backup_reflects_holdings", "reflects holdings"),
        ):
            calls(backup_fixture, assignment, fixture)
            calls(backup_fixture, "krnl . pt_mp . borrow_mut_typed (", fixture)
            binding = "fixture verified" if fixture in verified else "no verified fixture in log"
            for owner, site in producers:
                result.append(("pt_mp", "lower_backup", declaration, "proof", "ghost field assignment", owner,
                               site, fixture, binding, f"isolated backup write {direction}; composite production cut unproved"))

    root_table = "src/iommu/root_table.rs"
    for outer, child in (("attach", "publish_context_entry"), ("detach", "clear_context_entry")):
        proof_name = f"root_table_{outer}_carries_holdings"
        calls(ROOT + "modeled_iommu_writebacks.rs", f". {outer} (", proof_name)
        sites = calls(root_table, f"self . {child} (", outer)
        if len(sites) != 1:
            cli.error(f"ambiguous context writer in {outer}")
        same_cut = sole_executable_mutation(root_table, outer, child, sites[0][1], "self")
        record("irt", root_table, child, "IommuRootTable", "private executable context writer", proof_name,
               "single concrete writeback" if same_cut else "verified owner sequence only", sites)

    for size in ("4k", "2m"):
        name = f"take_perm_{size}"
        proof_name = f"pg_arr_{name}_writeback_carries_holdings"
        calls(ROOT + "modeled_page_permission_writebacks.rs", f"{name} ( value", proof_name)
        if size == "4k":
            sites = [entry for f in (
                "src/kernel/implementation/map_4k/map_iommu_4k_directory.rs",
                "src/kernel/implementation/map_4k/mmap_4k_create_entry_install.rs",
            ) for entry in calls(f, f"{name} ( page")]
        else:
            sites = calls("src/kernel/memory_management/subsystem_mutation.rs", f"{name} ( page")
        record("pg_arr", "src/page/page_def.rs", name, None, "executable tracked permission handoff",
               proof_name, "independent typed owner section carry", sites)
        operation = "merge" if size == "4k" else "split"
        directory = f"src/kernel/implementation/{operation}_2m"
        owner_file = f"{directory}/{operation}_2m_metadata.rs"
        commit_file = f"{directory}/{operation}_2m_commit.rs"
        commit_name = f"{operation}_2m_commit"
        commit_module = commit_file.removeprefix("src/").removesuffix(".rs").replace("/", "::")
        available = bool(monolith_hash and f"lib::{commit_module}::{commit_name}" in kernel_verified)
        nested_sites = []
        parts = (("tail", "index", "ret"), ("head", "head", "Tracked ( head_perm )")) if size == "4k" else (("head", "head", "Tracked ( parent )"),)
        for part, index, lhs in parts:
            child = f"{operation}_2m_{part}"
            nested = calls(owner_file, f"{name} ( page", child)
            if len(nested) != 1:
                cli.error(f"expected one raw permission write in {child}")
            nested_sites.extend(nested)
            if not available:
                continue
            loan = (f"let page = krnl . pg_arr . borrow_mut_typed ( {index} , Ghost ( lctx . page_lock_map ( ) ) , "
                    f"Tracked ( lctx ) , Tracked ( page_perms . tracked_borrow ( {index} ) ) )")
            borrow = calls(commit_file, loan, commit_name)
            forward = calls(commit_file, f"{child} ( page ,", commit_name)
            if len(borrow) != 1 or len(forward) != 1:
                cli.error(f"ambiguous merge/split page permission source for {child}")
            declaration = declare(owner_file, child)
            tokens = declaration.file.t[declaration.body + 1:declaration.end]
            expected = f"let {lhs} = {name} ( page ) ;".split()
            if tokens[:len(expected)] != expected:
                cli.error(f"{child} must take the permission before further payload writes")
            first, last = [int(group[0][1].rsplit(":", 2)[1]) for group in (borrow, forward)]
            relevant = [(line, row["argument_source"], row["callee_def_path_or_call_type"].rsplit("::", 1)[-1])
                        for line, row in executable_mutations(commit_file, commit_name) if first <= line <= last]
            if relevant != [(first, "krnl.pg_arr", "borrow_mut_typed"), (last, "page", child)]:
                cli.error(f"unexpected typed page mutation before {child}")
        retype_sites = []
        if size == "4k":
            page_source = "src/page/page_def.rs"
            retype = "retype_owned_4k_to_kernel_object"
            parent_file = "src/kernel/memory_management/subsystem_mutation.rs"
            pure_prefix = "proof { reveal ( Page :: mappings_va_valid ) ; } let Tracked ( ret ) = take_perm_4k ( page ) ;".split()
            parent_declaration = declare(page_source, retype)
            if parent_declaration.file.t[parent_declaration.body + 1:parent_declaration.body + 1 + len(pure_prefix)] != pure_prefix:
                cli.error("4K retype has a mutation before extracting the raw page permission")
            for parent, map_arg in (("page_array_retype_owned_4k", "page_array"), ("page_array_retype_owned_4k_for_container", "pages")):
                symbol = f"lib::kernel::memory_management::subsystem_mutation::{parent}"
                if symbol not in kernel_verified or not monolith_hash:
                    continue
                parent_borrow = calls(parent_file, f"let page = {map_arg} . borrow_mut_typed ( pg_idx , Ghost ( page_locks ) , Tracked ( lctx ) , Tracked ( page_lock_perm ) )", parent)
                parent_take = calls(parent_file, f"{retype} ( page ,", parent)
                if len(parent_borrow) != 1 or len(parent_take) != 1:
                    cli.error(f"ambiguous owned 4K retype permission source in {parent}")
                first, last = [int(group[0][1].rsplit(":", 2)[1]) for group in (parent_borrow, parent_take)]
                relevant = [(line, row["argument_source"], row["callee_def_path_or_call_type"].rsplit("::", 1)[-1])
                            for line, row in executable_mutations(parent_file, parent) if first <= line <= last]
                if relevant != [(first, map_arg, "borrow_mut_typed"), (last, "page", retype)]:
                    cli.error(f"unexpected typed effect before owned 4K retype in {parent}")
                retype_sites.extend(calls(page_source, "take_perm_4k ( page", retype))
            if retype_sites:
                calls(ROOT + "modeled_page_permission_writebacks.rs", "krnl . pg_arr . borrow_mut_typed ( key , Ghost ( held ) , Tracked ( lctx ) , lock_perm )", proof_name)
                record("pg_arr", page_source, name, None, "owned page permission before retype state change",
                       proof_name, "independent raw section carry", retype_sites)
        scope = "independent raw section carry" if available else "payload fixture checked; merge/split owner binding pending"
        record("pg_arr", "src/page/page_def.rs", name, None, "executable tracked permission handoff",
               proof_name, scope, nested_sites)
        fixture = declare(ROOT + "modeled_page_permission_writebacks.rs", proof_name)
        negative = "! final ( krnl ) . pg_arr . spec_index ( key ) . view ( ) . view ( ) . perm_inv ( )".split()
        if negative in fixture.ensures:
            record("pg_arr", "src/page/page_def.rs", name, None, "tracked permission removed before changing page state",
                   proof_name, "page permission invariant false until payload writeback", sites + retype_sites + (nested_sites if available else []))

    for name, outer, proof_name in (
        ("take_kernel_call_perm", "wlock_own_cpu_enter_step", "actor_wlock_own_cpu_enter_step_carries_holdings"),
        ("put_kernel_call_perm", "exit_step_wunlock_own_cpu", "actor_exit_step_wunlock_own_cpu_carries_holdings"),
    ):
        record("cpu_arr", CPU, name, "Cpu", "crate-private erased permission handoff", proof_name,
               "verified owner sequence with CPU phase change and linear LocalContext handoff; no separate K endpoint",
               calls(CPU, f"cpu . {name} (", outer))

    for name, file, outer, proof_name in (
        ("enter_step", CPU, "wlock_own_cpu_enter_step", "actor_wlock_own_cpu_enter_step_carries_holdings"),
        ("exit_step", CPU, "exit_step_wunlock_own_cpu", "actor_exit_step_wunlock_own_cpu_carries_holdings"),
        ("ipi_running_to_idle", "src/cpu/atomic_pcid_cr3.rs", "ipi_remote_running_to_idle_raw", "ipi_remote_running_to_idle_carries_holdings"),
        ("mark_idle_after_wake", "src/cpu/cpu_ipi.rs", "ipi_wake", "wake_remote_carries_holdings"),
    ):
        record("cpu_op", "src/cpu/cpu_op.rs", name, "CpuOpArray", "crate-private erased hardware contract",
               proof_name, "verified owner sequence only", calls(file, f"cpu_op . {name} (", outer))

    for name, module in (("take", "nested_named_locks"), ("put", "unlocked_cpu_carry")):
        proof_name = f"actor_trap_frame_{name}_carries_holdings"
        calls(ROOT + module + ".rs", f"krnl . cpu_trap_frame . borrow_mut ( ) . {name} (", proof_name)
        sites = [entry for f in table_producers
                 for entry in calls(f, f"krnl . cpu_trap_frame . borrow_mut ( ) . {name} (", required=False)]
        record("cpu_trap_frame", "src/cpu/cpu_trap_frame.rs", name, "CpuTrapFrameTable",
               "erased actor-local frame slot", proof_name, "independent raw section carry", sites)

    # vstd tracks these permissions at compile time through axiom declarations.
    map_source = "verus/source/vstd/map.rs"
    legacy_window_removes = {}
    for parent in ("lock_pagetable_window", "unlock_pagetable_window", "replace_window_stale_cpus"):
        file = LOWER_API if parent == "replace_window_stale_cpus" else WINDOW_API
        proof_name = f"{parent}_carries_holdings"
        borrow = calls(file, "self . pt_lower . borrow_mut ( ) . tracked_borrow_mut (", parent, required=False)
        removes = calls(file, "self . pt_lower . borrow_mut ( ) . tracked_remove (", parent, required=False)
        inserts = calls(file, "self . pt_lower . borrow_mut ( ) . tracked_insert (", parent, required=False)
        if len(borrow) == 1 and not removes and not inserts:
            record("pt_lower", map_source, "tracked_borrow_mut", "Map", "erased tracked lower-half writeback",
                   proof_name, "owner sequence; borrowed root stays in the map domain",
                   borrow, mode="axiom")
        elif not borrow and len(removes) == len(inserts) == 1:
            legacy_window_removes[parent] = removes
            for op, sites in (("tracked_remove", removes), ("tracked_insert", inserts)):
                record("pt_lower", map_source, op, "Map", "erased tracked lower-half membership",
                       proof_name, "legacy owner sequence; intermediate map cut unproved",
                       sites, mode="axiom")
        else:
            cli.error(f"expected one lower borrow or one remove/insert pair in {file}::{parent}")

    sites = calls("src/pagetable_concurrent/pagetable_concurrent_util_t.rs",
                  "pt_lower . tracked_insert ( pg_ptr", "retype_page_to_whole_pagetable_and_insert")
    record("pt_lower", map_source, "tracked_insert", "Map", "erased tracked lower-half membership",
           "", "staged fresh whole-root insertion; intermediate map cut unproved", sites, mode="axiom")
    sites = calls(LOWER_API, "self . pt_lower . borrow_mut ( ) . tracked_remove (",
                  "remove_pagetable_and_reclaim_4k_page_perms")
    proof_name = "retired_table_lower_remove_carries_holdings"
    calls(ROOT + "raw_pagetable_retire_cut.rs", "krnl . pt_lower . borrow_mut ( ) . tracked_remove (", proof_name)
    record("pt_lower", map_source, "tracked_remove", "Map", "erased tracked lower-half membership",
           proof_name, "complete carried raw cut with root already unpublished and guarded lower-map domain",
           sites, mode="axiom")

    proof_name = "tracked_window_lower_remove_invalidates_boundary_framing"
    historical = calls(ROOT + "modeled_pt_lower_writebacks.rs", "krnl . pt_lower . borrow_mut ( ) . tracked_remove ( root",
                       proof_name)
    if not legacy_window_removes:
        record("pt_lower", map_source, "tracked_remove", "Map", "historical proof fixture; no live call",
               proof_name, "legacy intermediate boundary F is false; exact restoration after insertion",
               historical, mode="axiom")
    for parent, sites in legacy_window_removes.items():
        record("pt_lower", map_source, "tracked_remove", "Map", "erased tracked lower-half membership",
               proof_name, "legacy intermediate boundary F is false for every observer; holdings R unclassified",
               sites, mode="axiom")

    root_source = "src/iommu/root_table.rs"
    array_source = "src/primitive/array.rs"
    for operation in ("claim", "release"):
        proof_name = f"root_table_{operation}_carries_holdings"
        calls(ROOT + "modeled_iommu_writebacks.rs", f". {operation} ( bus", proof_name)
        scope = f"verified root-table {operation} sequence under the actor write lock"
        sites = calls(root_source, "self . set_owner (", operation)
        if len(sites) != 1:
            cli.error(f"ambiguous ownership writer in {operation}")
        same_cut = sole_executable_mutation(root_source, operation, "set_owner", sites[0][1], "self")
        record("irt", root_source, "set_owner", "IommuRootTable", "private owner mutation",
               proof_name, "single concrete writeback" if same_cut else scope, sites)
        record("irt", array_source, "set", "Array", "private PCI ownership bit",
               proof_name, scope, calls(root_source, "self . owned . set (", "set_owner"))

    owner_flag_fixture = "lib::iommu::root_table::root_table_owned_flag_set_carries_holdings"
    pci_entry_owner = "lib::kernel::kernel_k_define_spec::KernelK::update_pci_entry"
    if {owner_flag_fixture, pci_entry_owner} <= kernel_verified and monolith_hash:
        fixture = "root_table_owned_flag_set_carries_holdings"
        calls(root_source, "let table = krnl . irt . borrow_mut ( Tracked ( lctx ) , lock_perm )", fixture)
        calls(root_source, "table . owned . set ( slot , owned )", fixture)
        pci_owner_source = "src/kernel/iommu_tlb_management/pci_ownership_mutation.rs"
        for operation in ("claim", "release"):
            caller = f"self . irt . borrow_mut ( Tracked ( lctx ) , Tracked ( irt_perm ) ) . {operation} ( bus , device , function"
            if len(calls(pci_owner_source, caller, "update_pci_entry")) != 1:
                cli.error(f"IRT {operation} no longer uses the actor's actual root-table write token")
        sites = calls(root_source, "self . owned . set ( slot , owned )", "set_owner")
        if len(sites) != 1:
            cli.error("ambiguous raw ownership-bit write")
        event = [row for line, row in executable_mutations(root_source, "set_owner")
                 if line == int(sites[0][1].rsplit(":", 2)[1]) and row["event"] == "call" and row["callee_def_id"]
                 and row["callee_def_path_or_call_type"].endswith("::set") and row["argument_source"] == "self.owned"
                 and "Array<bool," in row["mutable_type"]]
        if len(event) != 1:
            cli.error("IRT ownership-bit fixture has no unique actual Array<bool>::set site")
        record("irt", array_source, "set", "Array", "private PCI ownership bit", owner_flag_fixture,
               "independent raw section carry", sites)

    owner_update = "lib::iommu::root_table::IommuRootTable::set_owner"
    if owner_update in kernel_verified:
        raw_set = calls(root_source, "self . owned . set ( slot , owned )", "set_owner")
        negative = calls(root_source, "assert ( self . owned . spec_index ( slot ) == owned", "set_owner", required=False)
        ghost = calls(root_source, "self . owner_procs = Ghost (", "set_owner")
        if negative:
            cuts = [raw_set, negative, ghost]
            if not all(len(sites) == 1 for sites in cuts):
                cli.error("ambiguous IOMMU ownership-bit mutation")
            lines = [int(sites[0][1].rsplit(":", 2)[1]) for sites in cuts]
            if sorted(set(lines)) != lines:
                cli.error("ownership-bit invariant check must precede the erased owner update")
            record("irt", array_source, "set", "Array", "private PCI ownership bit", owner_update,
                   "ownership invariant false at raw cut when the ownership bit changes", raw_set)

    window_source = "src/pagetable_concurrent/pagetable_concurrent_lock.rs"
    for verb in ("lock", "unlock"):
        proof_name = f"raw_{verb}_window_breaks_write_root_backup_wf"
        if proof_name in verified:
            calls(ROOT + "modeled_pt_lower_writebacks.rs", "krnl . pt_lower . borrow_mut ( ) . tracked_borrow_mut (", proof_name)
            calls(ROOT + "modeled_pt_lower_writebacks.rs", f"table . higher . {verb}_window (", proof_name)
            sites = calls(WINDOW_API, f"higher . higher . {verb}_window (", f"{verb}_pagetable_window")
            record("pt_lower", window_source, f"{verb}_window", "PageTableHigher", "in-place lower-half lock mutation",
                   proof_name, "write-root backup invariant fails until refresh", sites)

    allocator_source = "src/proc/pcid_allocator.rs"
    allocator_map_source = "src/kernel/process_management/process_subsystem_mutation.rs"
    for operation in ("alloc", "release"):
        producer = f"pcid_allocator_map_{operation}"
        proof_name = f"{producer}_carries_holdings"
        calls(ROOT + "pcid_allocator_writebacks.rs", f"{producer} ( & mut krnl . pcid_allc_mp", proof_name)
        owner_borrow = calls(allocator_map_source, "let allocator = pcid_allc_mp . borrow_mut_typed (", producer)
        payload = calls(allocator_map_source, f"allocator . {operation} (", producer)
        counter = calls(allocator_source, "self . ref_counters . set (", operation)
        ghost = calls(allocator_source, "self . id_to_proc = Ghost (", operation)
        if not all(len(sites) == 1 for sites in (owner_borrow, payload, counter, ghost)):
            cli.error(f"ambiguous PCID allocator borrow or mutation in {producer}")
        raw_proof = f"pcid_allocator_{operation}_writeback_carries_holdings"
        raw_fixture_file = ROOT + "pcid_allocator_writebacks.rs"
        if raw_proof in verified:
            calls(raw_fixture_file, "let allocator = krnl . pcid_allc_mp . borrow_mut_typed (", raw_proof)
            calls(raw_fixture_file, f"allocator . {operation} (", raw_proof)
            record("pcid_allc_mp", allocator_source, operation, "PcidAllocator", "allocator payload mutation",
                   raw_proof, "independent raw section carry", payload)
        else:
            record("pcid_allc_mp", allocator_source, operation, "PcidAllocator", "allocator payload mutation",
                   proof_name, "verified typed owner sequence; raw writeback unclassified", payload)
        counter_proof = "pcid_allocator_counter_set_carries_holdings"
        if counter_proof in verified:
            value = "old_counter + 1" if operation == "alloc" else "0"
            calls(raw_fixture_file, f"allocator . ref_counters . set ( pcid , {value} )", counter_proof)
            record("pcid_allc_mp", array_source, "set", "Array", "private PCID reference-count update",
                   counter_proof, "raw section carry; allocator invariant false until ghost writeback", counter)
        else:
            record("pcid_allc_mp", array_source, "set", "Array", "private PCID reference-count update",
                   proof_name, f"nested in verified {producer}: counter set plus ghost id_to_proc writeback", counter)

    pci_source = "src/pagetable_concurrent/pci_function_array.rs"
    pci_bar_source = "src/kernel/memory_management/subsystem_mutation_pagetable_pci.rs"
    pci_ownership_source = "src/kernel/iommu_tlb_management/pci_ownership_mutation.rs"
    proof_name = "pagetable_map_update_pci_mapping_carries_holdings"
    calls(ROOT + "pci_bar_writeback.rs", "pagetable_map_update_pci_mapping ( & mut krnl . pt_mp", proof_name)
    bar_scope = "verified BAR map writeback under the actor write lock"
    bar_owner = "pagetable_map_update_pci_mapping"
    if monolith_hash:
        bar_mutations = executable_mutations(pci_bar_source, bar_owner)
        resolution = [(row["argument_source"], row["callee_def_path_or_call_type"].rsplit("::", 1)[-1])
                      for _, row in bar_mutations if row["event"] == "call" and row["callee_def_id"]
                      and row["mutable_argument"] == "0"]
        branch = ("if add { pagetable . higher . pci . add_mapping ( index , Ghost ( m ) ) ; } "
                  "else { pagetable . higher . pci . remove_mapping ( index , Ghost ( m ) ) ; }")
        body = declare(pci_bar_source, bar_owner)
        if (len(bar_mutations) != 3 or resolution != [("pagetable_map", "borrow_mut_typed"),
                ("pagetable.higher.pci", "add_mapping"), ("pagetable.higher.pci", "remove_mapping")]
                or len(subcalls(body, branch)) != 1):
            cli.error("PCI BAR additions and removals must be distinct branches of the sole payload writeback")
        bar_scope = "single concrete writeback"
    for operation in ("add_mapping", "remove_mapping"):
        leaf_call = f"pagetable . higher . pci . {operation} ("
        record("pt_mp", pci_source, operation, "PciFunctionArray", "PCI BAR payload mutation",
               proof_name, bar_scope, calls(pci_bar_source, leaf_call, bar_owner))
    mutation_owner = "update_pci_entry"
    mutation_definition = "lib::kernel::kernel_k_define_spec::KernelK::update_pci_entry"
    mutation_sites = {operation: calls(pci_ownership_source, f"pagetable . higher . pci . {operation} (", mutation_owner)
                      for operation in ("insert", "remove")}
    cut_evidence = ""
    if args.kernel_profile:
        assertions = calls(pci_ownership_source,
                           "assert ( other_threads_holdings_kept ( * old ( self ) , * self , lctx . thread_id ( ) ) )",
                           mutation_owner, required=False)
        if assertions:
            def line(site):
                return int(site.rsplit(":", 2)[1])

            root_borrow = calls(pci_ownership_source, "let pagetable = self . pt_mp . borrow_mut_typed (", mutation_owner)
            irt_updates = calls(pci_ownership_source, "self . irt . borrow_mut (", mutation_owner)
            if (len(root_borrow) != 1 or len(irt_updates) != 2
                    or any(len(sites) != 1 for sites in mutation_sites.values())):
                cli.error("ambiguous typed PCI root borrow, membership write, or IRT write")
            writes = [line(sites[0][1]) for sites in mutation_sites.values()]
            cut_start = line(root_borrow[0][1])
            cut_end = min(line(location) for _, location in irt_updates)
            cuts = [location for _, location in assertions if max(writes) < line(location) < cut_end]
            if len(cuts) != 1 or cut_start >= min(writes) or mutation_definition not in kernel_verified:
                cli.error("missing verified PCI membership cut between the root borrow and IRT write")
            cut_evidence = mutation_definition
    for operation, sites in mutation_sites.items():
        scope = ("single concrete writeback" if cut_evidence
                 else "within whole-K production contract update_pci_entry; raw intermediate boundary unclassified")
        record("pt_mp", pci_source, operation, "PciFunctionArray", "private PCI function mutation", cut_evidence, scope, sites)

    cr3_source = "src/cpu/atomic_pcid_cr3.rs"
    proof_name = "actor_cr3_store_carries_holdings"
    calls(ROOT + "unlocked_cpu_carry.rs", ". store ( cpu_id , cr3 , pcid", proof_name)
    cr3_sites = calls(cr3_source, "self . atomic . store ( cpu_id , packed , Tracked ( lctx ) ) ;", "store")
    cr3_scope = "verified AtomicPcidCr3::store owner sequence"
    if monolith_hash and len(cr3_sites) == 1 and sole_executable_mutation(
        cr3_source, "store", "store", cr3_sites[0][1], "self.atomic",
    ):
        cr3_scope = "complete call-bound carry"
    record("cpu_hw_cr3_pcid", CPU_HW, "store", "TrustedAtomicUsize", "atomic context word write",
           proof_name, cr3_scope, cr3_sites)

    proof_name = "ipi_remote_running_to_idle_carries_holdings"
    calls(ROOT + "cpu_transition_writebacks.rs", "krnl . cpu_arr . ipi_remote_running_to_idle (", proof_name)
    record("cpu_hw_cr3_pcid", CPU_HW, "store", "TrustedAtomicUsize", "atomic remote context word write", proof_name,
           "inside existing external IPI model; verified owner sequence and production boundary kill_running_victim_cpu_to_idle",
           calls(cr3_source, "self . atomic . store (", "ipi_remote_running_to_idle_raw"))
    record("cpu_hw_cr3_pcid", cr3_source, "ipi_remote_running_to_idle_raw", "AtomicPcidCr3", "atomic remote park", proof_name,
           "within Cpu::ipi_remote_running_to_idle and whole-K kill_running_victim_cpu_to_idle; raw cut unclassified",
           calls(CPU, ". ipi_remote_running_to_idle_raw (", "ipi_remote_running_to_idle"))

    tlb_source = "src/cpu/cpu_tlb_def.rs"
    cr3_state_source = "src/cpu/cpu_cr3_pcid.rs"
    proof_name = "cpu_array_flush_current_tlb_carries_holdings"
    calls(ROOT + "unlocked_cpu_carry.rs", "cpu_array_flush_current_tlb ( & mut krnl . cpu_arr", proof_name)
    record("cpu_tlb", tlb_source, "write_cr3_pcid", "CpuTLB", "crate-private local CR3 write", proof_name,
           "verified cpu_array_flush_current_tlb owner sequence",
           calls(cr3_state_source, "tlb . write_cr3_pcid (", "flush_current"))
    for owner in ("block_current", "switch_to_thread"):
        proof_name = f"{owner}_carries_holdings"
        calls(ROOT + "cpu_transition_writebacks.rs", f"krnl . cpu_arr . {owner} (", proof_name)
        cpu_cr3_sites = calls(CPU, "cpu . cr3_pcid . write (", owner)
        record("cpu_arr", cr3_state_source, "write", "CpuCr3Pcid", "private CR3 and PCID payload update",
               proof_name, "nested CR3/TLB update within CPU borrow, synchronous CPU and hardware writeback",
               cpu_cr3_sites)
        record("cpu_tlb", tlb_source, "write_cr3_pcid", "CpuTLB", "crate-private local CR3 write", proof_name,
               f"verified CpuArray::{owner} owner sequence through CpuCr3Pcid::write",
               calls(cr3_state_source, "tlb . write_cr3_pcid (", "write"))

    boot_process = "retype_process_region_as_unlocked_singleton"
    proof_name = "boot_process_region_and_insert_carries_holdings"
    if proof_name in verified:
        calls(ROOT + "retype_writebacks.rs", f"{boot_process} ( & mut krnl . prc_mp", proof_name)
        record("prc_mp", "src/proc/thread_util_t.rs", boot_process, None, "boot process singleton publication", proof_name,
               "verified boot composition with empty process map; separate from generic raw retypes",
               calls("src/kernel/init.rs", f"{boot_process} ( & mut prc_mp"))

    generic_region = "retype_region_and_insert"
    region_source = "src/proc/thread_util_t.rs"
    thread_region = "retype_thread_region_and_insert"
    proof_name = "thrd_mp_retype_and_insert_carries_holdings"
    if proof_name in verified:
        calls(ROOT + "retype_writebacks.rs", f"{thread_region} ( & mut krnl . thrd_mp", proof_name)
        wrapper = declare(region_source, thread_region)
        wrapper_sites = subcalls(wrapper, f"thrd_mp . {generic_region} :: < PAGE_SZ_4K_LESS_3_NODE_SLOTS_AND_TRAP_FRAME > (")
        if len(wrapper_sites) != 1:
            cli.error("missing the exact thread instantiation of the private region retype")
        same_cut = sole_executable_mutation(region_source, thread_region, generic_region, wrapper_sites[0], "thrd_mp")
        record("thrd_mp", region_source, generic_region, None, "single private thread retype", proof_name,
               "single concrete writeback" if same_cut else "verified owner sequence only", [(thread_region, wrapper_sites[0])])

    staging_source = "src/kernel/implementation/syscall_new_container/syscall_new_container_staged_4k_page_chain.rs"
    staging_owner = "set_4k_page_staging_next"
    proof_name = "pg_arr_set_4k_staging_next_writeback_carries_holdings"
    if proof_name in verified:
        calls(ROOT + "page_payload_writebacks.rs", "let value = krnl . pg_arr . borrow_mut_typed (", proof_name)
        calls(ROOT + "page_payload_writebacks.rs", "set_4k_staging_next ( value , next )", proof_name)
        record("pg_arr", "src/page/page_def.rs", "set_4k_staging_next", None, "actor-owned staging pointer",
               proof_name, "independent raw section carry", calls(staging_source, "set_4k_staging_next ( page", staging_owner))

    thread_stage = "thread_map_consume_new_container_staging"
    proof_name = f"{thread_stage}_carries_holdings"
    if proof_name in verified:
        calls(ROOT + "remaining_owner_writebacks.rs", f"{thread_stage} ( & mut krnl . thrd_mp", proof_name)
        publication = "src/kernel/implementation/create_container_from_staged_pages/publish.rs"
        sites = calls(publication, f"{thread_stage} ( & mut krnl . thrd_mp")
        record("thrd_mp", allocator_map_source, thread_stage, None, "actor-owned staging publication",
               proof_name, "independent raw section carry", sites)

    def kernel_proof(file, name):
        module = file.removeprefix("src/").removesuffix(".rs").replace("/", "::")
        return f"lib::{module}::{name}"


    def typed_sites(file, member, receiver, producers, argument="0"):
        if not monolith_hash:
            return False
        for owner, site in producers:
            line = int(site.rsplit(":", 2)[1])
            matches = [
                row for at, row in executable_mutations(file, owner)
                if at == line and row["event"] == "call" and row["callee_def_id"]
                and row["callee_def_path_or_call_type"].partition("::")[2] == member
                and row["mutable_argument"] == argument and row["argument_source"] == receiver
            ]
            if len(matches) != 1:
                cli.error(f"expected exact typed {member} receiver at {site}")
        return True

    if args.kernel_profile and monolith_hash:
        needflush_locker = "src/kernel/implementation/locker_unlocker/locker_unlocker_pcid_needflush.rs"
        lock_array = "src/locks/lock_array_2d.rs"
        needflush_def = "src/cpu/pcid_needflush.rs"
        set_path = "cpu::pcid_needflush::{impl#0}::set"
        locker_r = "assert ( other_threads_holdings_kept ( * old ( self ) , * self ,"
        for owner, name, member, expr, def_file, def_owner, receiver in (
            ("wlock_pcid_needflush", "set_ghost", "locks::lock_array_2d::{impl#0}::set_ghost",
             "self . pcid_needflush . set_ghost ( cpu_id , pcid , Ghost ( Some", lock_array, "LockedArray2D", "self.pcid_needflush"),
            ("wunlock_pcid_needflush", "set_ghost", "locks::lock_array_2d::{impl#0}::set_ghost",
             "self . pcid_needflush . set_ghost ( cpu_id , pcid , Ghost ( None", lock_array, "LockedArray2D", "self.pcid_needflush"),
            ("wunlock_pcid_needflush", "wunlock", "locks::lock_array_2d::{impl#1}::wunlock",
             "self . pcid_needflush . wunlock (", lock_array, "LockedArray2D", "self.pcid_needflush"),
            ("mark_pcid_needflush", "set", set_path,
             "entry . set ( true ) ;", needflush_def, "PcidNeedFlush", "entry"),
        ):
            producers = calls(needflush_locker, expr, owner)
            typed_sites(needflush_locker, member, receiver, producers)
            at = int(producers[0][1].rsplit(":", 2)[1])
            cuts = calls(needflush_locker, locker_r, owner)
            next_cut = min(int(site.rsplit(":", 2)[1]) for _, site in cuts if int(site.rsplit(":", 2)[1]) > at)
            if len(producers) != 1 or any(at < line < next_cut for line, _ in executable_mutations(needflush_locker, owner)):
                cli.error(f"expected one raw PCID step followed by checked R in {owner}")
            if name == "set":
                calls(needflush_locker, "let entry = self . pcid_needflush . borrow_mut_typed (", owner)
            proof_name = f"lib::kernel::kernel_k_define_spec::KernelK::{owner}"
            if proof_name not in kernel_verified:
                cli.error(f"missing production verification for {proof_name}")
            record("pcid_needflush", def_file, name, def_owner, "exact typed slot checkpoint", proof_name,
                   "complete call-bound carry", producers)

        clear = "raw_pcid_needflush_clear_carries_holdings"
        if clear in verified:
            fixture_file = ROOT + "cpu_transition_writebacks.rs"
            calls(fixture_file, "let entry = krnl . pcid_needflush . borrow_mut_typed (", clear)
            calls(fixture_file, "entry . set ( false ) ;", clear)
            for file, callers in (
                (CPU, (("block_current", "KERNEL_DEFAULT_PCID"), ("switch_to_thread", "pcid"))),
                ("src/kernel/cpu_tlb_management/cpu_tlb_subsystem_mutation.rs",
                 (("pcid_needflush_array_clear", "pcid"),)),
            ):
                for owner, pcid in callers:
                    guard = ("Tracked ( & * lctx ) , needflush_perm" if file == CPU
                             else "Tracked ( lctx ) , Tracked ( needflush_lock_perm )")
                    borrow = (f"let entry = needflush . borrow_mut_typed ( cpu_id , {pcid} , "
                              f"Ghost ( lctx . pcid_needflush_lock_map ( ) ) , {guard} ) ;")
                    calls(file, borrow, owner)
                    sites = calls(file, "entry . set ( false ) ;", owner)
                    typed_sites(file, set_path, "entry", sites)
                    record("pcid_needflush", needflush_def, "set", "PcidNeedFlush",
                           "identical typed slot loan and false write", clear, "independent raw section carry", sites)

        switch = "switch_to_thread_carries_holdings"
        if switch in verified:
            calls(ROOT + "cpu_transition_writebacks.rs", "krnl . cpu_arr . switch_to_thread (", switch)
            for file, owner in (
                ("src/kernel/implementation/syscall_ipc/syscall_ipc_call_helpers.rs", "ipc_handoff_switch_to_thread"),
                ("src/kernel/implementation/syscall_schedule/syscall_schedule_switch_helpers.rs", "schedule_switch_commit"),
            ):
                sites = calls(file, "krnl . cpu_arr . switch_to_thread (", owner)
                typed_sites(file, "cpu::cpu_def::{impl#1}::switch_to_thread", "&mut krnl.pcid_needflush", sites, "9")
                record("pcid_needflush", CPU, "switch_to_thread", "CpuLockedArray",
                       "exact CPU method with PCID array argument", switch, "complete call-bound carry", sites)

        iotlb_file = "src/kernel/iommu_tlb_management/iommu_subsystem_mutation.rs"
        iotlb_type = "src/iommu/iotlb.rs"
        invalidate = "iommu_tlb . invalidate_domain ("
        for owner, expected_sites, expected_checks, guard in (
            ("iommu_root_table_detach_owned", 1, 2,
             "anchor cleared, or retained anchor with coherent incoming K"),
            ("iommu_root_table_migrate_did", 3, 3,
             "sole caller proves old anchor absent before migration"),
            ("iommu_root_table_detach_array", 1, 1,
             "owned PCI array contains the old anchor"),
            ("iommu_root_table_detach", 1, 1,
             "standalone: coherent incoming K, with anchor absent or old IRT equal to K.irt"),
        ):
            sites = calls(iotlb_file, invalidate, owner)
            cuts = calls(iotlb_file, "table_roots_kept (", owner)
            if len(sites) != expected_sites or len(cuts) != expected_checks:
                cli.error(f"unexpected IOTLB guarded call/check shape in {owner}")
            call_lines = [int(site.rsplit(":", 2)[1]) for _, site in sites]
            cut_lines = [int(site.rsplit(":", 2)[1]) for _, site in cuts]
            for i, line in enumerate(call_lines):
                limit = call_lines[i + 1] if i + 1 < len(call_lines) else float("inf")
                if not any(line < cut < limit for cut in cut_lines):
                    cli.error(f"missing same-branch IOTLB cut following {owner} at {line}")
            typed_sites(iotlb_file, "iommu::iotlb::{impl#0}::invalidate_domain", "iommu_tlb", sites)
            proof_name = kernel_proof(iotlb_file, owner)
            if proof_name not in kernel_verified:
                cli.error(f"missing production verification for {proof_name}")
            full = calls(iotlb_file, "==> other_threads_holdings_kept (", owner, required=False)
            scope = "guarded IOTLB raw projection: " + guard
            if full and owner != "iommu_root_table_detach":
                if len(full) != expected_checks:
                    cli.error(f"unexpected whole-K IOTLB cut shape in {owner}")
                scope = "complete call-bound carry"
                if owner == "iommu_root_table_migrate_did":
                    calls(iotlb_file, "irt . view ( ) . spec_index_iommu_did ( old_anchor . 0 , old_anchor . 1 , old_anchor . 2 ) is None",
                          "iommu_root_table_detach_owned")
                    routes = calls(iotlb_file, f"{owner} ( irt , iommu_tlb", "iommu_root_table_detach_owned")
                    typed_sites(iotlb_file, "kernel::iommu_tlb_management::iommu_subsystem_mutation::" + owner,
                                "iommu_tlb", routes, "1")
                else:
                    callers = (
                        ("syscall_ipc/syscall_ipc_pci_helpers.rs", "ipc_pci_transfer_function", "locked"),
                    ) if owner == "iommu_root_table_detach_owned" else (
                        ("syscall_kill_process/syscall_kill_process_reclaim.rs", "kill_reclaim_unown_functions", "locked"),
                        ("syscall_thread_exit/syscall_thread_exit_reclaim_unown.rs", "thread_exit_reclaim_unown", "locked_k"),
                    )
                    for file, route, state in callers:
                        file = "src/kernel/implementation/" + file
                        route_proof = kernel_proof(file, route)
                        if route_proof not in kernel_verified:
                            cli.error(f"missing verified IOTLB route {route_proof}")
                        routes = calls(file, f"{owner} ( & mut krnl . irt , & mut krnl . iommu_tlb", route)
                        typed_sites(file, "kernel::iommu_tlb_management::iommu_subsystem_mutation::" + owner,
                                    "&mut krnl.iommu_tlb", routes, "1")
                        locks = calls(file, "krnl . wlock_iommu_table (", route)
                        state_defs = calls(file, f"let ghost {state} = * krnl ;", route)
                        call_line = int(routes[0][1].rsplit(":", 2)[1])
                        state_line = int(state_defs[0][1].rsplit(":", 2)[1])
                        if (not any(int(site.rsplit(":", 2)[1]) < state_line for _, site in locks)
                                or state_line >= call_line
                                or any(state_line < line < call_line for line, _ in executable_mutations(file, route))):
                            cli.error(f"expected actual IOMMU writer then coherent K argument in {route}")
                        calls(file, f"Ghost ( {state} ) , Tracked ( & * lctx )", route)
                        if owner == "iommu_root_table_detach_array":
                            calls(file, f"assert ( {state} . it_mp . spec_index ( it ) . view ( ) . did matches Some", route)
                            calls(file, f". contains ( pci_bdf_of_did ( did ) ) ) by", route)
            if owner == "iommu_root_table_detach":
                standalone = "kernel::iommu_tlb_management::iommu_subsystem_mutation::" + owner
                if any(row["callee_def_path_or_call_type"].partition("::")[2] == standalone
                       for rows in typed_mutations.values() for row in rows):
                    cli.error(f"unexpected typed caller for standalone {owner}")
                if len(full) != 1:
                    cli.error(f"expected guarded whole-K IOTLB cut in {owner}")
                scope = "standalone guarded raw carry"
            record("iommu_tlb", iotlb_type, "invalidate_domain", "IommuTLB",
                   "exact typed domain invalidation; " + guard, proof_name, scope, sites)

    if args.kernel_profile:
        park_file = "src/kernel/implementation/syscall_kill_process/syscall_kill_process_victim.rs"
        park_owner = "kill_running_victim_cpu_to_idle"
        park_cut = calls(park_file, "assert ( other_threads_holdings_kept ( pre , * krnl , lctx . thread_id ( ) ) )",
                         park_owner, required=False)
        if park_cut:
            fixture = kernel_proof(park_file, park_owner)
            park = calls(park_file, "krnl . cpu_arr . ipi_remote_running_to_idle (", park_owner)
            victim = calls(park_file, "let victim = krnl . thrd_mp . borrow_mut_typed (", park_owner)
            snapshot = calls(park_file, "let ghost pre = * krnl ;", park_owner)
            readiness = (snapshot, park, park_cut, victim)
            if fixture not in kernel_verified or any(len(sites) != 1 for sites in readiness):
                cli.error("ambiguous or unverified CPU park checkpoint")
            lines = [int(sites[0][1].rsplit(":", 2)[1]) for sites in readiness]
            if sorted(set(lines)) != lines:
                cli.error("CPU park assertion must follow the actual call and precede victim mutation")
            record("cpu_arr", CPU, "ipi_remote_running_to_idle", "CpuLockedArray", "actual remote CPU park return",
                   fixture, "complete call-bound carry", park)

    if args.kernel_profile:
        map_4k = "src/kernel/implementation/map_4k/"
        staging = "src/kernel/implementation/syscall_new_container/syscall_new_container_staged_4k_page_chain.rs"
        payloads = (
            (map_4k + "reclaim_nonempty_1g_page.rs", "remove_nonempty_1g_mapping_without_free",
             map_4k + "reclaim_nonempty_1g_page.rs", "remove_shared_1g_mapping", "pagetable_map_clear_nonempty_1g_leaf ("),
            (map_4k + "remove_last_nonempty_1g_mapping.rs", "remove_last_nonempty_1g_mapping_to_allocator",
             map_4k + "remove_last_nonempty_1g_mapping.rs", "remove_last_1g_mapping_to_global_pool", "krnl . allc_1g_mp . push_global_pool_page_typed ("),
            (staging, "set_4k_page_staging_next", "src/page/page_def.rs", "set_4k_staging_next", ""),
        )
        for file, owner, leaf_file, method, next_write in payloads:
            fixture = kernel_proof(file, owner)
            if fixture not in kernel_verified:
                cli.error(f"missing exact production verification for {fixture}")
            prefix = "crate :: kernel :: " if file == staging else ""
            assertion = "assert ( " + prefix + "other_threads_holdings_kept ( * old ( krnl ) , * krnl ,"
            borrows = calls(file, "let page = krnl . pg_arr . borrow_mut_typed (", owner)
            producer_sites = calls(file, f"{method} ( page", owner)
            if len(borrows) != 1 or len(producer_sites) != 1:
                cli.error(f"ambiguous borrow or writeback location in {fixture}")
            borrow_line, payload_line = [int(sites[0][1].rsplit(":", 2)[1]) for sites in (borrows, producer_sites)]
            cut_end = float("inf")
            if next_write:
                outer_sites = calls(file, next_write, owner)
                if len(outer_sites) != 1:
                    cli.error(f"ambiguous following write location in {fixture}")
                cut_end = int(outer_sites[0][1].rsplit(":", 2)[1])
            cuts = [site for _, site in calls(file, assertion, owner)
                    if payload_line < int(site.rsplit(":", 2)[1]) < cut_end]
            if borrow_line >= payload_line or len(cuts) != 1:
                cli.error(f"expected typed borrow, payload, then framing assertion in {fixture}")
            record("pg_arr", leaf_file, method, None, "actor-owned payload after typed borrow", fixture,
                   "single concrete writeback", producer_sites)

        scoped_file = "src/kernel/implementation/syscall_kill_process/syscall_kill_process_reclaim_scoped_1g.rs"
        scoped_owner = "kill_reclaim_last_nonempty_1g_mapping_scoped_to_pool"
        scoped_fixture = kernel_proof(scoped_file, scoped_owner)
        if scoped_fixture not in kernel_verified:
            cli.error(f"missing exact production verification for {scoped_fixture}")
        scoped_site = calls(scoped_file, "remove_last_1g_mapping_to_global_pool ( page", scoped_owner)
        scoped_borrow = calls(scoped_file, "let page = krnl . pg_arr . borrow_mut_typed (", scoped_owner)
        pool_site = calls(scoped_file, "krnl . allc_1g_mp . push_global_pool_page_typed (", scoped_owner)
        assertion = "assert ( crate :: kernel :: other_threads_holdings_kept ( * old ( krnl ) , * krnl ,"
        if not all(len(sites) == 1 for sites in (scoped_borrow, scoped_site, pool_site)):
            cli.error(f"ambiguous raw scoped 1G page writeback in {scoped_fixture}")
        borrow_line, write_line, pool_line = [int(sites[0][1].rsplit(":", 2)[1]) for sites in (scoped_borrow, scoped_site, pool_site)]
        scoped_cuts = [site for _, site in calls(scoped_file, assertion, scoped_owner)
                       if write_line < int(site.rsplit(":", 2)[1]) < pool_line]
        direct = borrow_line < write_line < pool_line and len(scoped_cuts) == 1
        record("pg_arr", map_4k + "remove_last_nonempty_1g_mapping.rs", "remove_last_1g_mapping_to_global_pool",
               None, "actor-owned payload after typed borrow", scoped_fixture,
               "single concrete writeback" if direct else "nested in verified scoped page, pool, quota and PT transition",
               scoped_site)

        kill = "src/kernel/implementation/syscall_kill_process/syscall_kill_process_reclaim_zombify.rs"
        thread_exit = "src/kernel/implementation/syscall_thread_exit/syscall_thread_exit_reclaim_quota_helpers.rs"
        for file, name, families in (
            (kill, "kill_reclaim_unlock_table", ("prc_mp",)),
            (kill, "kill_reclaim_zombify", ("prc_mp",)),
            (thread_exit, "thread_exit_reclaim_release_tables", ("prc_mp", "thrd_mp")),
        ):
            fixture = kernel_proof(file, name)
            if fixture not in kernel_verified:
                cli.error(f"missing exact production verification for {fixture}")
            cuts = calls(file, "assert ( crate :: kernel :: other_threads_holdings_kept ( * old ( krnl ) , * krnl ,", name)
            boundaries = calls(file, "krnl . kernel_step_boundary_thread_syscall_progress_changed (", name)
            if len(cuts) != 1 or len(boundaries) != 1:
                cli.error(f"ambiguous framing assertion or environment call in {fixture}")
            assertion_line = int(cuts[0][1].rsplit(":", 2)[1])
            boundary_line = int(boundaries[0][1].rsplit(":", 2)[1])
            if assertion_line >= boundary_line:
                cli.error(f"framing assertion does not precede environment call in {fixture}")
            for family in families:
                record(family, file, name, None, "production assertion before environment", fixture,
                       "actual pre-environment section; subsequent code separately", cuts)

    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "modeled-write-bindings.tsv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("family", "method", "definition", "definition_mode", "write_kind", "production_owner",
                         "production_call", "fixture", "fixture_status", "scope"))
        writer.writerows(sorted(result))
    metadata = {
        "source_commit": revision,
        "proof_log_sha256": hashlib.sha256(args.verified_json.read_bytes()).hexdigest(),
        "monolith_thir_sha256": monolith_hash,
        "kernel_log_sha256": kernel_hash,
        "extractor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "modeled_rows": len(result),
        "semantics": "Source token bindings and fixture verification; scope describes each checked cut.",
        "verified_fixtures": sorted({row[7] for row in result if row[8] == "fixture verified"}),
        "source_rows_without_fixtures": sum(row[8] == "no fixture" for row in result),
        "runtime_root_attribution": False,
    }
    (args.out / "modeled-write-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
