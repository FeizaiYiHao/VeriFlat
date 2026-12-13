//! Round 34 (`kill_container`). A container killer walks the container tree as a process killer walks the process tree:
//! it marks and write-holds the child container it enters on and each child container it descends into (`kc_chain`, the
//! parent chain from its target up to its own container), marks the root process of a target without child containers and
//! walks its processes with the steps of `kill_process` (stage `Process`; `kill_walk_holds`, every ancestor of the process
//! target marked and write-held), retires the root process, then moves the target's cpus and free pages to its own
//! container, retires the target, and walks back up to the parent; it finishes back on its own container. The killer's
//! holds are `kc_holds`, part of `kill_holds`; a marked container lies on its killer's chain (`killed_ctns_held`).
//!
//! The steps of this file: per container step, what the killer owes the kill invariants (`kc_step_implies_own_post`), and
//! that a container killer at a container stage whose wanted objects are free has an enabled step
//! (`kc_container_stage_implies_enabled`). Three clauses U lacks are restrictions of the world (`kc_allowed`, u_gaps.md
//! G36 to G38).
use vstd::prelude::*;
use vstd::set_lib::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::kill_own::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;

verus! {
// ---------------------------------------------------------------------------------------------------------------------
// Restrictions (u_gaps.md).

/// G38: the root process a container killer is about to mark, of a target without child containers, has no parent.
pub open spec fn kc_root_parentless(u: KernelU, c: CpuId) -> bool {
    let t = u.container_map[kc_target(u, c)];
    kc_stage(u, c) is Walk && t.children.len() == 0 && !t.owned_processes.is_empty() ==> u.process_map[t.root_process].parent is None
}

/// G36: at its pages stage, the target owns a page for each size of quota it still has: one for 4K, 512 for 2M, and
/// 512 * 512 for 1G.
pub open spec fn kc_pages_backed(u: KernelU, c: CpuId) -> bool {
    let t = u.container_map[kc_target(u, c)];
    kc_stage(u, c) is Pages ==> {
        &&& t.quota_4k > 0 ==> t.owned_pages.len() >= 1
        &&& t.quota_2m > 0 ==> t.owned_pages.len() >= 512
        &&& t.quota_1g > 0 ==> t.owned_pages.len() >= 512 * 512
    }
}

/// G37: at its retire stage, the killer's container has room for the five 4K and two 2M object pages of the target.
pub open spec fn kc_retire_room(u: KernelU, c: CpuId) -> bool {
    let owner = u.container_map[kill_own_ctn(u, c)];
    kc_stage(u, c) is Retire ==> owner.quota_4k + 5 <= usize::MAX && owner.quota_2m + 2 <= usize::MAX
}

/// The restrictions of the world on container killers.
pub open spec fn kc_allowed(u: KernelU) -> bool {
    forall|c: CpuId| #![trigger u.cpu_array[c as int]] in_kill(u, c) && kill_ctn(u, c) ==> kc_root_parentless(u, c) && kc_pages_backed(u, c) && kc_retire_room(u, c)
}

pub proof fn kc_allowed_at(u: KernelU, c: CpuId)
    requires kc_allowed(u), in_kill(u, c), kill_ctn(u, c),
    ensures kc_root_parentless(u, c), kc_pages_backed(u, c), kc_retire_room(u, c),
{ assert(u.cpu_array[c as int] == u.cpu_array[c as int]); }

// ---------------------------------------------------------------------------------------------------------------------
// Chains.

/// Every container on a chain except the killer's own lies strictly below it in depth, so a container deeper than the
/// chain's start is not on it, and the chain stays when every held container but that one stays.
pub proof fn kc_chain_kept_except(u: KernelU, u2: KernelU, c: CpuId, x: RwLockContainerPtr, n: nat, z: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), kc_chain(u, c, x, n), kill_own_ctn(u2, c) == kill_own_ctn(u, c),
        u.container_map.dom().contains(x), u.container_map.dom().contains(z), u.container_map[x].depth < u.container_map[z].depth,
        forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
            u.container_map.dom().contains(y) && y != z && u.container_map[y].lock_state == (LockStateU::WriteLocked { writer: c }) ==> held_ctn_same(u, u2, y),
    ensures kc_chain(u2, c, x, n),
    decreases n,
{
    if x != kill_own_ctn(u, c) && n > 0 {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf);
        assert(held_ctn_same(u, u2, x));
        let p = u.container_map[x].parent->Some_0;
        assert(u.container_map.dom().contains(p) && u.container_map[x].uppertree_seq.contains(p));
        assert(u.container_map[p].depth < u.container_map[x].depth);
        kc_chain_kept_except(u, u2, c, p, (n - 1) as nat, z);
    }
}

pub proof fn kc_chain_has_kept_except(u: KernelU, u2: KernelU, c: CpuId, x: RwLockContainerPtr, y: RwLockContainerPtr, n: nat, m: nat, z: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), kc_chain(u, c, x, m), kc_chain_has(u, c, x, y, n), kill_own_ctn(u2, c) == kill_own_ctn(u, c),
        u.container_map.dom().contains(x), u.container_map.dom().contains(z), u.container_map[x].depth < u.container_map[z].depth,
        forall|w: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, w)]
            u.container_map.dom().contains(w) && w != z && u.container_map[w].lock_state == (LockStateU::WriteLocked { writer: c }) ==> held_ctn_same(u, u2, w),
    ensures kc_chain_has(u2, c, x, y, n),
    decreases n,
{
    if x != y && x != kill_own_ctn(u, c) && n > 0 {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf);
        assert(held_ctn_same(u, u2, x));
        let p = u.container_map[x].parent->Some_0;
        assert(u.container_map.dom().contains(p) && u.container_map[x].uppertree_seq.contains(p));
        assert(u.container_map[p].depth < u.container_map[x].depth);
        kc_chain_has_kept_except(u, u2, c, p, y, (n - 1) as nat, (m - 1) as nat, z);
    }
}

/// The killer's thread after a container step to `ctn` at `st`, in a state whose thread map records it.
pub proof fn kc_killer_at_implies_record(u: KernelU, u2: KernelU, d: CpuId, ctn: RwLockContainerPtr, st: ContainerKillStage)
    requires
        in_kill(u, d), kill_ctn(u, d), u2.cpu_array[d as int] == u.cpu_array[d as int],
        u2.thread_map[kill_killer(u, d)] == kill_container_killer_at(u, d, ctn, st),
    ensures
        in_kill(u2, d), kill_ctn(u2, d), kc_target(u2, d) == ctn, kc_stage(u2, d) == st, kill_own(u2, d) == kill_own(u, d),
        kill_own_ctn(u2, d) == kill_own_ctn(u, d), cur_thread(u2, d) == (ThreadU { syscall_progress: kill_container_progress(ctn, st), ..cur_thread(u, d) }),
        kill_walking(u2, d) == (st is Process),
{}

// ---------------------------------------------------------------------------------------------------------------------
// One lemma per container step.

/// A container step starts from a container killer that holds what its walk needs, away from its own container.
pub proof fn kc_step_pre_implies_holds(u: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_container_middle_step_pre(u, d),
    ensures
        in_kill(u, d), kill_ctn(u, d), kill_holds(u, d), kc_holds(u, d), kill_walking(u, d) ==> kill_walk_holds(u, d),
        kill_killer(u, d) == u.cpu_array[d as int].current_thread->Some_0, u.thread_map.dom().contains(kill_killer(u, d)),
        kc_target(u, d) != kill_own_ctn(u, d), proc_wf_at(u, kill_own(u, d)),
{
    reveal(kill_container_middle_step_pre);
    assert(in_kill(u, d));
    kill_holds_at(u, d);
    proc_wf_at_of(u, kill_own(u, d));
}

/// The own container of a container killer owns its own process, so it has processes.
proof fn kc_own_ctn_has_process(u: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), in_kill(u, d), kill_holds(u, d),
    ensures !u.container_map[kill_own_ctn(u, d)].owned_processes.is_empty(), u.process_map[kill_own(u, d)].owning_container == kill_own_ctn(u, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let pp = kill_own(u, d);
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    assert(u.process_map.dom().contains(pp));
    assert(u.container_map[kill_own_ctn(u, d)].owned_processes.contains(pp));
}

/// A container step of `d` at a container stage that changes, besides its thread's container stage, only the cpus moving
/// to its container and the pages, quotas, cpu set, and offline requests of containers, keeping every container's shape,
/// processes, and children, keeps the kill invariants of `d`, given the facts of its new stage.
proof fn kc_container_stage_step_implies_post(u: KernelU, u2: KernelU, d: CpuId, st2: ContainerKillStage)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), kill_container_middle_step_pre(u, d), !(kc_stage(u, d) is Process), !(st2 is Process),
        u2 == (KernelU { cpu_array: u2.cpu_array, container_map: u2.container_map, thread_map: u2.thread_map, ..u }),
        u2.cpu_array.len() == u.cpu_array.len(), u2.cpu_array[d as int] == u.cpu_array[d as int],
        forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) && x != d ==> u2.cpu_array[x as int] == u.cpu_array[x as int]
            || cpu_outside(u, x) && u2.cpu_array[x as int] == (CpuU { owning_container: kill_own_ctn(u, d), ..u.cpu_array[x as int] }),
        u2.thread_map == u.thread_map.insert(kill_killer(u, d), kill_container_killer_at(u, d, kc_target(u, d), st2)),
        ctns_shape_same(u, u2),
        forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) ==> {
            &&& u2.container_map[c].owned_processes == u.container_map[c].owned_processes && u2.container_map[c].children == u.container_map[c].children
            &&& u2.container_map[c].root_process == u.container_map[c].root_process && u2.container_map[c].depth == u.container_map[c].depth
            &&& u2.container_map[c].pcid_allocator_lock == u.container_map[c].pcid_allocator_lock && u2.container_map[c].free_pcids == u.container_map[c].free_pcids
            &&& held_by_other(u.container_map[c].cpu_set_lock, d) ==> u2.container_map[c].cpu_set_lock == u.container_map[c].cpu_set_lock
        },
        kc_stage_ok(u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    kc_step_pre_implies_holds(u, d);
    reveal(kernel_u_cpu_ownership_wf);
    let k = kill_killer(u, d);
    kc_killer_at_implies_record(u, u2, d, kc_target(u, d), st2);
    kc_own_ctn_has_process(u, d);
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom());
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert(held_ctn_same(u, u2, kill_own_ctn(u, d)) && held_ctn_same(u, u2, kc_target(u, d)));
    assert(kc_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(kill_on_path(u, d, p));
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_array[x as int] == u.cpu_array[x as int] || cpu_outside(u, x) && cpu_outside(u2, x) && !(u2.cpu_array[x as int].op is InStep) by {
        assert(u.cpu_array[x as int] == u.cpu_array[x as int]);
    };
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(tables_kept(u, u2));
}

proof fn kc_enter_implies_post(u: KernelU, u2: KernelU, d: CpuId, child_index: usize)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerEnter { child_index }, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf);
    let cpu = u.cpu_array[d as int];
    let oc = cpu.owning_container;
    let pp = cpu.current_process->Some_0;
    let k = cpu.current_thread->Some_0;
    let ch = u.container_map[oc].children[child_index as int];
    assert(u.container_map[oc].children.contains(ch));
    assert(u.container_map[ch].parent == Some(oc) && u.container_map[ch].uppertree_seq.contains(oc));
    assert(ch != oc);
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom());
    assert(!in_kill(u, d));
    assert(in_kill(u2, d) && kill_ctn(u2, d) && kc_target(u2, d) == ch && kc_stage(u2, d) == ContainerKillStage::Walk);
    assert(kill_own_ctn(u2, d) == oc && kill_own(u2, d) == pp);
    reveal_with_fuel(kc_chain, 2);
    assert(kc_chain(u2, d, ch, 1));
    assert(kc_chain_ok(u2, d));
    assert(kc_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(u.process_map[p].killed);
    };
    assert forall|x: RwLockContainerPtr| #![trigger u2.container_map[x].killed]
        u2.container_map.dom().contains(x) && u2.container_map[x].killed && u2.container_map[x].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x) by {
        if x != ch { assert(u.container_map[x].killed); }
        assert(kc_chain_has(u2, d, ch, ch, 0));
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(tables_kept(u, u2));
}

proof fn kc_mark_child_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerMarkChild, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_mark_child_step);
    reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    let oc = kill_own_ctn(u, d);
    let k = kill_killer(u, d);
    let ch = u.container_map[tc].children[0];
    assert(u.container_map[tc].children.contains(ch));
    assert(u.container_map[ch].parent == Some(tc) && u.container_map[ch].uppertree_seq.contains(tc));
    assert(u.container_map[ch].uppertree_seq.contains(oc));
    assert(ch != oc);
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom() && u2.container_map.dom() =~= u.container_map.dom());
    kc_killer_at_implies_record(u, u2, d, ch, ContainerKillStage::Walk);
    let m = choose|m: nat| #[trigger] kc_chain(u, d, tc, m);
    assert forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
        u.container_map.dom().contains(y) && u.container_map[y].lock_state == (LockStateU::WriteLocked { writer: d }) implies held_ctn_same(u, u2, y) by {
        assert(y != ch);
    };
    held_ctns_same_implies_kc_chain_kept(u, u2, d, tc, m);
    assert(kc_chain(u2, d, ch, m + 1));
    assert(kc_chain_ok(u2, d));
    assert(kc_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(kill_on_path(u, d, p));
    };
    assert forall|x: RwLockContainerPtr| #![trigger u2.container_map[x].killed]
        u2.container_map.dom().contains(x) && u2.container_map[x].killed && u2.container_map[x].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x) by {
        if x == ch { assert(kc_chain_has(u2, d, ch, ch, 0)); }
        else {
            assert(u.container_map[x].killed);
            let n = choose|n: nat| #[trigger] kc_chain_has(u, d, tc, x, n);
            held_ctns_same_implies_kc_chain_has_kept(u, u2, d, tc, x, n, m);
            assert(kc_chain_has(u2, d, ch, x, n + 1));
        }
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(tables_kept(u, u2));
}

proof fn kc_mark_root_implies_d_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerMarkRoot, u, u2, d),
    ensures kill_d_frame(u, u2, d),
{
    reveal(kill_container_mark_root_step);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Process { process: u.container_map[tc].root_process, stage: KillStage::Walk });
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom());
    assert(containers_kept(u, u2, d));
}

proof fn kc_mark_root_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kc_allowed(u), labeled_step(StepLabel::KillContainerMarkRoot, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    kc_mark_root_implies_d_frame(u, u2, d);
    reveal(kill_container_mark_root_step); reveal(kernel_u_process_ownership_wf);
    kc_step_pre_implies_holds(u, d);
    kc_allowed_at(u, d);
    let tc = kc_target(u, d);
    let root = u.container_map[tc].root_process;
    let pp = kill_own(u, d);
    let k = kill_killer(u, d);
    reveal(kernel_u_container_root_process_wf);
    assert(u.container_map[tc].owned_processes.contains(root));
    assert(u.process_map[root].owning_container == tc);
    kc_own_ctn_has_process(u, d);
    assert(root != pp);
    proc_wf_at_of(u, root);
    assert(u.process_map[root].uppertree_seq.len() == 0);
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom());
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Process { process: root, stage: KillStage::Walk });
    assert(kill_process_target(u2, d) == root && kill_process_stage(u2, d) == KillStage::Walk);
    assert(u2.container_map.dom() =~= u.container_map.dom());
    assert(ctns_shape_same(u, u2));
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert(held_ctn_same(u, u2, kill_own_ctn(u, d)) && held_ctn_same(u, u2, tc));
    assert(kc_holds(u2, d));
    assert(kill_walk_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        if p != root { assert(u.process_map[p].killed && kill_on_path(u, d, p)); }
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(tables_kept(u, u2));
}

proof fn kc_retire_root_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerRetireRoot, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_retire_root_step); reveal(kernel_u_process_ownership_wf);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    let root = kill_process_target(u, d);
    let pp = kill_own(u, d);
    let k = kill_killer(u, d);
    let r = u.process_map[root];
    assert(kill_walking(u, d) && kill_walk_holds(u, d));
    kc_own_ctn_has_process(u, d);
    assert(root != pp);
    proc_wf_at_of(u, root);
    assert(u2.process_map.dom() =~= u.process_map.dom().remove(root) && u2.thread_map.dom() =~= u.thread_map.dom());
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Walk);
    assert(u2.container_map.dom() =~= u.container_map.dom());
    assert(ctns_shape_same(u, u2));
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert(held_ctn_same(u, u2, kill_own_ctn(u, d)) && held_ctn_same(u, u2, tc));
    assert(kc_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(u.process_map[p].killed && kill_on_path(u, d, p));
        assert(p != root);
        assert(r.uppertree_seq.len() == 0);
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.process_map.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let a = u.process_map[p];
        assert(u2.process_map[p] == a);
        assert forall|ch: RwLockProcessPtr| #![trigger a.children.contains(ch)] a.children.contains(ch)
            implies u2.process_map.dom().contains(ch) && u2.process_map[ch].parent == Some(p) && u2.process_map[ch].uppertree_seq == a.uppertree_seq.push(p) by {
            assert(ch != root);
        };
        if a.parent is Some {
            assert(a.parent->Some_0 != root) by { if a.parent->Some_0 == root { assert(r.children.contains(p)); } };
        }
    };
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(!table_killer(u, d) && !table_killer(u2, d));
    assert(kill_target_table_step(u, u2, d, root));
}

proof fn kc_retire_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerRetire, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_retire_step);
    reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    let oc = kill_own_ctn(u, d);
    let k = kill_killer(u, d);
    let par = u.container_map[tc].parent->Some_0;
    assert(u.container_map[tc].uppertree_seq.contains(par));
    assert(u.container_map[par].depth < u.container_map[tc].depth);
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom());
    assert(u2.container_map.dom() =~= u.container_map.dom().remove(tc));
    kc_killer_at_implies_record(u, u2, d, par, ContainerKillStage::Walk);
    let m = choose|m: nat| #[trigger] kc_chain(u, d, tc, m);
    assert(m > 0 && kc_chain(u, d, par, (m - 1) as nat));
    assert forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
        u.container_map.dom().contains(y) && y != tc && u.container_map[y].lock_state == (LockStateU::WriteLocked { writer: d }) implies held_ctn_same(u, u2, y) by {};
    kc_chain_kept_except(u, u2, d, par, (m - 1) as nat, tc);
    assert(kc_chain_ok(u2, d));
    if par != oc { assert(u.container_map[par].killed && u.container_map[par].uppertree_seq.contains(oc)); }
    assert(held_ctn_same(u, u2, oc));
    assert(held_ctn_same(u, u2, par));
    assert(kc_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(kill_on_path(u, d, p));
    };
    assert forall|x: RwLockContainerPtr| #![trigger u2.container_map[x].killed]
        u2.container_map.dom().contains(x) && u2.container_map[x].killed && u2.container_map[x].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x) by {
        assert(x != tc && u.container_map[x].killed);
        let n = choose|n: nat| #[trigger] kc_chain_has(u, d, tc, x, n);
        assert(n > 0 && kc_chain_has(u, d, par, x, (n - 1) as nat));
        kc_chain_has_kept_except(u, u2, d, par, x, (n - 1) as nat, (m - 1) as nat, tc);
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    kc_own_ctn_has_process(u, d);
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(tables_kept(u, u2));
}

proof fn kc_finish_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerFinish, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step);
    reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_array[d as int];
    let oc = cpu.owning_container;
    let pp = cpu.current_process->Some_0;
    let k = cpu.current_thread->Some_0;
    assert(in_kill(u, d) && kill_ctn(u, d));
    kill_holds_at(u, d);
    assert(kc_target(u, d) == oc && kc_stage(u, d) is Walk);
    assert(u2.process_map.dom() =~= u.process_map.dom() && u2.thread_map.dom() =~= u.thread_map.dom() && u2.container_map.dom() =~= u.container_map.dom());
    assert(!in_kill(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p].killed]
        u2.process_map.dom().contains(p) && u2.process_map[p].killed && u2.process_map[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(p != pp);
        assert(kill_on_path(u, d, p));
    };
    assert forall|x: RwLockContainerPtr| #![trigger u2.container_map[x].killed]
        u2.container_map.dom().contains(x) && u2.container_map[x].killed && u2.container_map[x].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x) by {
        assert(x != oc);
        assert(u.container_map[x].killed);
        let n = choose|n: nat| #[trigger] kc_chain_has(u, d, oc, x, n);
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thread_map[t2]] u2.thread_map.dom().contains(t2) implies thread_wf_at(u2.thread_map[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thread_map[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
    assert(tables_kept(u, u2));
}

proof fn kc_cpus_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerCpus, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_mark_cpu_set_step);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Cpus);
    assert(kc_stage_ok(u2, d));
    assert(u2.container_map.dom() =~= u.container_map.dom());
    kc_container_stage_step_implies_post(u, u2, d, ContainerKillStage::Cpus);
}

proof fn kc_move_cpu_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerMoveCpu, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_move_cpu_step); reveal(kernel_u_cpu_ownership_wf);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    let oc = kill_own_ctn(u, d);
    let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| u.cpu_array[i as int] != u2.cpu_array[i as int]);
    assert(!moved.contains(d)) by { if moved.contains(d) { assert(u.cpu_array[d as int].owning_container == tc); } };
    assert(u2.cpu_array[d as int] == u.cpu_array[d as int]) by { assert(Set::range(0usize, NUM_CPUS).contains(d)); };
    assert forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) && x != d implies u2.cpu_array[x as int] == u.cpu_array[x as int]
        || cpu_outside(u, x) && u2.cpu_array[x as int] == (CpuU { owning_container: oc, ..u.cpu_array[x as int] }) by {
        assert(Set::range(0usize, NUM_CPUS).contains(x));
        if moved.contains(x) {}
    };
    assert(u2.thread_map =~= u.thread_map.insert(kill_killer(u, d), kill_container_killer_at(u, d, tc, ContainerKillStage::Cpus)));
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Cpus);
    assert(kc_stage_ok(u2, d));
    assert(u2.container_map.dom() =~= u.container_map.dom());
    kc_container_stage_step_implies_post(u, u2, d, ContainerKillStage::Cpus);
}

proof fn kc_pages_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerPages, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_start_pages_step);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Pages);
    assert(kc_stage_ok(u2, d));
    kc_container_stage_step_implies_post(u, u2, d, ContainerKillStage::Pages);
}

proof fn kc_move_page_implies_post(u: KernelU, u2: KernelU, d: CpuId, size: PageSize)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerMovePage { size }, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_move_page_step);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    assert(u2.thread_map =~= u.thread_map.insert(kill_killer(u, d), kill_container_killer_at(u, d, tc, ContainerKillStage::Pages)));
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Pages);
    assert(kc_stage_ok(u2, d));
    assert(u2.container_map.dom() =~= u.container_map.dom());
    kc_container_stage_step_implies_post(u, u2, d, ContainerKillStage::Pages);
}

proof fn kc_retire_stage_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillContainerRetireStage, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_container_start_retire_step);
    kc_step_pre_implies_holds(u, d);
    let tc = kc_target(u, d);
    kc_killer_at_implies_record(u, u2, d, tc, ContainerKillStage::Retire);
    assert(kc_stage_ok(u2, d));
    kc_container_stage_step_implies_post(u, u2, d, ContainerKillStage::Retire);
}

/// Every container step proves what its killer owes and keeps the tables or changes only the retired root process's.
pub proof fn kc_step_implies_own_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), l is KillContainerMarkRoot ==> kc_allowed(u), kc_label(l), labeled_step(l, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    match l {
        StepLabel::KillContainerEnter { child_index } => kc_enter_implies_post(u, u2, d, child_index),
        StepLabel::KillContainerMarkChild => kc_mark_child_implies_post(u, u2, d),
        StepLabel::KillContainerMarkRoot => kc_mark_root_implies_post(u, u2, d),
        StepLabel::KillContainerRetireRoot => kc_retire_root_implies_post(u, u2, d),
        StepLabel::KillContainerCpus => kc_cpus_implies_post(u, u2, d),
        StepLabel::KillContainerMoveCpu => kc_move_cpu_implies_post(u, u2, d),
        StepLabel::KillContainerPages => kc_pages_implies_post(u, u2, d),
        StepLabel::KillContainerMovePage { size } => kc_move_page_implies_post(u, u2, d, size),
        StepLabel::KillContainerRetireStage => kc_retire_stage_implies_post(u, u2, d),
        StepLabel::KillContainerRetire => kc_retire_implies_post(u, u2, d),
        StepLabel::KillContainerFinish => kc_finish_implies_post(u, u2, d),
        _ => {},
    }
}

/// Every container step has the kill frame of its cpu.
pub proof fn kc_step_implies_d_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kc_label(l), labeled_step(l, u, u2, d),
    ensures kill_d_frame(u, u2, d),
{
    if l is KillContainerMarkRoot { kc_mark_root_implies_d_frame(u, u2, d); } else { kc_step_implies_own_post(u, u2, l, d); }
}

// ---------------------------------------------------------------------------------------------------------------------
// Never blocked at a container stage.

/// The container step precondition holds for a container killer away from its own container.
pub proof fn kc_holds_implies_step_pre(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), in_kill(u, c), kill_ctn(u, c), kill_holds(u, c), kc_target(u, c) != kill_own_ctn(u, c),
    ensures kill_container_middle_step_pre(u, c),
{
    reveal(kill_container_middle_step_pre); reveal(kernel_u_cpu_ownership_wf);
    assert(kc_holds(u, c));
    assert(u.cpu_array[c as int] == u.cpu_array[c as int]);
}

/// A finite set with at least `n` elements has a subset with exactly `n`.
pub proof fn set_len_implies_subset_of_len(s: Set<PagePtr>, n: nat) -> (r: Set<PagePtr>)
    requires s.len() >= n,
    ensures r.subset_of(s), r.len() == n,
    decreases n,
{
    if n == 0 { Set::empty() }
    else {
        let r0 = set_len_implies_subset_of_len(s, (n - 1) as nat);
        let rest = s.difference(r0);
        lemma_set_empty_equivalency_len(rest);
        if rest.len() == 0 {
            assert(s.subset_of(r0)) by { assert forall|y: PagePtr| s.contains(y) implies r0.contains(y) by { if !r0.contains(y) { assert(rest.contains(y)); } }; };
            lemma_len_subset(s, r0);
        }
        let x = choose|x: PagePtr| rest.contains(x);
        r0.insert(x)
    }
}

/// Some cpu below `k` or at it, owned by `tc`, leads to the lowest one.
proof fn owned_cpu_implies_lowest(u: KernelU, tc: RwLockContainerPtr, k: CpuId, i: CpuId) -> (j: CpuId)
    requires k <= i, index_valid(NUM_CPUS, i), u.cpu_array[i as int].owning_container == tc,
        forall|x: int| #![trigger u.cpu_array[x]] 0 <= x < k ==> u.cpu_array[x].owning_container != tc,
    ensures kc_lowest_cpu(u, tc, j),
    decreases i - k,
{
    if u.cpu_array[k as int].owning_container == tc { k }
    else {
        assert forall|x: int| #![trigger u.cpu_array[x]] 0 <= x < k + 1 implies u.cpu_array[x].owning_container != tc by { if x == k {} };
        owned_cpu_implies_lowest(u, tc, (k + 1) as CpuId, i)
    }
}

/// The killer's thread moved to container `ctn` at `st`.
pub open spec fn kc_moved(u: KernelU, c: CpuId, ctn: RwLockContainerPtr, st: ContainerKillStage) -> Map<RwLockThreadPtr, ThreadU> {
    u.thread_map.insert(kill_killer(u, c), kill_container_killer_at(u, c, ctn, st))
}

/// At its walk stage the container killer finishes on its own container, or descends, marks the root process, or moves on
/// to the cpus.
proof fn kc_walk_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), kc_allowed(u), in_kill(u, c), kill_ctn(u, c), kill_holds(u, c), kc_stage(u, c) is Walk,
        kc_wanted_free(u, c),
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf); reveal(kernel_u_container_root_process_wf);
    let cpu = u.cpu_array[c as int];
    let oc = kill_own_ctn(u, c);
    let tc = kc_target(u, c);
    let t = u.container_map[tc];
    assert(kc_holds(u, c));
    assert(u.cpu_array[c as int] == u.cpu_array[c as int]);
    if tc == oc {
        reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step);
        let pp = cpu.current_process->Some_0;
        let k = cpu.current_thread->Some_0;
        let u2 = KernelU {
            cpu_array: u.cpu_array.update(c as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
            container_map: u.container_map.insert(oc, ContainerU { lock_state: LockStateU::Unlocked, lock_process_owner: None, ..u.container_map[oc] }),
            process_map: u.process_map.insert(pp, ProcessU { lock_state: LockStateU::Unlocked, ..u.process_map[pp] }),
            thread_map: u.thread_map.insert(k, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..u.thread_map[k] }),
            ..u
        };
        assert(cur_thread(u, c).syscall_progress == kill_container_progress(oc, ContainerKillStage::Walk));
        assert(labeled_step(StepLabel::KillContainerFinish, u, u2, c));
        return;
    }
    kc_holds_implies_step_pre(u, c);
    if t.children.len() > 0 {
        reveal(kill_container_mark_child_step);
        let ch = t.children[0];
        assert(t.children.contains(ch));
        assert(!u.container_map[ch].killed);
        let u2 = KernelU {
            container_map: u.container_map.insert(ch, ContainerU { lock_state: LockStateU::WriteLocked { writer: c }, killed: true, ..u.container_map[ch] }),
            thread_map: kc_moved(u, c, ch, ContainerKillStage::Walk),
            ..u
        };
        assert(labeled_step(StepLabel::KillContainerMarkChild, u, u2, c));
    } else if !t.owned_processes.is_empty() {
        reveal(kill_container_mark_root_step);
        let root = t.root_process;
        assert(t.owned_processes.contains(root));
        assert(u.process_map.dom().contains(root));
        assert(!u.process_map[root].killed);
        let u2 = KernelU {
            process_map: u.process_map.insert(root, ProcessU { lock_state: LockStateU::WriteLocked { writer: c }, killed: true, ..u.process_map[root] }),
            thread_map: kc_moved(u, c, tc, ContainerKillStage::Process { process: root, stage: KillStage::Walk }),
            ..u
        };
        assert(labeled_step(StepLabel::KillContainerMarkRoot, u, u2, c));
    } else {
        reveal(kill_container_mark_cpu_set_step);
        let u2 = KernelU {
            container_map: u.container_map.insert(tc, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: c }, cpu_set_killed: true, ..t }),
            thread_map: kc_moved(u, c, tc, ContainerKillStage::Cpus),
            ..u
        };
        assert(labeled_step(StepLabel::KillContainerCpus, u, u2, c));
    }
}

/// At its cpus stage the container killer moves the target's lowest cpu, Idle or Off since the target has no processes, or
/// moves on to the pages.
proof fn kc_cpus_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, c), kill_ctn(u, c), kill_holds(u, c), kc_stage(u, c) is Cpus, kc_wanted_free(u, c),
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let oc = kill_own_ctn(u, c);
    let tc = kc_target(u, c);
    let t = u.container_map[tc];
    assert(kc_holds(u, c));
    kc_holds_implies_step_pre(u, c);
    if exists|i: CpuId| index_valid(NUM_CPUS, i) && #[trigger] u.cpu_array[i as int].owning_container == tc {
        reveal(kill_container_move_cpu_step);
        let i0 = choose|i: CpuId| index_valid(NUM_CPUS, i) && #[trigger] u.cpu_array[i as int].owning_container == tc;
        let i = owned_cpu_implies_lowest(u, tc, 0, i0);
        assert(kc_lowest_cpu(u, tc, i));
        let cpu = u.cpu_array[i as int];
        assert(cpu.lock_state is Unlocked);
        assert(cpu.state is Idle || cpu.state is Off) by {
            if cpu.state is Running {
                let th = cpu.current_thread->Some_0;
                assert(u.thread_map.dom().contains(th) && u.thread_map[th].owning_container == tc);
                assert(u.thread_map[th].state == (ThreadState::RUNNING { cpu_id: i }));
                let p = u.thread_map[th].owning_proc;
                assert(u.process_map.dom().contains(p) && u.process_map[p].owning_container == tc);
                assert(u.container_map[tc].owned_processes.contains(p));
            }
        };
        let ca2 = u.cpu_array.update(i as int, CpuU { owning_container: oc, ..cpu });
        let moved = Set::range(0usize, NUM_CPUS).filter(|x: CpuId| u.cpu_array[x as int] != ca2[x as int]);
        assert(moved =~= set![i]) by {
            assert forall|x: CpuId| moved.contains(x) <==> x == i by {
                if x == i { assert(Set::range(0usize, NUM_CPUS).contains(x)); assert(ca2[x as int].owning_container == oc); }
            };
        };
        let u2 = KernelU {
            cpu_array: ca2,
            container_map: u.container_map.insert(tc, ContainerU {
                cpu_offline_requests: Seq::new(NUM_CPUS as nat, |x: int| t.cpu_offline_requests[x] && !moved.contains(x as CpuId)), ..t
            }),
            ..u
        };
        assert forall|x: CpuId| #![trigger moved.contains(x)] moved.contains(x) implies {
            let cx = u.cpu_array[x as int];
            &&& cx.owning_container == tc
            &&& forall|j: int| #![trigger u.cpu_array[j]] 0 <= j < x ==> u.cpu_array[j].owning_container != tc
            &&& cx.state is Idle || cx.state is Off
            &&& cx.lock_state is Unlocked
            &&& u2.cpu_array[x as int] == (CpuU { owning_container: oc, ..cx })
        } by { assert(x == i); };
        assert(labeled_step(StepLabel::KillContainerMoveCpu, u, u2, c));
    } else {
        reveal(kill_container_start_pages_step);
        assert forall|x: int| #![trigger u.cpu_array[x]] 0 <= x < NUM_CPUS implies u.cpu_array[x].owning_container != tc by {
            let y = x as CpuId;
            assert(index_valid(NUM_CPUS, y) && u.cpu_array[y as int] == u.cpu_array[x]);
        };
        let u2 = KernelU { thread_map: kc_moved(u, c, tc, ContainerKillStage::Pages), ..u };
        assert(labeled_step(StepLabel::KillContainerPages, u, u2, c));
    }
}

/// The page step of `size` moving the pages `moved` of the target.
pub open spec fn kc_move_page_witness(u: KernelU, c: CpuId, size: PageSize, moved: Set<PagePtr>) -> KernelU {
    let tc = kc_target(u, c);
    let t = u.container_map[tc];
    let oc = kill_own_ctn(u, c);
    let owner = u.container_map[oc];
    let kept = t.owned_pages.difference(moved);
    KernelU {
        container_map: u.container_map.insert(tc, match size {
            PageSize::SZ4k => ContainerU { owned_pages: kept, quota_4k: (t.quota_4k - 1) as usize, ..t },
            PageSize::SZ2m => ContainerU { owned_pages: kept, quota_2m: (t.quota_2m - 1) as usize, ..t },
            PageSize::SZ1g => ContainerU { owned_pages: kept, quota_1g: (t.quota_1g - 1) as usize, ..t },
        }).insert(oc, match size {
            PageSize::SZ4k => ContainerU { owned_pages: owner.owned_pages.union(t.owned_pages.difference(kept)), quota_4k: (owner.quota_4k + 1) as usize, ..owner },
            PageSize::SZ2m => ContainerU { owned_pages: owner.owned_pages.union(t.owned_pages.difference(kept)), quota_2m: (owner.quota_2m + 1) as usize, ..owner },
            PageSize::SZ1g => ContainerU { owned_pages: owner.owned_pages.union(t.owned_pages.difference(kept)), quota_1g: (owner.quota_1g + 1) as usize, ..owner },
        }),
        ..u
    }
}

/// At its pages stage the container killer moves a free page of the smallest size it still has quota of, or starts to
/// retire the target.
proof fn kc_pages_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), kc_allowed(u), in_kill(u, c), kill_ctn(u, c), kill_holds(u, c), kc_stage(u, c) is Pages,
    ensures kill_enabled(u, c),
{
    let oc = kill_own_ctn(u, c);
    let tc = kc_target(u, c);
    let t = u.container_map[tc];
    assert(kc_holds(u, c));
    kc_holds_implies_step_pre(u, c);
    kc_allowed_at(u, c);
    if t.quota_4k == 0 && t.quota_2m == 0 && t.quota_1g == 0 {
        reveal(kill_container_start_retire_step);
        let u2 = KernelU { thread_map: kc_moved(u, c, tc, ContainerKillStage::Retire), ..u };
        assert(labeled_step(StepLabel::KillContainerRetireStage, u, u2, c));
        return;
    }
    reveal(kill_container_move_page_step);
    let size = if t.quota_4k > 0 { PageSize::SZ4k } else if t.quota_2m > 0 { PageSize::SZ2m } else { PageSize::SZ1g };
    let n: nat = match size { PageSize::SZ4k => 1nat, PageSize::SZ2m => 512nat, PageSize::SZ1g => 512 * 512nat };
    let moved = set_len_implies_subset_of_len(t.owned_pages, n);
    let u2 = kc_move_page_witness(u, c, size, moved);
    let kept = t.owned_pages.difference(moved);
    assert(t.owned_pages.difference(kept) =~= moved);
    assert(u2.container_map[tc].owned_pages == kept);
    assert(labeled_step(StepLabel::KillContainerMovePage { size }, u, u2, c));
}

/// At its retire stage the container killer retires the target, which has a parent since its own container lies above it.
proof fn kc_retire_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), kc_allowed(u), in_kill(u, c), kill_ctn(u, c), kill_holds(u, c), kc_stage(u, c) is Retire,
        kc_wanted_free(u, c),
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf); reveal(kernel_u_container_root_wf);
    reveal(kill_container_retire_step);
    let oc = kill_own_ctn(u, c);
    let tc = kc_target(u, c);
    let t = u.container_map[tc];
    assert(kc_holds(u, c));
    kc_holds_implies_step_pre(u, c);
    kc_allowed_at(u, c);
    if t.parent is None {
        assert(t.subtree_set.contains(oc));
        assert(u.container_map[oc].uppertree_seq.contains(tc));
        assert(u.container_map[tc].uppertree_seq.contains(tc));
    }
    let par = t.parent->Some_0;
    let owner = u.container_map[oc];
    let q4 = (owner.quota_4k + 5) as usize;
    let q2 = (owner.quota_2m + 2) as usize;
    let u2 = KernelU {
        container_map: Map::new(u.container_map.dom().remove(tc), |x: RwLockContainerPtr| {
            let container = u.container_map[x];
            ContainerU {
                children: if x == par { container.children.remove_value(tc) } else { container.children },
                subtree_set: if t.uppertree_seq.contains(x) { container.subtree_set.remove(tc) } else { container.subtree_set },
                owned_pages: if x == oc { container.owned_pages.union(t.owned_pages) } else { container.owned_pages },
                quota_4k: if x == oc { q4 } else { container.quota_4k },
                quota_2m: if x == oc { q2 } else { container.quota_2m },
                ..container
            }
        }),
        thread_map: kc_moved(u, c, par, ContainerKillStage::Walk),
        ..u
    };
    assert(u2.container_map[oc].quota_4k == q4 && u2.container_map[oc].quota_2m == q2);
    assert(u2.container_map =~= Map::new(u.container_map.dom().remove(tc), |x: RwLockContainerPtr| {
        let container = u.container_map[x];
        ContainerU {
            children: if x == par { container.children.remove_value(tc) } else { container.children },
            subtree_set: if t.uppertree_seq.contains(x) { container.subtree_set.remove(tc) } else { container.subtree_set },
            owned_pages: if x == oc { container.owned_pages.union(t.owned_pages) } else { container.owned_pages },
            quota_4k: if x == oc { u2.container_map[oc].quota_4k } else { container.quota_4k },
            quota_2m: if x == oc { u2.container_map[oc].quota_2m } else { container.quota_2m },
            ..container
        }
    }));
    assert(labeled_step(StepLabel::KillContainerRetire, u, u2, c));
}

/// A container killer at a container stage whose wanted objects are free has an enabled step.
pub proof fn kc_container_stage_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), kc_allowed(u), in_kill(u, c), kill_ctn(u, c), !kill_walking(u, c), kill_wanted_free(u, c),
    ensures kill_enabled(u, c),
{
    kill_holds_at(u, c);
    let st = kc_stage(u, c);
    if st is Walk { kc_walk_implies_enabled(u, c); }
    else if st is Cpus { kc_cpus_implies_enabled(u, c); }
    else if st is Pages { kc_pages_implies_enabled(u, c); }
    else { kc_retire_implies_enabled(u, c); }
}
} // verus!
