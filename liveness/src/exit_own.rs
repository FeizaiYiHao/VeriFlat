//! Round 10: every `thread_exit` step in the world keeps the world invariants. An exit step of `d` touches only objects that
//! are unlocked or that `d` write-holds (`kill_d_frame`), and its own facts are proved per step.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_steps::*;
use crate::kill_own::*;
use crate::kill_frame::*;
use crate::family_exit::*;
use crate::reclaim::*;
use veriflat_noninterference::ni_thread_exit::thread_exit_reclaim_in_container;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_map_4k::current_process_tlb_flush_step;

verus! {
/// The tables after an exit step: kept, or changed only at the exiting cpu's own process.
pub open spec fn exit_table_post(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    ||| tables_kept(u, u2) && table_killer(u2, d) == table_killer(u, d) && (table_killer(u, d) ==> table_killer_proc(u2, d) == table_killer_proc(u, d))
    ||| kill_target_table_step(u, u2, d, u.cpu_arr[d as int].current_prc->Some_0)
}

/// What an exit step of `d` proves of `d` itself: its frame, its holds, that it holds no marked process, the thread and
/// process facts, and its cpu's mode.
pub open spec fn exit_own_post(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& kill_d_frame(u, u2, d)
    &&& in_exit(u2, d) ==> exit_holds(u2, d)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed] u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed
        ==> u2.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d })
    &&& threads_wf(u2)
    &&& processes_wf(u2)
    &&& cpu_outside(u2, d) ==> !(u2.cpu_arr[d as int].op is InStep)
    &&& !cpu_outside(u2, d) ==> in_exit(u2, d) || held_idle(u2, d) && u2.cpu_arr[d as int].current_thrd is None
    &&& op_in_step_kept(u, u2, d)
    &&& cpu_outside(u, d) || in_exit(u, d) || held_idle(u, d)
    &&& exit_table_post(u, u2, d)
}

/// A middle exit step starts from a cpu inside `thread_exit` that holds what its stage needs and holds no marked process.
proof fn exit_middle_pre(u: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), in_exit(u, d),
    ensures
        exit_holds(u, d), !table_op(u, d), !table_sharer(u, d), u.thrd_mp.dom().contains(u.cpu_arr[d as int].current_thrd->Some_0),
        u.ctn_mp.dom().contains(u.cpu_arr[d as int].owning_ctn),
        u.prc_mp[cur_thread(u, d).owning_prc].owned_thrds.contains(u.cpu_arr[d as int].current_thrd->Some_0),
        thread_wf_at(cur_thread(u, d)),
        forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].being_killed] u.prc_mp.dom().contains(p) && u.prc_mp[p].being_killed
            ==> u.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d }),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    exit_holds_at(u, d);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(!in_kill(u, d));
}

/// The killed-process fact of `u` for a cpu outside every kill.
proof fn not_killer_implies_no_killed_held(u: KernelU, d: CpuId)
    requires kill_world_inv(u), !in_kill(u, d),
    ensures
        forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].being_killed] u.prc_mp.dom().contains(p) && u.prc_mp[p].being_killed
            ==> u.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d }),
{
    assert forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].being_killed] u.prc_mp.dom().contains(p) && u.prc_mp[p].being_killed
        implies u.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d }) by {
        if u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) { assert(in_kill(u, d)); }
    };
}

proof fn exit_enter_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::ThreadExitEnter, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[d as int];
    let td = cpu.current_thrd->Some_0;
    let t = u.thrd_mp[td];
    let pd = cpu.current_prc->Some_0;
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(cpu_outside(u, d) || held_idle(u, d));
    assert(!in_kill(u, d));
    not_killer_implies_no_killed_held(u, d);
    if t.caller is Some { assert(t.caller->Some_0 != td); }
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom());
    if t.caller is Some && u.thrd_mp[t.caller->Some_0].state is DANGLING {
        assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(t.caller->Some_0));
    } else { assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom()); }
    assert(in_exit(u2, d) && cur_thread(u2, d).caller is None && cur_thread(u2, d).owning_prc == pd);
    assert(exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    if t.caller is Some {
        let cp = t.caller->Some_0;
        assert(u.thrd_mp.dom().contains(cp) && u.ctn_mp.dom().contains(u.thrd_mp[cp].owning_ctn));
    }
    assert(u.ctn_mp.dom().contains(cpu.owning_ctn));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(containers_kept(u, u2, d));
    assert(kill_d_frame(u, u2, d));
}

/// A refused exit makes the running thread a zombie and idles its cpu, which starts and ends outside.
proof fn exit_zombie_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::ThreadExitZombie, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step); reveal(kernel_u_cpu_ownership_wf);
    proc_shapes_same_implies_processes_wf(u, u2);
}

proof fn exit_drop_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitDrop, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let t = u.thrd_mp[td];
    let next = t.syscall_progress->Some_0->ThreadExit_next;
    let index = (u2.thrd_mp[td].syscall_progress->Some_0->ThreadExit_next - 1) as EndpointIdx;
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_exit(u2, d) && cur_thread(u2, d) == u2.thrd_mp[td]);
    assert(u2.thrd_mp[td].edp_descriptors == t.edp_descriptors.update(index as int, None));
    assert forall|j: int| #![trigger u2.thrd_mp[td].edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS && j < index + 1
        implies u2.thrd_mp[td].edp_descriptors[j] is None by {
        if j < next { assert(t.edp_descriptors[j] is None); } else if j < index { assert(t.edp_descriptors[j] is None); }
    };
    assert(exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_release_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitRelease, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let t = u.thrd_mp[td];
    let next = t.syscall_progress->Some_0->ThreadExit_next;
    let index = (u2.thrd_mp[td].syscall_progress->Some_0->ThreadExit_next - 1) as EndpointIdx;
    let ctn = u.cpu_arr[d as int].owning_ctn;
    assert(u2.prc_mp == u.prc_mp && u2.cpu_arr == u.cpu_arr && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(u2.ctn_mp[ctn].lock_state == u.ctn_mp[ctn].lock_state);
    assert(in_exit(u2, d) && cur_thread(u2, d) == u2.thrd_mp[td]);
    assert(u2.thrd_mp[td].edp_descriptors == t.edp_descriptors.update(index as int, None));
    assert forall|j: int| #![trigger u2.thrd_mp[td].edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS && j < index + 1
        implies u2.thrd_mp[td].edp_descriptors[j] is None by {
        if j < next { assert(t.edp_descriptors[j] is None); } else if j < index { assert(t.edp_descriptors[j] is None); }
    };
    assert(exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_lock_table_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitLockTable, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let pd = u.thrd_mp[td].owning_prc;
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_exit(u2, d) && cur_thread(u2, d) == u2.thrd_mp[td]);
    assert(exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    sole_thread_implies_table_unworked(u, d, pd);
    assert(table_killer(u2, d) && table_killer_proc(u2, d) == pd);
    assert(kill_target_table_step(u, u2, d, pd));
}

proof fn exit_table_hidden_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitTableHidden, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let pd = u.thrd_mp[td].owning_prc;
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp == u.thrd_mp);
    assert(in_exit(u2, d) && exit_holds(u2, d));
    proc_shapes_same_implies_processes_wf(u, u2);
    sole_thread_implies_table_unworked(u, d, pd);
    assert(table_killer(u2, d) && table_killer_proc(u2, d) == pd);
    assert(kill_target_table_step(u, u2, d, pd));
}

proof fn exit_tlb_flush_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitTlbFlush, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    assert(u2.prc_mp == u.prc_mp && u2.thrd_mp == u.thrd_mp && u2.cpu_arr == u.cpu_arr);
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(in_exit(u2, d) && exit_holds(u2, d));
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_flushed_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitFlushed, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_record_flush_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u2.prc_mp == u.prc_mp && u2.cpu_arr == u.cpu_arr && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_exit(u2, d) && cur_thread(u2, d) == u2.thrd_mp[td] && exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_unown_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitUnown, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(kernel_u_process_pci_functions_released);
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_unown_functions_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp == u.thrd_mp);
    assert(in_exit(u2, d) && exit_holds(u2, d));
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_iommu_leaf_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitIommuLeaf, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(kernel_u_process_iommu_leaf_removed);
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let pd = u.thrd_mp[td].owning_prc;
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp == u.thrd_mp);
    assert(in_exit(u2, d) && exit_holds(u2, d));
    proc_shapes_same_implies_processes_wf(u, u2);
    sole_thread_implies_table_unworked(u, d, pd);
    assert(table_killer(u2, d) && table_killer_proc(u2, d) == pd);
    assert(kill_target_table_step(u, u2, d, pd));
}

proof fn exit_refund_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitRefund, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_refund_step);
    reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    assert(u2.prc_mp == u.prc_mp && u2.thrd_mp == u.thrd_mp && u2.cpu_arr == u.cpu_arr);
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
        && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {};
    assert(in_exit(u2, d) && exit_holds(u2, d));
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_quota_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitQuota, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_return_quota_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.cpu_arr == u.cpu_arr && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_exit(u2, d) && cur_thread(u2, d) == u2.thrd_mp[td] && exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn exit_unlock_table_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitUnlockTable, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_unlock_table_step);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let pd = u.thrd_mp[td].owning_prc;
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.cpu_arr == u.cpu_arr && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_exit(u2, d) && cur_thread(u2, d) == u2.thrd_mp[td] && exit_holds(u2, d));
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != td { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    sole_thread_implies_table_unworked(u, d, pd);
    assert(table_killer(u, d) && table_killer_proc(u, d) == pd && !table_killer(u2, d));
    assert(kill_target_table_step(u, u2, d, pd));
}

/// The finish step of a container's root process ends with the cpu, still in its kernel step, and the container write-held
/// by the cpu, and with no running thread: what the two releases leave (`cpu_and_container_unlocked`) is the state the exit
/// reaches, and the step's end state differs from it only in those two lock modes and the container's owner.
pub proof fn exit_finish_root_implies_held(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(StepLabel::ThreadExitFinish, u, u2, d), u.prc_mp[u.cpu_arr[d as int].current_prc->Some_0].depth == 0,
    ensures
        held_idle(u2, d), u2.cpu_arr[d as int].current_thrd is None, u2.cpu_arr[d as int].current_prc is None, u2.cpu_arr[d as int].op is InStep,
        u2.ctn_mp[u2.cpu_arr[d as int].owning_ctn].write_owner is Some,
        ({
            let ex = cpu_and_container_unlocked(u2, d);
            &&& u2 == (KernelU { cpu_arr: u2.cpu_arr, ctn_mp: u2.ctn_mp, ..ex })
            &&& u2.cpu_arr.len() == ex.cpu_arr.len()
            &&& forall|x: int| #![trigger u2.cpu_arr[x]] 0 <= x < u2.cpu_arr.len() && x != d ==> u2.cpu_arr[x] == ex.cpu_arr[x]
            &&& u2.cpu_arr[d as int] == (CpuU { lock_state: u2.cpu_arr[d as int].lock_state, op: u2.cpu_arr[d as int].op, ..ex.cpu_arr[d as int] })
            &&& u2.ctn_mp.dom() == ex.ctn_mp.dom()
            &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) && c != u2.cpu_arr[d as int].owning_ctn ==> u2.ctn_mp[c] == ex.ctn_mp[c]
            &&& u2.ctn_mp[u2.cpu_arr[d as int].owning_ctn] == (ContainerU {
                lock_state: u2.ctn_mp[u2.cpu_arr[d as int].owning_ctn].lock_state, write_owner: u2.ctn_mp[u2.cpu_arr[d as int].owning_ctn].write_owner,
                ..ex.ctn_mp[u2.cpu_arr[d as int].owning_ctn]
            })
        }),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(container_release_step_pre); reveal(kernel_u_thread_exit_changed);
    reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[d as int];
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let container = u.ctn_mp[ctn_ptr];
    let released = ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(d as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..u.prc_mp[prc_ptr] }),
        ..u
    };
    let ex = cpu_and_container_unlocked(u2, d);
    assert(u.cpu_arr.len() == NUM_CPUS && unlocked.cpu_arr.len() == NUM_CPUS);
    assert(kernel_u_thread_exit_changed(unlocked, ex, d, cpu.current_thrd->Some_0, false) || kernel_u_thread_exit_changed(unlocked, ex, d, cpu.current_thrd->Some_0, true));
    assert(ex.cpu_arr[d as int].current_thrd is None && ex.cpu_arr[d as int].current_prc is None);
    assert(u2.cpu_arr.len() == NUM_CPUS);
    assert(ex.cpu_arr[d as int] == CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(u2.cpu_arr[d as int].state), ..u2.cpu_arr[d as int] });
    assert(u2.cpu_arr[d as int].current_thrd is None);
}

proof fn exit_finish_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), labeled_step(StepLabel::ThreadExitFinish, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    let cpu = u.cpu_arr[d as int];
    let td = cpu.current_thrd->Some_0;
    let pd = cpu.current_prc->Some_0;
    let pr = u.prc_mp[pd];
    proc_wf_at_of(u, pd);
    no_dup_remove_value_implies_removed(pr.owned_thrds, td);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(td));
    assert(!pr.being_killed);
    if pr.depth == 0 {
        // a root process keeps its cpu and container for the release step
        exit_finish_root_implies_held(u, u2, d);
        assert(held_idle(u2, d) && u2.cpu_arr[d as int].current_thrd is None && !in_exit(u2, d));
    } else {
        assert(cpu_outside(u2, d) && !(u2.cpu_arr[d as int].op is InStep) && !in_exit(u2, d));
    }
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        assert(thread_wf_at(u.thrd_mp[t2]));
    };
    owned_removed_implies_processes_wf(u, u2, pd, td);
    if pr.owned_thrds.len() == 1 {
        let r = pr.owned_thrds.remove_value(td);
        if r.len() > 0 {
            let x = r[0];
            assert(r.contains(x));
            assert(pr.owned_thrds.contains(x) && pr.owned_thrds.contains(td));
            assert(pr.owned_thrds[0] == x && pr.owned_thrds[0] == td);
        }
        sole_thread_implies_table_unworked(u, d, pd);
        assert(kill_target_table_step(u, u2, d, pd));
    } else {
        let s = pr.owned_thrds;
        let other = if s[0] != td { s[0] } else { s[1] };
        assert(s.contains(other) && other != td);
        assert(s.remove_value(td).contains(other));
        assert(tables_kept(u, u2));
    }
}

/// A reclaim label of the exit runs from the descriptor stage and takes a killed-thread reclaim step.
pub proof fn exit_reclaim_label_implies_reclaim_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures
        thread_exit_drop_step_pre(u, d), thread_exit_reclaim_in_container(u, u2, d), kernel_u_killed_thread_reclaim_step(u, u2, d),
{}

/// A reclaim step of an exiting cpu keeps its holds, the thread facts, and the process tree; it keeps the tables.
proof fn exit_reclaim_implies_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    exit_reclaim_label_implies_reclaim_step(u, u2, l, d);
    reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
    assert(in_exit(u, d));
    exit_middle_pre(u, d);
    reclaim_step_implies_reclaim_frame(u, u2, d);
    reclaim_frame_implies_kill_d_frame(u, u2, d);
    reclaim_frame_implies_threads_wf(u, u2, d);
    reclaim_frame_implies_processes_wf(u, u2, d);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(u.thrd_mp[td].state is RUNNING);
    assert(cur_thread(u2, d) == cur_thread(u, d));
    assert(u2.ctn_mp[u.cpu_arr[d as int].owning_ctn].lock_state == u.ctn_mp[u.cpu_arr[d as int].owning_ctn].lock_state);
    assert(in_exit(u2, d) && exit_holds(u2, d));
    assert(tables_kept(u, u2) && table_killer(u2, d) == table_killer(u, d));
}

/// Every exit step in the world proves what its cpu owes.
pub proof fn exit_step_implies_own_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), exit_label(l), labeled_step(l, u, u2, d),
    ensures exit_own_post(u, u2, d),
{
    if exit_reclaim_label(l) { exit_reclaim_implies_post(u, u2, l, d); return; }
    match l {
        StepLabel::ThreadExitEnter => exit_enter_implies_post(u, u2, d),
        StepLabel::ThreadExitDrop => exit_drop_implies_post(u, u2, d),
        StepLabel::ThreadExitRelease => exit_release_implies_post(u, u2, d),
        StepLabel::ThreadExitLockTable => exit_lock_table_implies_post(u, u2, d),
        StepLabel::ThreadExitTableHidden => exit_table_hidden_implies_post(u, u2, d),
        StepLabel::ThreadExitTlbFlush => exit_tlb_flush_implies_post(u, u2, d),
        StepLabel::ThreadExitFlushed => exit_flushed_implies_post(u, u2, d),
        StepLabel::ThreadExitUnown => exit_unown_implies_post(u, u2, d),
        StepLabel::ThreadExitIommuLeaf => exit_iommu_leaf_implies_post(u, u2, d),
        StepLabel::ThreadExitRefund => exit_refund_implies_post(u, u2, d),
        StepLabel::ThreadExitQuota => exit_quota_implies_post(u, u2, d),
        StepLabel::ThreadExitUnlockTable => exit_unlock_table_implies_post(u, u2, d),
        StepLabel::ThreadExitFinish => exit_finish_implies_post(u, u2, d),
        StepLabel::ThreadExitZombie => exit_zombie_implies_post(u, u2, d),
        _ => {},
    }
}

/// Every exit step in the world has the kill frame of its cpu.
pub proof fn exit_step_implies_d_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), exit_label(l), labeled_step(l, u, u2, d),
    ensures kill_d_frame(u, u2, d),
{
    if exit_reclaim_label(l) {
        exit_reclaim_label_implies_reclaim_step(u, u2, l, d);
        reclaim_step_implies_reclaim_frame(u, u2, d);
        reclaim_frame_implies_kill_d_frame(u, u2, d);
    } else { exit_step_implies_own_post(u, u2, l, d); }
}

/// An exit step keeps every other cpu and every foreign hold.
pub proof fn exit_step_implies_others_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), exit_label(l), labeled_step(l, u, u2, d),
    ensures others_kept(u, u2, d), foreign_holds_kept(u, u2, d),
{
    exit_step_implies_d_frame(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
}

/// An exit step keeps every other cpu, every foreign hold, the kill invariants, and the exit holds.
pub proof fn exit_step_implies_kill_world_inv_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), exit_label(l), labeled_step(l, u, u2, d),
    ensures others_kept(u, u2, d), foreign_holds_kept(u, u2, d), kill_world_inv(u2), exit_own_post(u, u2, d), exit_locks_held(u2),
{
    exit_step_implies_own_post(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
    kill_d_frame_implies_held_procs_kept(u, u2, d);
    kill_d_frame_implies_empty_held_procs_kept(u, u2, d);
    frame_implies_exit_locks_held_kept(u, u2, d);
    assert(!in_kill(u2, d));
    assert(!in_kill(u, d));
    kill_d_frame_outside_kill_implies_killed_ctns_held(u, u2, d);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_kill(u2, c) implies kill_holds(u2, c) by {};
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) implies {
        &&& cpu_outside(u2, x) ==> !(u2.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u2, x) && u2.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u2, x).syscall_progress is None
    } by { if x == d && in_exit(u2, d) { assert(exit_holds(u2, d)); } };
}
} // verus!
