//! The IOMMU calls `iommu_map_4k` and `iommu_unmap_4k`. Both write-hold the
//! running process and its IOMMU table from the enter step to the exit step, and `iommu_unmap_4k` also its container
//! (`iommu_op_holds`, design item N3). `iommu_map_4k` is a table op: it read-holds the page table and write-holds the
//! existing windows of its VA range there. Its leaf maps the next IOVA in the IOMMU table, which no other cpu reads, since a
//! cpu inside an IOMMU call write-holds its process. `iommu_unmap_4k` holds no page table; its own VA progress, the IOVAs it
//! has still to clear mapped in its IOMMU table, is part of `iommu_op_holds`. Other steps keep `iommu_op_holds` when they
//! keep the IOMMU tables other cpus write-hold (`iommu_tables_kept`), besides every other cpu and every foreign hold.
use vstd::prelude::*;
use crate::*;
use crate::family_new_container::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::fill_quota::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::family_kill::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_map_2m::*;
use crate::run_queue::*;
use veriflat_map_4k::*;
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;

verus! {
pub open spec fn iommu_label(l: StepLabel) -> bool {
    ||| l is IommuMap4kEnter || l is IommuMap4kDirectory || l is IommuMap4kLeaf || l is IommuMap4kExit
    ||| l is IommuUnmap4kEnter || l is IommuUnmap4kLeaf || l is IommuUnmap4kFlush || l is IommuUnmap4kRefund || l is IommuUnmap4kExit
}

/// `c` is inside `iommu_map_4k` or `iommu_unmap_4k`: its cpu is write-locked and its running thread records the call's
/// progress.
pub open spec fn in_iommu(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is IommuMap4k || cur_thread(u, c).syscall_progress->Some_0 is IommuUnmap4k
}

/// What `c` inside an IOMMU call holds: its running process and that process's IOMMU table, write-held by `c`, and, unmapping,
/// its container (in the container map by `kernel_u_thread_ownership_wf`); an unmap's recorded IOVA range is well formed, its progress in range, and the IOVAs it has still to clear
/// mapped in that IOMMU table.
pub open spec fn iommu_op_holds(u: KernelU, c: CpuId) -> bool {
    let t = cur_thread(u, c);
    let p = t.owning_prc;
    let prog = t.syscall_progress->Some_0;
    let r = prog->IommuUnmap4k_iova_range;
    &&& u.prc_mp.dom().contains(p) && u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.prc_mp[p].it is Some && u.prc_mp[p].it->Some_0.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& prog is IommuUnmap4k ==> u.ctn_mp[t.owning_ctn].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& prog is IommuUnmap4k ==> r.wf() && prog->IommuUnmap4k_unmapped <= r.len && (prog->IommuUnmap4k_flushed ==> prog->IommuUnmap4k_unmapped == r.len)
    &&& prog is IommuUnmap4k ==> forall|k: int| #![trigger r.view()[k]] prog->IommuUnmap4k_unmapped <= k < r.len
        ==> u.prc_mp[p].it->Some_0.mapping_4k.dom().contains(r.view()[k])
}

/// Every cpu inside an IOMMU call holds what `iommu_op_holds` says.
pub open spec fn iommu_ops_hold(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_iommu(u, c) ==> iommu_op_holds(u, c) }

/// An IOMMU table that a cpu other than `d` write-holds together with its process keeps its lock and its 4K mapping.
pub open spec fn iommu_tables_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && u.prc_mp[p].it is Some
        && held_by_other(u.prc_mp[p].lock_state, d) && u.prc_mp[p].it->Some_0.lock_state == u.prc_mp[p].lock_state
        ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it is Some
            && u2.prc_mp[p].it->Some_0.lock_state == u.prc_mp[p].it->Some_0.lock_state
            && u2.prc_mp[p].it->Some_0.mapping_4k == u.prc_mp[p].it->Some_0.mapping_4k
}

/// Some step of `c` inside an IOMMU call is enabled.
pub open spec fn iommu_next_pre(u: KernelU, c: CpuId) -> bool {
    ||| iommu_map_4k_leaf_step_pre(u, c) || iommu_map_4k_exit_step_pre(u, c)
    ||| iommu_unmap_4k_leaf_step_pre(u, c) || iommu_unmap_4k_flush_step_pre(u, c) || iommu_unmap_4k_exit_step_pre(u, c)
}

/// One call with its arguments.
pub ghost enum IommuCall { Map { va: VAddr, iova: VAddr, range: usize }, Unmap { iova: VAddr, range: usize } }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: the success trace, nothing on a failure before
/// any step, or, for the unmap rejected after its container lock step, that step and the release step.
pub open spec fn iommu_call_trace_ok(call: IommuCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    match call {
        IommuCall::Map { va, iova, range } => t.len() == 0 || iommu_map_4k_syscall_trace(t, c, va, iova, range),
        IommuCall::Unmap { iova, range } => t.len() == 0 || iommu_unmap_4k_syscall_trace(t, c, iova, range) || iommu_unmap_4k_rejected_trace(t, t[0].old_u, c),
    }
}

pub open spec fn iommu_call_bound(call: IommuCall) -> nat {
    match call {
        IommuCall::Map { va, iova, range } => 4 * range as nat + 2,
        IommuCall::Unmap { iova, range } => range as nat + MAX_CONTAINER_TREE_DEPTH as nat + 5,
    }
}

pub proof fn iommu_call_trace_ok_implies_len_bounded(call: IommuCall, t: Seq<KernelStep>, c: CpuId)
    requires iommu_call_trace_ok(call, t, c),
    ensures t.len() <= iommu_call_bound(call),
{ reveal(iommu_map_4k_syscall_trace); reveal(iommu_unmap_4k_syscall_trace); reveal(iommu_unmap_4k_rejected_trace); }

/// An IOMMU step of `d` keeps every other cpu, every foreign hold, every IOMMU table another cpu holds, and every container,
/// and `d` is outside every syscall or inside an IOMMU call before and after it, or, before the enter step of the unmap, holds
/// its cpu and nothing of its running thread since the container lock step.
pub proof fn iommu_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), iommu_ops_hold(u), iommu_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d), iommu_tables_kept(u, u2, d),
        u2.ctn_mp.dom() == u.ctn_mp.dom(), u2.prc_mp.dom() == u.prc_mp.dom(),
        !in_iommu(u, d) ==> u.prc_mp[cur_thread(u, d).owning_prc].lock_state is Unlocked,
        cpu_outside(u, d) || in_iommu(u, d) || l is IommuUnmap4kEnter && cpu_unbound(u, d) && u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d }),
        cpu_outside(u2, d) || in_iommu(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let ud = u.cpu_arr[d as int];
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); assert(u.thrd_mp.dom().contains(ud.current_thrd->Some_0)); }
    match l {
        StepLabel::IommuMap4kEnter { va_range, iova_range } => { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); },
        StepLabel::IommuUnmap4kEnter { iova_range } => { reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); },
        StepLabel::IommuUnmap4kRefund => {
            reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && ux.current_thrd == ud.current_thrd { assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// An IOMMU step keeps the kill frame: it changes only its own cpu, thread, process, which it holds, and container, and the
/// quotas of containers.
pub proof fn iommu_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), iommu_ops_hold(u), iommu_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    if in_iommu(u, d) { assert(iommu_op_holds(u, d)); }
    match l {
        StepLabel::IommuMap4kEnter { va_range, iova_range } => { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); },
        StepLabel::IommuUnmap4kEnter { iova_range } => { reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); },
        StepLabel::IommuUnmap4kRefund => { reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
}

/// An IOMMU step touches no run queue and no cpu's running thread.
pub proof fn iommu_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), iommu_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::IommuMap4kEnter { va_range, iova_range } => { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); },
        StepLabel::IommuUnmap4kEnter { iova_range } => { reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); },
        StepLabel::IommuUnmap4kRefund => {
            reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
                implies u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); },
        _ => {},
    }
}

/// An IOMMU step keeps the run-queue invariant and the cpu frame, and leaves every waiting thread where it was.
pub proof fn iommu_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), iommu_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    iommu_step_implies_sched_frame(u, u2, l, d);
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// A step that keeps every other cpu, every foreign hold, and every IOMMU table another cpu holds with its process, after
/// which `d` holds what it needs inside an IOMMU call, keeps `iommu_ops_hold`.
pub proof fn frame_implies_iommu_ops_hold_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), iommu_ops_hold(u), others_kept(u, u2, d), foreign_holds_kept(u, u2, d), iommu_tables_kept(u, u2, d),
        in_iommu(u2, d) ==> iommu_op_holds(u2, d),
    ensures iommu_ops_hold(u2),
{
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_iommu(u2, c) implies iommu_op_holds(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int] && cur_thread(u2, c) == cur_thread(u, c));
            assert(in_iommu(u, c) && iommu_op_holds(u, c));
            let t = cur_thread(u, c);
            assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0)) by { reveal(kernel_u_cpu_ownership_wf); };
            assert(u.ctn_mp.dom().contains(t.owning_ctn)) by { reveal(kernel_u_thread_ownership_wf); };
            assert(u2.prc_mp[t.owning_prc].lock_state == u.prc_mp[t.owning_prc].lock_state);
            assert(u2.prc_mp[t.owning_prc].it->Some_0.mapping_4k == u.prc_mp[t.owning_prc].it->Some_0.mapping_4k);
            if t.syscall_progress->Some_0 is IommuUnmap4k { assert(u2.ctn_mp[t.owning_ctn].lock_state == u.ctn_mp[t.owning_ctn].lock_state); }
        }
    };
}

/// After an IOMMU step `d` holds what it needs inside an IOMMU call.
pub proof fn iommu_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), iommu_ops_hold(u), iommu_label(l), labeled_step(l, u, u2, d),
    ensures in_iommu(u2, d) ==> iommu_op_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    match l {
        StepLabel::IommuMap4kEnter { va_range, iova_range } => { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); },
        StepLabel::IommuUnmap4kEnter { iova_range } => { reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); },
        StepLabel::IommuUnmap4kLeaf => {
            reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step);
            let prog = cur_thread(u, d).syscall_progress->Some_0;
            let r = prog->IommuUnmap4k_iova_range;
            let m = prog->IommuUnmap4k_unmapped as int;
            let it2 = u2.prc_mp[cur_thread(u, d).owning_prc].it->Some_0;
            assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len implies it2.mapping_4k.dom().contains(r.view()[k]) by { assert(r.view()[k] != r.view()[m]); };
        },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); },
        StepLabel::IommuUnmap4kRefund => { reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); },
        _ => {},
    }
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuMap4kEnter`.
proof fn iommu_map_4k_enter_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuMap4kEnter,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step);
    let va_range = l->IommuMap4kEnter_va_range;
    let iova_range = l->IommuMap4kEnter_iova_range;
    table_enter_implies_locks_consistent_kept(u, u2, d, p0, va_range, false);
    let pt = u.prc_mp[p0].pt->Some_0;
    let it = u.prc_mp[p0].it->Some_0;
    assert(u2.prc_mp[p0].pt->Some_0.mapping_4k == pt.mapping_4k && u2.prc_mp[p0].it->Some_0.mapping_4k == it.mapping_4k);
    assert forall|k: int| #![trigger va_range.view()[k]] 0 <= k < va_range.len
        implies pt.mapping_4k.dom().contains(va_range.view()[k]) && !pt.mapping_4k[va_range.view()[k]].is_io
            && !it.mapping_4k.dom().contains(iova_range.view()[k]) by {
        assert(pt.mapping_4k.dom().contains(va_range.view()[k]));
        assert(!it.mapping_4k.dom().contains(iova_range.view()[k]));
    };
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuMap4kDirectory`.
proof fn iommu_map_4k_directory_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuMap4kDirectory,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuMap4kLeaf`.
proof fn iommu_map_4k_leaf_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuMap4kLeaf,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step);
    let prog = table_progress(u, d);
    let r = prog->IommuMap4k_iova_range;
    let m = prog->IommuMap4k_mapped as int;
    assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len
        implies !u2.prc_mp[p0].it->Some_0.mapping_4k.dom().contains(r.view()[k]) by {
        assert(r.view()[k] != r.view()[m]);
        assert(table_mapping(u, d).dom().contains(prog->IommuMap4k_va_range.view()[k]));
    };
    assert(table_op_vas(u2, d));
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuMap4kExit`.
proof fn iommu_map_4k_exit_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuMap4kExit,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step);
    table_exit_implies_locks_consistent_kept(u, u2, d, p0);
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuUnmap4kEnter`.
proof fn iommu_unmap_4k_enter_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuUnmap4kEnter,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuUnmap4kLeaf`.
proof fn iommu_unmap_4k_leaf_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuUnmap4kLeaf,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuUnmap4kFlush`.
proof fn iommu_unmap_4k_flush_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuUnmap4kFlush,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuUnmap4kRefund`.
proof fn iommu_unmap_4k_refund_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuUnmap4kRefund,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert(cur_thread(u2, d).syscall_progress == cur_thread(u, d).syscall_progress);
    assert(!table_op(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// `iommu_step_implies_table_invariants_kept` for the label `IommuUnmap4kExit`.
proof fn iommu_unmap_4k_exit_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u),
        table_ops_vas(u), fill_quota(u), fill_quota_2m(u), labeled_step(l, u, u2, d), l is IommuUnmap4kExit,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    iommu_step_implies_frame(u, u2, l, d);
    iommu_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if in_iommu(u, d) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); assert(iommu_op_holds(u, d)); }
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert(table_op(u2, d) ==> table_op_vas(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by {};
    assert(table_maps(u2, p0).0 == table_maps(u, p0).0 && table_maps(u2, p0).1 == table_maps(u, p0).1 && table_maps(u2, p0).2 == table_maps(u, p0).2);
    assert(!held_by_other(u.prc_mp[p0].lock_state, d));
    iommu_table_step_implies_vas_and_fill_quotas_kept(u, u2, d, p0);
}

/// An IOMMU step keeps pagetable lock consistency, the VA progress of every cpu inside, and both fill quotas: the map enter
/// and exit steps take and drop a read hold and the windows of the VA range, and the other steps change only the IOMMU table
/// of `d`'s process, which no other cpu reads. One label at a time.
pub proof fn iommu_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), iommu_ops_hold(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u),
        fill_quota_2m(u), iommu_label(l), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    if l is IommuMap4kEnter { iommu_map_4k_enter_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuMap4kDirectory { iommu_map_4k_directory_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuMap4kLeaf { iommu_map_4k_leaf_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuMap4kExit { iommu_map_4k_exit_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuUnmap4kEnter { iommu_unmap_4k_enter_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuUnmap4kLeaf { iommu_unmap_4k_leaf_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuUnmap4kFlush { iommu_unmap_4k_flush_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is IommuUnmap4kRefund { iommu_unmap_4k_refund_step_implies_table_invariants_kept(u, u2, l, d); }
    else { iommu_unmap_4k_exit_step_implies_table_invariants_kept(u, u2, l, d); }
}

/// The VA progress and both fill quotas after an IOMMU step of `d` on its process `p0` that keeps every table's presence and
/// windows, every mapping the VA progress reads but the IOMMU table of `p0`, and `d`'s own VA progress: only an IOMMU map on
/// `p0` reads that table, and `d` holds `p0`.
proof fn iommu_table_step_implies_vas_and_fill_quotas_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), iommu_ops_hold(u), others_kept(u, u2, d), others_unchanged(u, u2, d),
        others_slices_same(u, u2, d), !table_sharer(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 ==> table_maps(u2, p) == table_maps(u, p),
        table_maps(u2, p0).0 == table_maps(u, p0).0, table_maps(u2, p0).1 == table_maps(u, p0).1, table_maps(u2, p0).2 == table_maps(u, p0).2,
        !held_by_other(u.prc_mp[p0].lock_state, d), table_op(u2, d) ==> table_op_vas(u2, d),
        table_op(u2, d) && table_filling(u2, d) ==> fill_quota_at(u2, d) && fill_quota_2m_at(u2, d),
    ensures table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c));
        assert(sharer_vas(u, c) && table_progress(u2, c) == table_progress(u, c));
        let r = table_range(u, c);
        let p = table_proc(u, c);
        if p != p0 { assert(table_maps(u2, p) == table_maps(u, p)); }
        assert(table_mapping(u2, c) == table_mapping(u, c));
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            if ch != p0 { assert(table_maps(u2, ch) == table_maps(u, ch)); }
            assert(u2.prc_mp[ch].pt->Some_0.mapping_4k == u.prc_mp[ch].pt->Some_0.mapping_4k);
        }
    };
    iommu_table_step_implies_other_ops_vas_kept(u, u2, d, p0);
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by { if c != d { assert(table_op(u2, c) && c != d); } };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
}

/// A step of `d` that keeps every other cpu's status and every mapping the VA progress reads but the IOMMU table of `p0`,
/// which no other cpu write-holds with its process, keeps the VA progress of every other table op: an IOMMU map on `p0`
/// would write-hold `p0`.
proof fn iommu_table_step_implies_other_ops_vas_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), iommu_ops_hold(u), others_unchanged(u, u2, d), others_kept(u, u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 ==> table_maps(u2, p) == table_maps(u, p),
        table_maps(u2, p0).0 == table_maps(u, p0).0, table_maps(u2, p0).1 == table_maps(u, p0).1, table_maps(u2, p0).2 == table_maps(u, p0).2,
        !held_by_other(u.prc_mp[p0].lock_state, d),
    ensures forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && c != d ==> table_op_vas(u2, c),
{
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && c != d implies table_op_vas(u2, c) by {
        assert(cpu_kept(u, u2, c));
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_op(u, c));
        assert(table_op_vas(u, c));
        if table_proc(u, c) != p0 { assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c))); }
        else if table_progress(u, c) is IommuMap4k {
            assert(in_iommu(u, c) && iommu_op_holds(u, c));
            assert(u.prc_mp[p0].lock_state == (LockStateU::WriteLocked { writer: c }));
        }
        else {
            assert(table_mapping(u2, c) == table_mapping(u, c));
            assert(table_pagetable(u2, c).mapping_2m == table_pagetable(u, c).mapping_2m && table_pagetable(u2, c).mapping_1g == table_pagetable(u, c).mapping_1g);
        }
    };
}

/// Never blocked inside an IOMMU call: a map maps its next page while pages remain and then exits, holding its process and
/// IOMMU table and reading its page table; an unmap clears its next IOVA, flushes, and exits.
pub proof fn invariants_implies_iommu_never_blocked(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), iommu_ops_hold(u), in_iommu(u, c),
    ensures iommu_next_pre(u, c),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_exit_step_pre); reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_flush_step_pre);
    reveal(iommu_unmap_4k_exit_step_pre);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    assert(iommu_op_holds(u, c));
    assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0));
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog is IommuMap4k {
        assert(table_op(u, c));
        assert(table_op_holds_locks(u, c));
        assert(table_op_shape(u, c));
        assert(table_op_vas(u, c));
        if prog->IommuMap4k_mapped < prog->IommuMap4k_va_range.len {
            assert(table_mapping(u, c).dom().contains(prog->IommuMap4k_va_range.view()[prog->IommuMap4k_mapped as int]));
        }
    } else if prog->IommuUnmap4k_unmapped < prog->IommuUnmap4k_iova_range.len {
        assert(u.prc_mp[cur_thread(u, c).owning_prc].it->Some_0.mapping_4k.dom().contains(
            prog->IommuUnmap4k_iova_range.view()[prog->IommuUnmap4k_unmapped as int]));
    }
}
} // verus!
