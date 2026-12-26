//! The pager's `unmap_caller_4k`. A pager unmaps 4K pages of the thread that
//! page-faulted to it: from its enter step to its exit step it write-holds its cpu, its running thread, and its recorded
//! caller, which waits for its reply in an interrupt, read-holds the page table of the caller's process, and write-holds the
//! windows of its range there (`table_proc` is the caller's process). `cpu_refs_held` gives the caller's lock and state;
//! the steps also need the caller in the pager's container, and its exit unlocks the caller, which stays well formed only if
//! it records no progress, so a pager holds both (`unmap_caller_holds`, design item N4).
//!
//! The step changes the page table of a process the acting cpu does not run; `proc_kept` (`kill_frame.rs`) admits that
//! through its disjunct `caller_table_changed`.
use vstd::prelude::*;
use crate::*;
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
use crate::family_iommu::*;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_unmap_caller_4k_spec::*;

verus! {
pub open spec fn unmap_caller_label(l: StepLabel) -> bool {
    ||| l is UnmapCaller4kEnter || l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed
    ||| l is UnmapCaller4kRefund || l is UnmapCaller4kExit
}

/// `c` is inside `unmap_caller_4k`: its cpu is write-locked and its running thread records the call's progress.
pub open spec fn in_unmap_caller(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is UnmapCaller4k
}

/// The recorded caller of pager `c` belongs to the pager's container and records no progress.
pub open spec fn unmap_caller_holds(u: KernelU, c: CpuId) -> bool {
    let f = u.thrd_mp[cur_thread(u, c).caller->Some_0];
    f.owning_ctn == cur_thread(u, c).owning_ctn && f.syscall_progress is None
}

/// Every cpu inside `unmap_caller_4k` has what `unmap_caller_holds` says.
pub open spec fn unmap_callers_hold(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_unmap_caller(u, c) ==> unmap_caller_holds(u, c) }

/// Some step of `c` inside `unmap_caller_4k` is enabled.
pub open spec fn unmap_caller_next_pre(u: KernelU, c: CpuId) -> bool {
    unmap_caller_4k_leaf_step_pre(u, c) || unmap_caller_4k_flush_step_pre(u, c) || unmap_caller_4k_refund_step_pre(u, c)
}

/// One call with its arguments.
pub ghost struct UnmapCallerCall { pub va: VAddr, pub range: usize }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: the success trace, or nothing on failure.
pub open spec fn unmap_caller_call_trace_ok(call: UnmapCallerCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    t.len() == 0 || unmap_caller_4k_syscall_trace(t, c, call.va, call.range)
}

pub open spec fn unmap_caller_call_bound(call: UnmapCallerCall) -> nat { call.range as nat + NUM_CPUS as nat + MAX_CONTAINER_TREE_DEPTH as nat + 4 }

pub proof fn unmap_caller_call_trace_ok_implies_len_bounded(call: UnmapCallerCall, t: Seq<KernelStep>, c: CpuId)
    requires unmap_caller_call_trace_ok(call, t, c),
    ensures t.len() <= unmap_caller_call_bound(call),
{ reveal(unmap_caller_4k_syscall_trace); }

/// An `unmap_caller_4k` step of `d` keeps every other cpu and every object lock, and `d` is outside every syscall or inside
/// `unmap_caller_4k` before and after it.
pub proof fn unmap_caller_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        cpu_outside(u, d) || in_unmap_caller(u, d), cpu_outside(u2, d) || in_unmap_caller(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_arr[d as int];
    let f = cur_thread(u, d).caller->Some_0;
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(f)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// The facts every `unmap_caller_4k` step starts from about its frame and, inside the call, its caller and table hold.
proof fn unmap_caller_step_implies_start(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), pagetable_locks_consistent(u), unmap_callers_hold(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        cpu_outside(u, d) || in_unmap_caller(u, d), cpu_outside(u2, d) || in_unmap_caller(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
        in_unmap_caller(u, d) ==> unmap_caller_holds(u, d) && table_op(u, d) && table_op_holds_locks(u, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_frame(u, u2, l, d);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    if in_unmap_caller(u, d) { assert(unmap_caller_holds(u, d)); assert(table_op(u, d)); assert(table_op_holds_locks(u, d)); }
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kEnter`.
proof fn unmap_caller_4k_enter_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kEnter, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kLeaf`.
proof fn unmap_caller_4k_leaf_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kLeaf, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kTlbFlush`.
proof fn unmap_caller_4k_tlb_flush_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kTlbFlush, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kTlbVaFlush`.
proof fn unmap_caller_4k_tlb_va_flush_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kTlbVaFlush, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kFlushed`.
proof fn unmap_caller_4k_flushed_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kFlushed, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kRefund`.
proof fn unmap_caller_4k_refund_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kRefund, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `unmap_caller_step_implies_kill_frame` for the label `UnmapCaller4kExit`.
proof fn unmap_caller_4k_exit_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), l is UnmapCaller4kExit, labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_start(u, u2, l, d);
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// An `unmap_caller_4k` step keeps the kill frame, the caller's table by `caller_table_changed`: it changes its own cpu and thread, the
/// lock of its caller, which it takes unlocked and releases, the page table of the caller's process, and the quotas and cpu
/// set of containers. One label at a time.
pub proof fn unmap_caller_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    if l is UnmapCaller4kEnter { unmap_caller_4k_enter_step_implies_kill_frame(u, u2, l, d); }
    else if l is UnmapCaller4kLeaf { unmap_caller_4k_leaf_step_implies_kill_frame(u, u2, l, d); }
    else if l is UnmapCaller4kTlbFlush { unmap_caller_4k_tlb_flush_step_implies_kill_frame(u, u2, l, d); }
    else if l is UnmapCaller4kTlbVaFlush { unmap_caller_4k_tlb_va_flush_step_implies_kill_frame(u, u2, l, d); }
    else if l is UnmapCaller4kFlushed { unmap_caller_4k_flushed_step_implies_kill_frame(u, u2, l, d); }
    else if l is UnmapCaller4kRefund { unmap_caller_4k_refund_step_implies_kill_frame(u, u2, l, d); }
    else { unmap_caller_4k_exit_step_implies_kill_frame(u, u2, l, d); }
}

/// An `unmap_caller_4k` step keeps what the status of every other cpu reads beyond its own entry: the threads other cpus
/// hold, every container's root process, and the user-VA bound.
pub proof fn unmap_caller_step_implies_holder_refs_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures holder_refs_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    if in_unmap_caller(u, d) {
        assert(table_op(u, d));
        assert(table_op_holds_locks(u, d));
    }
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].root_prc == u.ctn_mp[c].root_prc by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
}

/// An `unmap_caller_4k` step touches no run queue and no cpu's running thread.
pub proof fn unmap_caller_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
                implies u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
}

/// An `unmap_caller_4k` step keeps the run-queue invariant and the cpu frame, and leaves every waiting thread where it was:
/// the caller waits for its reply, not on a run queue.
pub proof fn unmap_caller_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    unmap_caller_step_implies_sched_frame(u, u2, l, d);
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// A step that keeps every other cpu and every thread another cpu write-holds in its container and progress, after which
/// `d` has what it needs inside `unmap_caller_4k`, keeps `unmap_callers_hold`: a pager write-holds its caller.
pub proof fn frame_implies_unmap_callers_hold_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), unmap_callers_hold(u), others_kept(u, u2, d),
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && held_by_other(u.thrd_mp[t].lock_state, d)
            ==> u2.thrd_mp[t].owning_ctn == u.thrd_mp[t].owning_ctn && u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress,
        in_unmap_caller(u2, d) ==> unmap_caller_holds(u2, d),
    ensures unmap_callers_hold(u2),
{
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_unmap_caller(u2, c) implies unmap_caller_holds(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int] && cur_thread(u2, c) == cur_thread(u, c));
            assert(in_unmap_caller(u, c) && unmap_caller_holds(u, c));
            assert(table_op(u, c));
            assert(table_op_holds_locks(u, c));
            let f = cur_thread(u, c).caller->Some_0;
            assert(u2.thrd_mp[f].owning_ctn == u.thrd_mp[f].owning_ctn);
        }
    };
}

/// A kill frame or the frame of a kill or exit step keeps every thread another cpu write-holds in its
/// container and progress.
pub proof fn kill_frames_implies_held_threads_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_frame(u, u2, d) || kill_d_frame(u, u2, d),
    ensures
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && held_by_other(u.thrd_mp[t].lock_state, d)
            ==> u2.thrd_mp[t].owning_ctn == u.thrd_mp[t].owning_ctn && u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress,
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && held_by_other(u.thrd_mp[t].lock_state, d)
        implies u2.thrd_mp[t].owning_ctn == u.thrd_mp[t].owning_ctn && u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress by {
        if !kill_d_frame(u, u2, d) { assert(u2.thrd_mp.dom().contains(t) && thread_kept(u, u2, d, t)); }
    };
}

/// After an `unmap_caller_4k` step `d` has what it needs inside the call: its caller, in its container, records no progress,
/// as an unlocked well-formed thread at the enter step.
pub proof fn unmap_caller_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), unmap_callers_hold(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures in_unmap_caller(u2, d) ==> unmap_caller_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    if in_unmap_caller(u, d) { assert(unmap_caller_holds(u, d)); }
    match l {
        StepLabel::UnmapCaller4kEnter { range } => {
            reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step);
            assert(thread_wf_at(u.thrd_mp[cur_thread(u, d).caller->Some_0]));
        },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); },
        StepLabel::UnmapCaller4kRefund => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
}

/// The leaf step of `d` clearing page `v` of its range in the caller's table keeps the VA progress of every other cpu
/// inside: another cpu working on or sharing from that table never has `v` in its range, since both hold its window, and no
/// cpu writes a table `d` reads.
proof fn unmap_caller_leaf_implies_others_vas_kept(u: KernelU, u2: KernelU, d: CpuId, v: VAddr)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_op(u, d), table_progress(u, d) is UnmapCaller4k,
        table_progress(u, d)->UnmapCaller4k_unmapped < table_progress(u, d)->UnmapCaller4k_range.len,
        v == table_progress(u, d)->UnmapCaller4k_range.view()[table_progress(u, d)->UnmapCaller4k_unmapped as int],
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != table_proc(u, d) ==> table_maps(u2, p) == table_maps(u, p),
        table_pagetable(u2, d).mapping_2m == table_pagetable(u, d).mapping_2m, table_pagetable(u2, d).mapping_1g == table_pagetable(u, d).mapping_1g,
        u2.prc_mp[table_proc(u, d)].it == u.prc_mp[table_proc(u, d)].it, table_proc(u2, d) == table_proc(u, d),
        table_pagetable(u2, d).mapping_4k.dom() == table_pagetable(u, d).mapping_4k.dom().remove(v),
        forall|va: VAddr| #![trigger u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va]] va != v
            ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va] == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va],
        table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
    ensures table_ops_vas(u2),
{
    assert(table_op_holds_locks(u, d) && table_op_shape(u, d));
    let p0 = table_proc(u, d);
    let rd = table_range(u, d);
    va_range_2m_windows_contains_window_of_first_n_pages(rd, rd.len as int);
    assert(va_range_2m_windows(rd).contains(window_of(v)));
    assert(table_windows(u, p0)[window_of(v)] == (LockStateU::WriteLocked { writer: d }));
    assert(table_lock(u, p0).read_held_by(d));
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c));
        assert(sharer_vas(u, c) && sharer_holds_tables(u, c) && table_progress(u2, c) == table_progress(u, c));
        let p = table_proc(u, c);
        let rc = table_range(u, c);
        if p != p0 { assert(table_maps(u2, p) == table_maps(u, p)); }
        else {
            va_range_2m_windows_contains_window_of_first_n_pages(rc, rc.len as int);
            assert forall|k: int| #![trigger rc.view()[k]] 0 <= k < rc.len && table_windowed(u, c) implies rc.view()[k] != v by {
                if rc.view()[k] == v { assert(va_range_2m_windows(rc).contains(window_of(v))); }
            };
        }
        assert forall|k: int| #![trigger rc.view()[k]] sharer_shared(u2, c) <= k < rc.len && !(table_progress(u2, c) is IpcPages)
            implies table_mapping(u2, c).dom().contains(rc.view()[k]) by { assert(table_mapping(u, c).dom().contains(rc.view()[k])); };
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            if ch != p0 { assert(table_maps(u2, ch) == table_maps(u, ch)); }
            assert forall|k: int| #![trigger rt.view()[k]] sharer_shared(u2, c) <= k < rc.len && !(table_progress(u2, c) is IpcPages)
                implies !u2.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                assert(!u.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]));
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_vas(u, c) && table_op_holds_locks(u, c) && table_op_shape(u, c));
            if table_proc(u, c) != p0 { assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c))); }
            else {
                assert(table_lock(u, p0).read_held_by(c));
                let rc = table_range(u, c);
                va_range_2m_windows_contains_window_of_first_n_pages(rc, rc.len as int);
                assert forall|k: int| #![trigger rc.view()[k]] 0 <= k < rc.len && table_windowed(u, c) implies rc.view()[k] != v by {
                    if rc.view()[k] == v { assert(va_range_2m_windows(rc).contains(window_of(v))); }
                };
                assert(table_progress(u2, c) == table_progress(u, c) && table_proc(u2, c) == p0);
                table_op_vas_kept_off_page(u, u2, c, p0, v, false);
            }
        }
    };
}

/// The facts every `unmap_caller_4k` step starts from for the table invariants: its frame, every other cpu unchanged, and
/// `d`'s table op status.
proof fn unmap_caller_step_implies_table_start(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2), others_unchanged(u, u2, d),
        cpu_outside(u, d) || in_unmap_caller(u, d), cpu_outside(u2, d) || in_unmap_caller(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_kill(u, d), !in_kill(u2, d), !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
        table_op(u, d) ==> table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_frame(u, u2, l, d);
    unmap_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kEnter`.
proof fn unmap_caller_4k_enter_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kEnter,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    let q = u.thrd_mp[cur_thread(u, d).caller->Some_0].owning_prc;
    reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step);
    let range = l->UnmapCaller4kEnter_range;
    let pt = table_pagetable(u2, d);
    assert forall|k: int| #![trigger range.view()[k]] 0 <= k < range.len implies pt.mapping_4k.dom().contains(range.view()[k]) && !pt.mapping_4k[range.view()[k]].is_io by {
        assert(u.prc_mp[q].pt->Some_0.mapping_4k.dom().contains(range.view()[k]));
    };
    table_enter_implies_locks_consistent_kept(u, u2, d, q, range, false);
    table_mappings_same_implies_vas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kLeaf`.
proof fn unmap_caller_4k_leaf_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kLeaf,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step);
    let prog = table_progress(u, d);
    let r = prog->UnmapCaller4k_range;
    let m = prog->UnmapCaller4k_unmapped as int;
    assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len
        implies table_mapping(u2, d).dom().contains(r.view()[k]) && !table_mapping(u2, d)[r.view()[k]].is_io by {
        assert(r.view()[k] != r.view()[m]);
        assert(table_mapping(u, d).dom().contains(r.view()[k]));
    };
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    unmap_caller_leaf_implies_others_vas_kept(u, u2, d, r.view()[m]);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// The table invariants after a step of `d` that keeps every other cpu, `d`'s status, every table view, every mapping, and
/// every IOMMU table: the flush, flushed, and refund steps of `unmap_caller_4k`.
proof fn unmap_caller_tables_same_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), others_kept(u, u2, d), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d),
        table_status_same(u, u2, d), table_op(u, d) ==> table_op_shape(u2, d), table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
        table_op(u2, d) && table_filling(u2, d) ==> fill_quota_at(u2, d) && fill_quota_2m_at(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] table_view(u2, p) == table_view(u, p),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] table_maps(u2, p) == table_maps(u, p),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    table_mappings_same_implies_vas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p) == table_view(u, p));
    };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kTlbFlush`.
proof fn unmap_caller_4k_tlb_flush_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kTlbFlush,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    unmap_caller_tables_same_step_implies_table_invariants_kept(u, u2, d);
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kTlbVaFlush`.
proof fn unmap_caller_4k_tlb_va_flush_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kTlbVaFlush,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    reveal(unmap_caller_4k_flush_step_pre); reveal(caller_process_tlb_va_flush_step);
    unmap_caller_tables_same_step_implies_table_invariants_kept(u, u2, d);
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kFlushed`.
proof fn unmap_caller_4k_flushed_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kFlushed,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step);
    unmap_caller_tables_same_step_implies_table_invariants_kept(u, u2, d);
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kRefund`.
proof fn unmap_caller_4k_refund_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kRefund,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    unmap_caller_tables_same_step_implies_table_invariants_kept(u, u2, d);
}

/// `unmap_caller_step_implies_table_invariants_kept` for the label `UnmapCaller4kExit`.
proof fn unmap_caller_4k_exit_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), l is UnmapCaller4kExit,
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_table_start(u, u2, l, d);
    let q = u.thrd_mp[cur_thread(u, d).caller->Some_0].owning_prc;
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step);
    table_exit_implies_locks_consistent_kept(u, u2, d, q);
    table_mappings_same_implies_vas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// An `unmap_caller_4k` step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and
/// every IOMMU table: enter and exit take and drop a read hold and the windows of the range in the caller's table, the leaf
/// clears a page whose window `d` holds, and the other steps keep every table. One label at a time.
pub proof fn unmap_caller_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), unmap_caller_label(l),
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    if l is UnmapCaller4kEnter { unmap_caller_4k_enter_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is UnmapCaller4kLeaf { unmap_caller_4k_leaf_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is UnmapCaller4kTlbFlush { unmap_caller_4k_tlb_flush_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is UnmapCaller4kTlbVaFlush { unmap_caller_4k_tlb_va_flush_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is UnmapCaller4kFlushed { unmap_caller_4k_flushed_step_implies_table_invariants_kept(u, u2, l, d); }
    else if l is UnmapCaller4kRefund { unmap_caller_4k_refund_step_implies_table_invariants_kept(u, u2, l, d); }
    else { unmap_caller_4k_exit_step_implies_table_invariants_kept(u, u2, l, d); }
}

/// Never blocked inside `unmap_caller_4k`: the leaf step while pages remain, the flush steps once every page is cleared, and
/// the refund and exit steps once the flush is recorded, holding the caller and reading its table.
pub proof fn invariants_implies_unmap_caller_never_blocked(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), unmap_callers_hold(u), in_unmap_caller(u, c),
    ensures unmap_caller_next_pre(u, c),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_refund_step_pre);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    assert(unmap_caller_holds(u, c));
    assert(table_op(u, c));
    assert(table_op_holds_locks(u, c) && table_op_shape(u, c));
    assert(table_op_vas(u, c));
    assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0));
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog->UnmapCaller4k_unmapped < prog->UnmapCaller4k_range.len {
        assert(table_mapping(u, c).dom().contains(prog->UnmapCaller4k_range.view()[prog->UnmapCaller4k_unmapped as int]));
    }
}
} // verus!
