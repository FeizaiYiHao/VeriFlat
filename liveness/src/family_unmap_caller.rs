//! The pager's `unmap_caller_4k`, ready for the world but not yet listed in it. A pager unmaps 4K pages of the thread that
//! page-faulted to it: from its enter step to its exit step it write-holds its cpu, its running thread, and its recorded
//! caller, which waits for its reply in an interrupt, read-holds the page table of the caller's process, and write-holds the
//! windows of its range there (`table_proc` is the caller's process). `cpu_refs_held` gives the caller's lock and state;
//! the steps also need the caller in the pager's container, and its exit unlocks the caller, which stays well formed only if
//! it records no progress, so a pager holds both (`unmap_caller_holds`, design item N4).
//!
//! The step changes the page table of a process the acting cpu does not run, which the last clause of `proc_kept` in
//! `kill_frame.rs` does not admit. `proc_kept_with_caller_table` and `kill_frame_with_caller_table` below are LOCAL COPIES of
//! `proc_kept` and `kill_frame` with the one disjunct proposed for that clause (`caller_table_changed`); the family's kill
//! frame is proved against them.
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
    &&& u.cpu_array[c as int].lock_state is WriteLocked
    &&& u.cpu_array[c as int].current_thread is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is UnmapCaller4k
}

/// The recorded caller of pager `c` belongs to the pager's container and records no progress.
pub open spec fn unmap_caller_holds(u: KernelU, c: CpuId) -> bool {
    let f = u.thread_map[cur_thread(u, c).caller->Some_0];
    f.owning_container == cur_thread(u, c).owning_container && f.syscall_progress is None
}

/// Every cpu inside `unmap_caller_4k` has what `unmap_caller_holds` says.
pub open spec fn unmap_callers_hold(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_array[c as int]] in_unmap_caller(u, c) ==> unmap_caller_holds(u, c) }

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

/// The step of `d` changes, of process `p`, only the page table, and `p` is the process of the caller `d`'s running thread
/// records.
pub open spec fn caller_table_changed(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    &&& index_valid(NUM_CPUS, d) && u.cpu_array[d as int].current_thread is Some && cur_thread(u, d).caller is Some
    &&& u.thread_map[cur_thread(u, d).caller->Some_0].owning_proc == p
    &&& proc_kview(u2.process_map[p]) == (ProcessU { pagetable: u2.process_map[p].pagetable, ..proc_kview(u.process_map[p]) })
}

/// LOCAL COPY of `proc_kept` (kill_frame.rs) with the proposed disjunct `caller_table_changed` in its last clause.
pub open spec fn proc_kept_with_caller_table(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    let a = u.process_map[p];
    let b = u2.process_map[p];
    &&& b.parent == a.parent && b.uppertree_seq == a.uppertree_seq && b.depth == a.depth
    &&& b.children != a.children ==> a.lock_state == (LockStateU::WriteLocked { writer: d }) && children_grown_fresh(u, u2, p)
    &&& b.killed == a.killed && b.zombie == a.zombie && (b.pagetable is Some) == (a.pagetable is Some)
    &&& b.lock_state != a.lock_state ==> a.lock_state is Unlocked || a.lock_state == (LockStateU::WriteLocked { writer: d })
    &&& b.owned_threads != a.owned_threads ==> a.lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p) && !a.zombie
    &&& proc_kview(b) != proc_kview(a)
        ==> index_valid(NUM_CPUS, d) && u.cpu_array[d as int].current_thread is Some && u.cpu_array[d as int].current_process == Some(p)
            || a.lock_state == (LockStateU::WriteLocked { writer: d }) || a.owned_threads.len() > 0 && proc_pci_moved(a, b) || caller_table_changed(u, u2, d, p)
}

/// LOCAL COPY of `kill_frame` (kill_frame.rs) with `proc_kept_with_caller_table` in place of `proc_kept`.
pub open spec fn kill_frame_with_caller_table(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& u.process_map.dom().subset_of(u2.process_map.dom())
    &&& forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u.process_map.dom().contains(p) ==> proc_kept_with_caller_table(u, u2, d, p)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u2.process_map.dom().contains(p) && !u.process_map.dom().contains(p) ==> proc_new_ok(u2, d, p)
    &&& u.thread_map.dom().subset_of(u2.thread_map.dom())
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) ==> thread_kept(u, u2, d, t)
    &&& forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_array[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_array[x as int].op is InStep
    &&& u2.kernel_l4_end == u.kernel_l4_end
    &&& in_kill(u, d) || in_kill(u2, d) ==> u2.process_map == u.process_map && u2.thread_map == u.thread_map
        && u2.cpu_array[d as int].lock_state == u.cpu_array[d as int].lock_state && u2.cpu_array[d as int].current_thread == u.cpu_array[d as int].current_thread
        && u2.cpu_array[d as int].current_process == u.cpu_array[d as int].current_process
    &&& index_valid(NUM_CPUS, d) && !cpu_outside(u2, d) && u2.cpu_array[d as int].current_thread is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_array[d as int].current_thread == u.cpu_array[d as int].current_thread && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || cur_thread(u2, d).syscall_progress is None
}

/// The kill frame admits every step the extended one does not distinguish: it implies the extended one.
pub proof fn kill_frame_implies_kill_frame_with_caller_table(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_frame(u, u2, d),
    ensures kill_frame_with_caller_table(u, u2, d),
{ assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u.process_map.dom().contains(p) implies proc_kept_with_caller_table(u, u2, d, p) by { assert(proc_kept(u, u2, d, p)); }; }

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
    let ud = u.cpu_array[d as int];
    let f = cur_thread(u, d).caller->Some_0;
    let changed = u.container_map.dom().filter(|c: RwLockContainerPtr| u.container_map[c] != u2.container_map[c]);
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step); },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) implies u2.container_map[c].lock_state == u.container_map[c].lock_state
                && u2.container_map[c].pcid_allocator_lock == u.container_map[c].pcid_allocator_lock && u2.container_map[c].free_pcids == u.container_map[c].free_pcids by {
                if u.container_map[c] != u2.container_map[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_array[x as int] == u.cpu_array[x as int] && (u.cpu_array[x as int].current_thread is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_array[x as int];
        if ux.current_thread is Some && (ux.current_thread == ud.current_thread || ux.current_thread == Some(f)) {
            assert(u.thread_map[ux.current_thread->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_array[x as int] == u.cpu_array[x as int]); };
}

/// An `unmap_caller_4k` step keeps the kill frame extended by `caller_table_changed`: it changes its own cpu and thread, the
/// lock of its caller, which it takes unlocked and releases, the page table of the caller's process, and the quotas and cpu
/// set of containers.
pub proof fn unmap_caller_step_implies_kill_frame_with_caller_table(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_callers_hold(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame_with_caller_table(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_frame(u, u2, l, d);
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    if in_unmap_caller(u, d) { assert(unmap_caller_holds(u, d) && table_op(u, d) && table_op_holds_locks(u, d)); }
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step); },
        StepLabel::UnmapCaller4kRefund => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thread_map.dom().contains(t) { assert(thread_wf_at(u.thread_map[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u.process_map.dom().contains(p) implies proc_kept_with_caller_table(u, u2, d, p) by {};
}

/// An `unmap_caller_4k` step keeps what the status of every other cpu reads beyond its own entry: the threads other cpus
/// hold, every container's root process, and the user-VA bound.
pub proof fn unmap_caller_step_implies_holder_refs_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures holder_refs_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    if in_unmap_caller(u, d) {
        assert(table_op(u, d));
        assert(table_op_holds_locks(u, d));
    }
    let changed = u.container_map.dom().filter(|c: RwLockContainerPtr| u.container_map[c] != u2.container_map[c]);
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step); },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) implies u2.container_map[c].root_process == u.container_map[c].root_process by {
                if u.container_map[c] != u2.container_map[c] { assert(changed.contains(c)); }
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
    let changed = u.container_map.dom().filter(|c: RwLockContainerPtr| u.container_map[c] != u2.container_map[c]);
    match l {
        StepLabel::UnmapCaller4kEnter { range } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step); },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c)
                implies u2.container_map[c].scheduler == u.container_map[c].scheduler && u2.container_map[c].cpu_set_killed == u.container_map[c].cpu_set_killed by {
                if u.container_map[c] != u2.container_map[c] { assert(changed.contains(c)); }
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
        forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && held_by_other(u.thread_map[t].lock_state, d)
            ==> u2.thread_map[t].owning_container == u.thread_map[t].owning_container && u2.thread_map[t].syscall_progress == u.thread_map[t].syscall_progress,
        in_unmap_caller(u2, d) ==> unmap_caller_holds(u2, d),
    ensures unmap_callers_hold(u2),
{
    assert forall|c: CpuId| #![trigger u2.cpu_array[c as int]] in_unmap_caller(u2, c) implies unmap_caller_holds(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_array[c as int] == u.cpu_array[c as int] && cur_thread(u2, c) == cur_thread(u, c));
            assert(in_unmap_caller(u, c) && unmap_caller_holds(u, c));
            assert(table_op(u, c) && table_op_holds_locks(u, c));
            let f = cur_thread(u, c).caller->Some_0;
            assert(u2.thread_map[f].owning_container == u.thread_map[f].owning_container);
        }
    };
}

/// A kill frame, extended or not, or the frame of a kill or exit step keeps every thread another cpu write-holds in its
/// container and progress.
pub proof fn kill_frames_implies_held_threads_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_frame(u, u2, d) || kill_frame_with_caller_table(u, u2, d) || kill_d_frame(u, u2, d),
    ensures
        forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && held_by_other(u.thread_map[t].lock_state, d)
            ==> u2.thread_map[t].owning_container == u.thread_map[t].owning_container && u2.thread_map[t].syscall_progress == u.thread_map[t].syscall_progress,
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && held_by_other(u.thread_map[t].lock_state, d)
        implies u2.thread_map[t].owning_container == u.thread_map[t].owning_container && u2.thread_map[t].syscall_progress == u.thread_map[t].syscall_progress by {
        if !kill_d_frame(u, u2, d) { assert(u2.thread_map.dom().contains(t) && thread_kept(u, u2, d, t)); }
    };
}

/// After an `unmap_caller_4k` step `d` has what it needs inside the call: its caller, in its container, records no progress,
/// as an unlocked well-formed thread at the enter step.
pub proof fn unmap_caller_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), unmap_callers_hold(u), unmap_caller_label(l), labeled_step(l, u, u2, d),
    ensures in_unmap_caller(u2, d) ==> unmap_caller_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    if in_unmap_caller(u, d) { assert(unmap_caller_holds(u, d)); }
    match l {
        StepLabel::UnmapCaller4kEnter { range } => {
            reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step);
            assert(thread_wf_at(u.thread_map[cur_thread(u, d).caller->Some_0]));
        },
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step); },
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
        u2.process_map[table_proc(u, d)].iommu_table == u.process_map[table_proc(u, d)].iommu_table, table_proc(u2, d) == table_proc(u, d),
        table_pagetable(u2, d).mapping_4k.dom() == table_pagetable(u, d).mapping_4k.dom().remove(v),
        forall|va: VAddr| #![trigger u2.process_map[table_proc(u, d)].pagetable->Some_0.mapping_4k[va]] va != v
            ==> u2.process_map[table_proc(u, d)].pagetable->Some_0.mapping_4k[va] == u.process_map[table_proc(u, d)].pagetable->Some_0.mapping_4k[va],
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
        assert(u2.cpu_array[c as int] == u.cpu_array[c as int]);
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
                implies !u2.process_map[ch].pagetable->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                assert(!u.process_map[ch].pagetable->Some_0.mapping_4k.dom().contains(rt.view()[k]));
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_array[c as int] == u.cpu_array[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_vas(u, c) && table_op_holds_locks(u, c) && table_op_shape(u, c));
            if table_proc(u, c) != p0 { assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c))); }
            else {
                assert(table_lock(u, p0).read_held_by(c));
                let rc = table_range(u, c);
                va_range_2m_windows_contains_window_of_first_n_pages(rc, rc.len as int);
                assert forall|k: int| #![trigger rc.view()[k]] 0 <= k < rc.len implies rc.view()[k] != v by {
                    if rc.view()[k] == v { assert(va_range_2m_windows(rc).contains(window_of(v))); }
                };
            }
        }
    };
}

/// An `unmap_caller_4k` step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and
/// every IOMMU table: enter and exit take and drop a read hold and the windows of the range in the caller's table, the leaf
/// clears a page whose window `d` holds, and the other steps keep every table.
pub proof fn unmap_caller_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), unmap_caller_label(l),
        labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    unmap_caller_step_implies_frame(u, u2, l, d);
    unmap_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    let q = u.thread_map[cur_thread(u, d).caller->Some_0].owning_proc;
    match l {
        StepLabel::UnmapCaller4kEnter { range } => {
            reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step);
            let pt = table_pagetable(u2, d);
            assert forall|k: int| #![trigger range.view()[k]] 0 <= k < range.len implies pt.mapping_4k.dom().contains(range.view()[k]) && !pt.mapping_4k[range.view()[k]].is_io by {
                assert(u.process_map[q].pagetable->Some_0.mapping_4k.dom().contains(range.view()[k]));
            };
            table_enter_implies_locks_consistent_kept(u, u2, d, q, range, false);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::UnmapCaller4kLeaf => {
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
        },
        StepLabel::UnmapCaller4kTlbFlush => {
            reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::UnmapCaller4kTlbVaFlush => {
            reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::UnmapCaller4kFlushed => {
            reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::UnmapCaller4kRefund => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::UnmapCaller4kExit => {
            reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step);
            table_exit_implies_locks_consistent_kept(u, u2, d, q);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u.process_map.dom().contains(p)
        implies u2.process_map.dom().contains(p) && u2.process_map[p].iommu_table == u.process_map[p].iommu_table by {};
}

/// Never blocked inside `unmap_caller_4k`: the leaf step while pages remain, the flush steps once every page is cleared, and
/// the refund and exit steps once the flush is recorded, holding the caller and reading its table.
pub proof fn invariants_implies_unmap_caller_never_blocked(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), unmap_callers_hold(u), in_unmap_caller(u, c),
    ensures unmap_caller_next_pre(u, c),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_refund_step_pre);
    assert(u.cpu_array[c as int] == u.cpu_array[c as int]);
    assert(unmap_caller_holds(u, c));
    assert(table_op(u, c) && table_op_holds_locks(u, c) && table_op_shape(u, c) && table_op_vas(u, c));
    assert(u.thread_map.dom().contains(u.cpu_array[c as int].current_thread->Some_0));
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog->UnmapCaller4k_unmapped < prog->UnmapCaller4k_range.len {
        assert(table_mapping(u, c).dom().contains(prog->UnmapCaller4k_range.view()[prog->UnmapCaller4k_unmapped as int]));
    }
}
} // verus!
