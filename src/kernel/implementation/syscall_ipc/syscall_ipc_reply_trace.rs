use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_reply_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_call_trace::reclaim_steps_keep_running_thread_implies_dangling_held_reclaim_steps;
#[cfg(verus_keep_ghost)]
use crate::reclaim_killed_thread_chain_trace::killed_thread_reclaim_partial_trace;

verus! {
/// The reply-wake rejection on the user projection of `krnl` is `ret` when `ret` follows the same checks on `krnl`.
pub(super) proof fn ipc_reply_wake_entry_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: Option<RetValueType>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(cpu.view().view().current_thread->Some_0);
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret == Some(RetValueType::CpuIdle) }
            else if !krnl.thrd_mp.dom().contains(cpu.view().view().current_thread->Some_0) { false }
            else if thread.being_killed() { ret == Some(RetValueType::ErrorThreadKilled) }
            else if thread.view().caller is None { ret == Some(RetValueType::ErrorReplyOutOfPhase) }
            else { ret == if krnl.thrd_mp.spec_index(thread.view().caller->Some_0).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) } else { None } }
        }),
    ensures ipc_reply_wake_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    reveal(ipc_reply_wake_entry_result); kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0;
    if krnl.thrd_mp.dom().contains(thrd_ptr) {
        kernel_thread_projection_at(krnl, thrd_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr);
        if krnl.thrd_mp.spec_index(thrd_ptr).view().caller is Some { kernel_thread_projection_at(krnl, krnl.thrd_mp.spec_index(thrd_ptr).view().caller->Some_0); }
    }
}

/// The unlocked cpu, running thread, and live reply-waiting caller on `krnl` give the pre of a reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        !krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
        krnl.cpu_op.view().view()[cpu_id as int] is Trap,
        krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        krnl.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.state is Running
            &&& cpu.current_process == Some(prc_ptr)
            &&& cpu.current_thread == Some(thrd_ptr)
        }),
        ({
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_proc == prc_ptr
            &&& krnl.ctn_mp.dom().contains(thread.view().owning_container)
            &&& thread.view().syscall_progress.view() is None
            &&& thread.view().caller == Some(caller_ptr)
            &&& thread.view().callee is None
        }),
        !krnl.thrd_mp.spec_index(caller_ptr).being_killed(),
        krnl.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_container == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container,
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& ipc_reply_wake_step_pre(pre, cpu_id)
            &&& pre.cpu_array[cpu_id as int].current_thread == Some(thrd_ptr)
            &&& pre.cpu_array[cpu_id as int].lock_state is Unlocked
            &&& pre.cpu_array[cpu_id as int].op is Trap
            &&& pre.thread_map.dom().contains(thrd_ptr)
            &&& pre.thread_map[thrd_ptr].lock_state is Unlocked
            &&& pre.thread_map[thrd_ptr].caller == Some(caller_ptr)
            &&& pre.thread_map[caller_ptr].state is WAITING_REPLY
        }),
{ reveal(ipc_reply_wake_step_pre); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr); }

/// The unlocked cpu, running thread, and dangling caller on `krnl` give the pre of a reply that wakes the caller and finds it dangling.
pub(super) proof fn ipc_reply_wake_dangling_caller_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        !krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
        krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        krnl.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.state is Running
            &&& cpu.current_process == Some(prc_ptr)
            &&& cpu.current_thread == Some(thrd_ptr)
        }),
        ({
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_proc == prc_ptr
            &&& krnl.ctn_mp.dom().contains(thread.view().owning_container)
            &&& thread.view().syscall_progress.view() is None
            &&& thread.view().caller == Some(caller_ptr)
            &&& thread.view().callee is None
        }),
        !krnl.thrd_mp.spec_index(caller_ptr).being_killed(),
        krnl.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& ipc_reply_wake_dangling_caller_step_pre(pre, cpu_id)
            &&& pre.cpu_array[cpu_id as int].current_thread == Some(thrd_ptr)
            &&& pre.thread_map[thrd_ptr].caller == Some(caller_ptr)
            &&& pre.thread_map[caller_ptr].state is DANGLING
        }),
{ reveal(ipc_reply_wake_dangling_caller_step_pre); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr); }

/// Locking the cpu and the running thread, waking the live caller in state `caller_state` with the reply result of `payload` for it,
/// and releasing the cpu and the running thread is the step of a reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_step_from_u(
    pre_u: KernelU, held_u: KernelU, woken_u: KernelU, post_u: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    caller_state: ThreadState, payload: IPCPayLoad,
)
    requires
        callee_ptr != caller_ptr,
        pre_u.cpu_array[cpu_id as int].current_thread == Some(callee_ptr),
        pre_u.cpu_array[cpu_id as int].lock_state is Unlocked,
        pre_u.cpu_array[cpu_id as int].op is Trap,
        pre_u.thread_map.dom().contains(callee_ptr),
        pre_u.thread_map[callee_ptr].lock_state is Unlocked,
        pre_u.thread_map[callee_ptr].caller == Some(caller_ptr),
        pre_u.thread_map[caller_ptr].state == caller_state,
        caller_state is WAITING_REPLY,
        held_u == (KernelU {
            cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre_u.cpu_array[cpu_id as int] }),
            thread_map: pre_u.thread_map.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thread_map.spec_index(callee_ptr) }),
            ..pre_u
        }),
        ({
            let container = held_u.thread_map[caller_ptr].owning_container;
            woken_u == (KernelU {
                container_map: held_u.container_map.insert(container, ContainerU {
                    scheduler: held_u.container_map[container].scheduler.update(cpu_id as int, held_u.container_map[container].scheduler[cpu_id as int].push(caller_ptr)),
                    ..held_u.container_map[container]
                }),
                thread_map: held_u.thread_map.insert(callee_ptr, ThreadU { caller: None, ..held_u.thread_map[callee_ptr] }).insert(caller_ptr, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(ipc_reply_result(caller_state, payload)), ..held_u.thread_map[caller_ptr]
                }),
                ..held_u
            })
        }),
        post_u == (KernelU {
            cpu_array: woken_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..woken_u.cpu_array[cpu_id as int] }),
            thread_map: woken_u.thread_map.insert(callee_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..woken_u.thread_map[callee_ptr] }),
            ..woken_u
        }),
    ensures
        pre_u != post_u,
        ipc_reply_wake_step(pre_u, post_u, cpu_id, payload),
{
    reveal(ipc_reply_wake_step);
    assert_seqs_equal!(post_u.cpu_array, pre_u.cpu_array);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(callee_ptr, ThreadU { caller: None, ..pre_u.thread_map[callee_ptr] }).insert(caller_ptr, ThreadU {
        state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(ipc_reply_result(caller_state, payload)), ..pre_u.thread_map[caller_ptr]
    }));
}

/// Locking the cpu and the running thread, then taking the dangling caller over and recording the reply to it in the running thread's
/// progress, is the taken-over step of a reply to the dangling caller.
pub(super) proof fn ipc_reply_wake_dangling_caller_taken_over_step_from_u(
    pre_u: KernelU, held_u: KernelU, taken_u: KernelU, post_u: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
)
    requires
        callee_ptr != caller_ptr,
        pre_u.cpu_array[cpu_id as int].current_thread == Some(callee_ptr),
        pre_u.thread_map[callee_ptr].caller == Some(caller_ptr),
        pre_u.thread_map[caller_ptr].state is DANGLING,
        held_u == (KernelU {
            cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre_u.cpu_array[cpu_id as int] }),
            thread_map: pre_u.thread_map.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thread_map.spec_index(callee_ptr) }),
            ..pre_u
        }),
        taken_u == (KernelU {
            thread_map: held_u.thread_map.insert(callee_ptr, ThreadU { caller: None, ..held_u.thread_map[callee_ptr] }).insert(caller_ptr,
                ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..held_u.thread_map[caller_ptr] }),
            ..held_u
        }),
        taken_u.thread_map.dom().contains(callee_ptr),
        post_u == (KernelU {
            thread_map: taken_u.thread_map.insert(callee_ptr, ThreadU { syscall_progress: Some(SyscallProgress::ReplyDangling { caller: caller_ptr }), ..taken_u.thread_map[callee_ptr] }),
            ..taken_u
        }),
    ensures
        pre_u != post_u,
        ipc_reply_dangling_caller_taken_over_step(pre_u, post_u, cpu_id),
{
    reveal(ipc_reply_dangling_caller_taken_over_step);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(callee_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, caller: None, syscall_progress: Some(SyscallProgress::ReplyDangling { caller: caller_ptr }), ..pre_u.thread_map[callee_ptr]
    }).insert(caller_ptr, ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thread_map[caller_ptr] }));
}

/// A reply that wakes the caller, rejected before any visible change, records no step.
pub(super) proof fn ipc_reply_wake_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, payload: IPCPayLoad, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success) && !(ret is ErrorIpcCallerKilled),
    ensures ipc_reply_wake_syscall_trace(trace, pre, pre, cpu_id, payload, ret),
{ reveal(ipc_reply_wake_syscall_trace); }

/// The one wake step recorded since `before` is the successful trace of a reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_trace_wake_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, payload: IPCPayLoad)
    requires
        steps.view() == record_user_view_change(before, pre, post),
        pre != post,
        ipc_reply_wake_step_pre(pre, cpu_id),
        ipc_reply_wake_step(pre, post, cpu_id, payload),
    ensures ipc_reply_wake_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, payload, RetValueType::Success),
{ reveal(ipc_reply_wake_syscall_trace); }

/// The ensures of a reply to a dangling caller that holds no endpoint, recorded since `before`, are the ErrorIpcCallerKilled trace of a
/// reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_trace_from_dangling(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, payload: IPCPayLoad, entry_k: KernelK, processes: Set<RwLockProcessPtr>,
    containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr, thrd_ptr: RwLockThreadPtr,
)
    requires
        ({
            let n = before.len() as int;
            let trace = steps.view();
            let last = trace.len() - 1;
            &&& trace.len() >= n + 3
            &&& trace[n].old_u == pre
            &&& ipc_reply_wake_dangling_caller_step_pre(trace[n].old_u, cpu_id)
            &&& ipc_reply_dangling_caller_taken_over_step(trace[n].old_u, trace[n].new_u, cpu_id)
            &&& killed_thread_reclaim_partial_trace(trace.drop_last(), n + 1, kernel_k_to_kernel_u(entry_k), cpu_id, processes, containers, container)
            &&& ipc_reply_dangling_caller_held_step_pre(kernel_k_to_kernel_u(entry_k), cpu_id)
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& entry_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr) && entry_k.thrd_mp.dom().contains(thrd_ptr)
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().owning_container == container
            &&& ipc_reply_dangling_caller_held_step_pre(trace[last].old_u, cpu_id)
            &&& ipc_reply_dangling_caller_released_step(trace[last].old_u, trace[last].new_u, cpu_id)
            &&& trace[last].new_u == post
        }),
    ensures ipc_reply_wake_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, payload, RetValueType::ErrorIpcCallerKilled),
{
    let d = steps.view().drop_last();
    assert_seqs_equal!(steps.view(), d.push(steps.view().last()));
    kernel_cpu_projection_at(&entry_k, cpu_id); kernel_thread_projection_at(&entry_k, thrd_ptr);
    reclaim_steps_keep_running_thread_implies_dangling_held_reclaim_steps(d, before.len() + 1int, kernel_k_to_kernel_u(entry_k), cpu_id, processes, containers, container);
    reveal(ipc_reply_wake_syscall_trace);
}
} // verus!
