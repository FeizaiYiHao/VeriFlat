use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_call_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_spec::ipc_entry_result_of_ret;

verus! {
/// The rejection of a reply that wakes the caller, decided from the state at entry: a cpu no longer Running or marked by a killer,
/// a killed running thread, no recorded caller, or a killed recorded caller.
#[verifier::opaque]
pub open spec fn ipc_reply_wake_entry_result(pre: KernelU, cpu_id: CpuId) -> Option<RetValueType> {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    if !(cpu.state is Running) || cpu.killed { Some(RetValueType::CpuIdle) }
    else if thread.killed { Some(RetValueType::ErrorThreadKilled) }
    else if thread.caller is None { Some(RetValueType::ErrorReplyOutOfPhase) }
    else if pre.thread_map.spec_index(thread.caller->Some_0).killed { Some(RetValueType::ErrorIpcPeerKilled) }
    else { None }
}

/// At entry the cpu runs a live thread that records an unlocked live caller of its container waiting for its reply; the cpu and the
/// thread are unlocked.
#[verifier::opaque]
pub open spec fn ipc_reply_wake_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thread->Some_0;
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& callee_thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(callee_thread.owning_container)
    &&& callee_thread.caller is Some
    &&& callee_thread.callee is None
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.killed
    &&& caller_thread.state is WAITING_REPLY
    &&& caller_thread.callee == Some(callee_thrd_ptr)
    &&& caller_thread.owning_container == callee_thread.owning_container
}

/// User-visible reply that wakes the caller: the running thread drops its recorded caller and keeps the cpu, and the caller is
/// scheduled on shard `cpu_id` of its container's scheduler with the reply result of `payload` for it (`ipc_reply_result`).
#[verifier::opaque]
pub open spec fn ipc_reply_wake_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, payload: IpcPayload) -> bool {
    let callee_thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let container = old_u.container_map.spec_index(caller_thread.owning_container);
    new_u == (KernelU {
        container_map: old_u.container_map.insert(caller_thread.owning_container, ContainerU {
            scheduler: container.scheduler.update(cpu_id as int, container.scheduler.spec_index(cpu_id as int).push(caller_thrd_ptr)), ..container
        }),
        thread_map: old_u.thread_map.insert(callee_thrd_ptr, ThreadU { caller: None, ..callee_thread }).insert(caller_thrd_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(ipc_reply_result(caller_thread.state, payload)), ..caller_thread
        }),
        ..old_u
    })
}

/// At entry the cpu runs a live thread that records the unlocked dangling thread of a killed caller waiting for its reply; the cpu
/// and the thread are unlocked.
#[verifier::opaque]
pub open spec fn ipc_reply_wake_take_over_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thread->Some_0;
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& callee_thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(callee_thread.owning_container)
    &&& callee_thread.caller is Some
    &&& callee_thread.callee is None
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.killed
    &&& caller_thread.state is DANGLING
    &&& caller_thread.callee == Some(callee_thrd_ptr)
}

/// A reply that wakes the caller is one wake step; a reply to the dangling thread of a killed caller takes the dangling thread over,
/// reclaims it and the killed callers it takes over one step per change within the running thread's container, and releases the cpu
/// and the running thread; a rejection stutters.
#[verifier::opaque]
pub open spec fn ipc_reply_wake_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, payload: IpcPayload, ret: RetValueType) -> bool {
    if ret is Success {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ipc_reply_wake_step_pre(pre, cpu_id)
        &&& ipc_reply_wake_step(pre, post, cpu_id, payload)
    } else if ret is ErrorIpcCallerKilled {
        let last = trace.len() - 1;
        &&& trace.len() >= 3
        &&& trace.spec_index(0).old_u == pre
        &&& ipc_reply_wake_take_over_step_pre(pre, cpu_id)
        &&& ipc_reply_dangling_caller_take_over_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < last
            ==> ipc_reply_dangling_caller_release_step_pre(trace.spec_index(j).old_u, cpu_id)
                && killed_thread_reclaim_within_container(trace.spec_index(j).old_u, trace.spec_index(j).new_u, cpu_id, trace.spec_index(j).old_u.thread_map.spec_index(trace.spec_index(j).old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).owning_container)
        &&& ipc_reply_dangling_caller_release_step_pre(trace.spec_index(last).old_u, cpu_id)
        &&& trace.spec_index(last).new_u == post
        &&& ipc_reply_dangling_caller_release_step(trace.spec_index(last).old_u, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The user-visible result and full trace, with the flush decisions supplied where needed.
pub open spec fn reply_syscall_spec(pre_u: KernelU, post_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, payload: IpcPayload,
    ret: RetValueType,
) -> bool {
    &&& ipc_reply_wake_syscall_trace(trace, pre_u,
        post_u, cpu_id, payload, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_reply_wake_entry_result(pre_u, cpu_id)
    &&& ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled
}

/// The trace and result together with the physical state facts at the syscall boundary.
pub open spec fn reply_syscall_post(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, payload: IpcPayload,
    ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    &&& reply_syscall_spec(pre_u, post_u, trace, cpu_id, payload, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
}
