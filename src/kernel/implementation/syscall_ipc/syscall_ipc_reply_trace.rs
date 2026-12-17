use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_reply_spec::*;

verus! {
/// The reply-wake rejection on the user projection of `krnl` is `ret` when `ret` follows the same checks on `krnl`.
pub(super) proof fn ipc_reply_wake_entry_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: Option<RetValueType>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(cpu.view().view().current_thrd->Some_0);
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret == Some(RetValueType::CpuIdle) }
            else if !krnl.thrd_mp.dom().contains(cpu.view().view().current_thrd->Some_0) { false }
            else if thread.being_killed() { ret == Some(RetValueType::ErrorThreadKilled) }
            else if thread.view().caller is None { ret == Some(RetValueType::ErrorReplyOutOfPhase) }
            else { ret == if krnl.thrd_mp.spec_index(thread.view().caller->Some_0).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) } else { None } }
        }),
    ensures ipc_reply_wake_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    reveal(ipc_reply_wake_entry_result); kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0;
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
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
        }),
        ({
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_prc == prc_ptr
            &&& krnl.ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& thread.view().syscall_progress.view() is None
            &&& thread.view().caller == Some(caller_ptr)
            &&& thread.view().callee is None
        }),
        !krnl.thrd_mp.spec_index(caller_ptr).being_killed(),
        krnl.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_ctn == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& ipc_reply_wake_step_pre(pre, cpu_id)
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre.cpu_arr[cpu_id as int].op is Trap
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& pre.thrd_mp[thrd_ptr].lock_state is Unlocked
            &&& pre.thrd_mp[thrd_ptr].caller == Some(caller_ptr)
            &&& pre.thrd_mp[caller_ptr].state is WAITING_REPLY
        }),
{ reveal(ipc_reply_wake_step_pre); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr); }

/// The cpu, running thread, and dangling caller on `krnl`, each unlocked or write-locked by `cpu_id`, give the pre of a reply that wakes
/// the caller and finds it dangling.
pub(super) proof fn ipc_reply_wake_take_over_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, held: bool)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        if held {
            &&& krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
            &&& krnl.cpu_op.view().view()[cpu_id as int] is InStep
            &&& krnl.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id)
            &&& krnl.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id)
        } else {
            &&& krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
            &&& krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() is None
            &&& krnl.thrd_mp.spec_index(caller_ptr).locking_thread() is None
        },
        !krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
        }),
        ({
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_prc == prc_ptr
            &&& krnl.ctn_mp.dom().contains(thread.view().owning_ctn)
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
            &&& ipc_reply_wake_take_over_step_pre(pre, cpu_id)
            &&& pre.cpu_arr[cpu_id as int].state is Running
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp[thrd_ptr].caller == Some(caller_ptr)
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& pre.thrd_mp[caller_ptr].state is DANGLING
        }),
{ reveal(ipc_reply_wake_take_over_step_pre); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr); }

/// Locking the cpu and the running thread, waking the live caller in state `caller_state` with the reply result of `payload` for it,
/// and releasing the cpu and the running thread is the step of a reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_step_from_u(
    pre_u: KernelU, held_u: KernelU, woken_u: KernelU, post_u: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    caller_state: ThreadState, payload: IpcPayload,
)
    requires
        callee_ptr != caller_ptr,
        pre_u.cpu_arr[cpu_id as int].current_thrd == Some(callee_ptr),
        pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked,
        pre_u.cpu_arr[cpu_id as int].op is Trap,
        pre_u.thrd_mp.dom().contains(callee_ptr),
        pre_u.thrd_mp[callee_ptr].lock_state is Unlocked,
        pre_u.thrd_mp[callee_ptr].caller == Some(caller_ptr),
        pre_u.thrd_mp[caller_ptr].state == caller_state,
        caller_state is WAITING_REPLY,
        held_u == (KernelU {
            cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre_u.cpu_arr[cpu_id as int] }),
            thrd_mp: pre_u.thrd_mp.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thrd_mp.spec_index(callee_ptr) }),
            ..pre_u
        }),
        ({
            let container = held_u.thrd_mp[caller_ptr].owning_ctn;
            woken_u == (KernelU {
                ctn_mp: held_u.ctn_mp.insert(container, ContainerU {
                    run_queues: held_u.ctn_mp[container].run_queues.update(cpu_id as int, held_u.ctn_mp[container].run_queues[cpu_id as int].push(caller_ptr)),
                    ..held_u.ctn_mp[container]
                }),
                thrd_mp: held_u.thrd_mp.insert(callee_ptr, ThreadU { caller: None, ..held_u.thrd_mp[callee_ptr] }).insert(caller_ptr, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(ipc_reply_result(caller_state, payload)), ..held_u.thrd_mp[caller_ptr]
                }),
                ..held_u
            })
        }),
        post_u == (KernelU {
            cpu_arr: woken_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..woken_u.cpu_arr[cpu_id as int] }),
            thrd_mp: woken_u.thrd_mp.insert(callee_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..woken_u.thrd_mp[callee_ptr] }),
            ..woken_u
        }),
    ensures
        pre_u != post_u,
        ipc_reply_wake_step(pre_u, post_u, cpu_id, payload),
{
    reveal(ipc_reply_wake_step);
    assert_seqs_equal!(post_u.cpu_arr, pre_u.cpu_arr);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(callee_ptr, ThreadU { caller: None, ..pre_u.thrd_mp[callee_ptr] }).insert(caller_ptr, ThreadU {
        state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(ipc_reply_result(caller_state, payload)), ..pre_u.thrd_mp[caller_ptr]
    }));
}

/// Locking the cpu and the running thread, then the dead caller, is the lock step of a reply to the dead caller.
pub(super) proof fn ipc_reply_dangling_caller_locked_step_from_u(
    pre_u: KernelU, held_u: KernelU, locked_u: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
)
    requires
        callee_ptr != caller_ptr,
        pre_u.cpu_arr[cpu_id as int].current_thrd == Some(callee_ptr),
        pre_u.thrd_mp[callee_ptr].caller == Some(caller_ptr),
        pre_u.thrd_mp.dom().contains(caller_ptr),
        pre_u.thrd_mp[caller_ptr].state is DANGLING,
        held_u == (KernelU {
            cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre_u.cpu_arr[cpu_id as int] }),
            thrd_mp: pre_u.thrd_mp.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thrd_mp.spec_index(callee_ptr) }),
            ..pre_u
        }),
        locked_u == (KernelU { thrd_mp: held_u.thrd_mp.insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..held_u.thrd_mp[caller_ptr] }), ..held_u }),
    ensures ipc_reply_dangling_caller_locked_step(pre_u, locked_u, cpu_id),
{
    reveal(ipc_reply_dangling_caller_locked_step);
    assert_maps_equal!(locked_u.thrd_mp, pre_u.thrd_mp.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thrd_mp.spec_index(callee_ptr) })
        .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thrd_mp.spec_index(caller_ptr) }));
}

/// Freeing the dead caller from `entry_u`, which is `old_u` or `old_u` with the cpu, the running thread, and the dead caller
/// write-locked by `cpu_id`, then releasing the cpu and the running thread, is the freed step of a reply to the dead caller.
pub(super) proof fn ipc_reply_dangling_caller_freed_step_from_u(
    old_u: KernelU, entry_u: KernelU, freed_u: KernelU, post_u: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
)
    requires
        callee_ptr != caller_ptr,
        old_u.cpu_arr[cpu_id as int].current_thrd == Some(callee_ptr),
        old_u.cpu_arr[cpu_id as int].state is Running,
        old_u.thrd_mp[callee_ptr].caller == Some(caller_ptr),
        entry_u == old_u || entry_u == (KernelU {
            cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_arr[cpu_id as int] }),
            thrd_mp: old_u.thrd_mp.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(callee_ptr) })
                .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(caller_ptr) }),
            ..old_u
        }),
        freed_u == kernel_u_dead_thread_freed(KernelU { thrd_mp: entry_u.thrd_mp.insert(callee_ptr, ThreadU { caller: None, ..entry_u.thrd_mp[callee_ptr] }), ..entry_u }, caller_ptr, None),
        post_u == (KernelU {
            cpu_arr: freed_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..freed_u.cpu_arr[cpu_id as int] }),
            thrd_mp: freed_u.thrd_mp.insert(callee_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..freed_u.thrd_mp[callee_ptr] }),
            ..freed_u
        }),
    ensures ipc_reply_dangling_caller_freed_step(old_u, post_u, cpu_id),
{
    reveal(ipc_reply_dangling_caller_freed_step);
    let cpu = old_u.cpu_arr[cpu_id as int];
    let cut = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(callee_ptr, ThreadU { caller: None, lock_state: LockStateU::Unlocked, ..old_u.thrd_mp.spec_index(callee_ptr) }),
        ..old_u
    };
    let freed = kernel_u_dead_thread_freed(cut, caller_ptr, None);
    assert_seqs_equal!(post_u.cpu_arr, freed.cpu_arr);
    assert_maps_equal!(post_u.thrd_mp, freed.thrd_mp);
    assert_maps_equal!(post_u.ctn_mp, freed.ctn_mp);
}

/// A reply that wakes the caller, rejected before any visible change, records no step.
pub(super) proof fn ipc_reply_wake_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, payload: IpcPayload, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success) && !(ret is ErrorIpcCallerKilled),
    ensures ipc_reply_wake_syscall_trace(trace, pre, pre, cpu_id, payload, ret),
{ reveal(ipc_reply_wake_syscall_trace); }

/// The one wake step recorded since `before` is the successful trace of a reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_trace_wake_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, payload: IpcPayload)
    requires
        steps.view() == record_u_change(before, pre, post),
        pre != post,
        ipc_reply_wake_step_pre(pre, cpu_id),
        ipc_reply_wake_step(pre, post, cpu_id, payload),
    ensures ipc_reply_wake_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, payload, RetValueType::Success),
{ reveal(ipc_reply_wake_syscall_trace); }

/// The steps recorded since `before` by a reply to the dead caller, the freed step after the lock step when the 4K cache was
/// drained first, are the ErrorIpcCallerKilled trace of a reply that wakes the caller.
pub(super) proof fn ipc_reply_wake_trace_from_dangling(trace: Seq<KernelStep>, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, payload: IpcPayload)
    requires
        trace.len() == before.len() + 1 || trace.len() == before.len() + 2,
        trace[before.len() as int].old_u == pre,
        trace.len() == before.len() + 2 ==> ipc_reply_dangling_caller_locked_step(pre, trace[before.len() as int].new_u, cpu_id),
        ipc_reply_wake_take_over_step_pre(pre, cpu_id),
        ipc_reply_wake_take_over_step_pre(trace.last().old_u, cpu_id),
        ipc_reply_dangling_caller_freed_step(trace.last().old_u, trace.last().new_u, cpu_id),
        trace.last().new_u == post,
    ensures ipc_reply_wake_syscall_trace(trace.subrange(before.len() as int, trace.len() as int), pre, post, cpu_id, payload, RetValueType::ErrorIpcCallerKilled),
{ reveal(ipc_reply_wake_syscall_trace); }
} // verus!
