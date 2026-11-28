use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_ipc_fault_endpoint_spec::*;

verus! {
/// The result of `set_fault_endpoint` on the user projection of `krnl` is `ret` when `ret` follows the same checks on `krnl`.
pub(super) proof fn set_fault_endpoint_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: RetValueType)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret is CpuIdle }
            else if !krnl.thrd_mp.dom().contains(thrd_ptr) { false }
            else if krnl.thrd_mp.spec_index(thrd_ptr).being_killed() { ret is ErrorThreadKilled }
            else { ret is Success }
        }),
    ensures set_fault_endpoint_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0;
    if krnl.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(krnl, thrd_ptr); }
}

/// The unlocked cpu and running thread on `krnl` give the pre of `set_fault_endpoint`.
pub(super) proof fn set_fault_endpoint_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        !krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
        krnl.cpu_op.view().view()[cpu_id as int] is Trap,
        krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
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
            &&& thread.view().syscall_progress.view() is None
        }),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& set_fault_endpoint_step_pre(pre, cpu_id)
            &&& pre.cpu_array[cpu_id as int].current_thread == Some(thrd_ptr)
            &&& pre.cpu_array[cpu_id as int].lock_state is Unlocked
            &&& pre.cpu_array[cpu_id as int].op is Trap
            &&& pre.thread_map.dom().contains(thrd_ptr)
            &&& pre.thread_map[thrd_ptr].lock_state is Unlocked
        }),
{ reveal(set_fault_endpoint_step_pre); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); }

/// Locking the cpu and the running thread, setting the thread's fault endpoint, and releasing both is the step of `set_fault_endpoint`.
pub(super) proof fn set_fault_endpoint_step_from_u(
    pre_u: KernelU, held_u: KernelU, set_u: KernelU, post_u: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, fault_endpoint: Option<EndpointIdx>,
)
    requires
        pre_u.cpu_array[cpu_id as int].current_thread == Some(thrd_ptr),
        pre_u.cpu_array[cpu_id as int].lock_state is Unlocked,
        pre_u.cpu_array[cpu_id as int].op is Trap,
        pre_u.thread_map.dom().contains(thrd_ptr),
        pre_u.thread_map[thrd_ptr].lock_state is Unlocked,
        held_u == (KernelU {
            cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre_u.cpu_array[cpu_id as int] }),
            thread_map: pre_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre_u.thread_map.spec_index(thrd_ptr) }),
            ..pre_u
        }),
        set_u == (KernelU { thread_map: held_u.thread_map.insert(thrd_ptr, ThreadU { fault_endpoint_index: fault_endpoint, ..held_u.thread_map[thrd_ptr] }), ..held_u }),
        post_u == (KernelU {
            cpu_array: set_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..set_u.cpu_array[cpu_id as int] }),
            thread_map: set_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..set_u.thread_map[thrd_ptr] }),
            ..set_u
        }),
    ensures set_fault_endpoint_step(pre_u, post_u, cpu_id, fault_endpoint),
{
    reveal(set_fault_endpoint_step);
    assert_seqs_equal!(post_u.cpu_array, pre_u.cpu_array);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(thrd_ptr, ThreadU { fault_endpoint_index: fault_endpoint, ..pre_u.thread_map[thrd_ptr] }));
}

/// A rejected `set_fault_endpoint` records no step.
pub(super) proof fn set_fault_endpoint_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, fault_endpoint: Option<EndpointIdx>, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success),
    ensures set_fault_endpoint_syscall_trace(trace, pre, pre, cpu_id, fault_endpoint, ret),
{ reveal(set_fault_endpoint_syscall_trace); }

/// The change recorded since `before` is the successful trace of `set_fault_endpoint`: one step, or none when the thread already named
/// `fault_endpoint`.
pub(super) proof fn set_fault_endpoint_trace_set_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, fault_endpoint: Option<EndpointIdx>)
    requires
        steps.view() == record_user_view_change(before, pre, post),
        pre.thread_map.dom().contains(pre.cpu_array[cpu_id as int].current_thread->Some_0),
        set_fault_endpoint_step_pre(pre, cpu_id),
        set_fault_endpoint_step(pre, post, cpu_id, fault_endpoint),
    ensures set_fault_endpoint_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, fault_endpoint, RetValueType::Success),
{
    reveal(set_fault_endpoint_syscall_trace); reveal(set_fault_endpoint_step);
    let thrd_ptr = pre.cpu_array[cpu_id as int].current_thread->Some_0;
    if pre.thread_map[thrd_ptr].fault_endpoint_index == fault_endpoint { assert_maps_equal!(post.thread_map, pre.thread_map); }
}
} // verus!
