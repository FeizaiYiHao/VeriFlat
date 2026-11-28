use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `set_fault_endpoint` from the state at entry: a cpu no longer Running or marked by a killer, a killed running
/// thread, else Success.
pub open spec fn set_fault_endpoint_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_array[cpu_id as int];
    if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if pre.thread_map[cpu.current_thread->Some_0].killed { RetValueType::ErrorThreadKilled }
    else { RetValueType::Success }
}

/// At entry the cpu runs a live thread with no syscall in progress; the cpu and the thread are unlocked.
#[verifier::opaque]
pub open spec fn set_fault_endpoint_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array[cpu_id as int];
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& old_u.thread_map[cpu.current_thread->Some_0].lock_state is Unlocked
}

/// User-visible step: the running thread names `fault_endpoint` (a descriptor slot, or none) as its fault endpoint; nothing else
/// changes. Naming the slot it already names changes nothing.
#[verifier::opaque]
pub open spec fn set_fault_endpoint_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, fault_endpoint: Option<EndpointIdx>) -> bool {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    new_u == (KernelU { thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { fault_endpoint_index: fault_endpoint, ..old_u.thread_map[thrd_ptr] }), ..old_u })
}

/// Success is the step, recorded unless the thread already named `fault_endpoint`; a rejection stutters.
#[verifier::opaque]
pub open spec fn set_fault_endpoint_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, fault_endpoint: Option<EndpointIdx>, ret: RetValueType) -> bool {
    let thread = pre.thread_map[pre.cpu_array[cpu_id as int].current_thread->Some_0];
    if ret is Success {
        &&& set_fault_endpoint_step_pre(pre, cpu_id)
        &&& set_fault_endpoint_step(pre, post, cpu_id, fault_endpoint)
        &&& if thread.fault_endpoint_index == fault_endpoint { trace.len() == 0 } else { trace.len() == 1 && trace[0].old_u == pre && trace[0].new_u == post }
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}
} // verus!
