use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `set_pager` from the state at entry: a cpu no longer Running or marked by a killer, a killed running
/// thread, else Success.
pub open spec fn set_pager_syscall_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if pre.thread_map.spec_index(cpu.current_thread->Some_0).killed { RetValueType::ErrorThreadKilled }
    else { RetValueType::Success }
}

/// At entry the cpu runs a live thread with no syscall in progress; the cpu and the thread are unlocked.
#[verifier::opaque]
pub open spec fn set_pager_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& old_u.thread_map.spec_index(cpu.current_thread->Some_0).lock_state is Unlocked
}

/// User-visible step: the running thread names `pager_edp_idx` (a descriptor slot, or none) as its pager endpoint; nothing else
/// changes. Naming the slot it already names changes nothing.
#[verifier::opaque]
pub open spec fn set_pager_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pager_edp_idx: Option<EndpointIdx>) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    new_u == (KernelU { thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { pager_endpoint_index: pager_edp_idx, ..old_u.thread_map.spec_index(thrd_ptr) }), ..old_u })
}

/// Success is the step, recorded unless the thread already named `pager_edp_idx`; a rejection stutters.
#[verifier::opaque]
pub open spec fn set_pager_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, pager_edp_idx: Option<EndpointIdx>, ret: RetValueType) -> bool {
    let thread = pre.thread_map.spec_index(pre.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    if ret is Success {
        &&& set_pager_step_pre(pre, cpu_id)
        &&& set_pager_step(pre, post, cpu_id, pager_edp_idx)
        &&& if thread.pager_endpoint_index == pager_edp_idx { trace.len() == 0 } else { trace.len() == 1 && trace.spec_index(0).old_u == pre && trace.spec_index(0).new_u == post }
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The user-visible result and full trace, with the flush decisions supplied where needed.
pub open spec fn set_pager_syscall_spec(pre_u: KernelU, post_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId,
    pager_endpoint: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    &&& ret == set_pager_syscall_result(pre_u, cpu_id)
    &&& set_pager_syscall_trace(trace, pre_u,
        post_u, cpu_id, pager_endpoint, ret)
}

/// The trace and result together with the physical state facts at the syscall boundary.
pub open spec fn set_pager_syscall_post(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    pager_endpoint: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    &&& set_pager_syscall_spec(pre_u, post_u, trace, cpu_id, pager_endpoint, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
}
