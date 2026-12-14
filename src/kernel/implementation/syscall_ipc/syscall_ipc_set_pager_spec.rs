use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `set_pager` from the state at entry: a cpu no longer Running or marked by a killer, a killed running
/// thread, else Success.
pub open spec fn set_pager_syscall_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if pre.thrd_mp.spec_index(cpu.current_thrd->Some_0).being_killed { RetValueType::ErrorThreadKilled }
    else { RetValueType::Success }
}

/// At entry the cpu runs a live thread with no syscall in progress; the cpu and the thread are unlocked.
#[verifier::opaque]
pub open spec fn set_pager_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0).lock_state is Unlocked
}

/// User-visible step: the running thread names `pager_edp_idx` (a descriptor slot, or none) as its pager endpoint; nothing else
/// changes. Naming the slot it already names changes nothing.
#[verifier::opaque]
pub open spec fn set_pager_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pager_edp_idx: Option<EndpointIdx>) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { pager_edp_idx, ..old_u.thrd_mp.spec_index(thrd_ptr) }), ..old_u })
}

/// Success is the step, recorded unless the thread already named `pager_edp_idx`; a rejection stutters.
#[verifier::opaque]
pub open spec fn set_pager_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, pager_edp_idx: Option<EndpointIdx>, ret: RetValueType) -> bool {
    let thread = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    if ret is Success {
        &&& set_pager_step_pre(pre, cpu_id)
        &&& set_pager_step(pre, post, cpu_id, pager_edp_idx)
        &&& if thread.pager_edp_idx == pager_edp_idx { trace.len() == 0 } else { trace.len() == 1 && trace.spec_index(0).old_u == pre && trace.spec_index(0).new_u == post }
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result and the complete trace of `syscall_set_pager`.
pub open spec fn set_pager_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId,
    pager_endpoint: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    &&& ret == set_pager_syscall_result(pre, cpu_id)
    &&& set_pager_syscall_trace(trace, pre,
        post, cpu_id, pager_endpoint, ret)
}

/// What `syscall_set_pager` ensures: `set_pager_syscall_spec` on the projected states; unless it returns `CpuIdle`, the cpu is
/// Running at return.
pub open spec fn set_pager_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    pager_endpoint: Option<EndpointIdx>, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    &&& set_pager_syscall_spec(pre_u, post_u, trace, cpu_id, pager_endpoint, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
}
