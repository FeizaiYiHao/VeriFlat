use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;

verus! {
/// The result of `caller_pcid` from the state at entry: a rejection of `page_fault_caller_entry_result`, else the PCID of the process
/// of the running thread's recorded caller.
pub open spec fn caller_pcid_syscall_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let thread = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    match page_fault_caller_entry_result(pre, cpu_id) {
        Some(ret) => ret,
        None => RetValueType::SuccessUsize { value: pre.prc_mp.spec_index(pre.thrd_mp.spec_index(thread.caller->Some_0).owning_prc).pcid },
    }
}

/// The result of `syscall_caller_pcid`; the call records no step and changes nothing.
pub open spec fn caller_pcid_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, ret: RetValueType) -> bool {
    &&& trace.len() == 0
    &&& post == pre
    &&& ret == caller_pcid_syscall_result(pre, cpu_id)
}

/// What `syscall_caller_pcid` ensures: `caller_pcid_syscall_spec` on the projected states; unless it returns `CpuIdle`, the cpu
/// is Running at return.
pub open spec fn caller_pcid_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, ret: RetValueType) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    &&& caller_pcid_syscall_spec(pre_u, post_u, trace, cpu_id, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
}
