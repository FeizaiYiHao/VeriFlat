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
} // verus!
