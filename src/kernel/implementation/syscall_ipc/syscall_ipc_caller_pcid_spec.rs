use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;

verus! {
/// The result of `caller_pcid` from the state at entry: a rejection of `page_fault_caller_entry_result`, else the PCID of the process
/// of the running thread's recorded caller, which no other live process of the container holds.
pub open spec fn caller_pcid_syscall_result(pre: KernelU, cpu_id: CpuId) -> RetValueType {
    let thread = pre.thread_map.spec_index(pre.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    match page_fault_caller_entry_result(pre, cpu_id) {
        Some(ret) => ret,
        None => RetValueType::SuccessUsize { value: pre.process_map.spec_index(pre.thread_map.spec_index(thread.caller->Some_0).owning_proc).pcid },
    }
}
} // verus!
