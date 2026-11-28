use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;

verus! {
/// The fault endpoint slot of the thread running on `cpu_id`.
pub open spec fn page_fault_endpoint_index(pre: KernelK, cpu_id: CpuId) -> EndpointIdx {
    pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().fault_endpoint_index->Some_0
}

/// The rejection of a page-fault call decided from the state at entry: a cpu no longer Running or marked by a killer, a killed running
/// thread, no fault endpoint; otherwise the rejection of a call on the fault endpoint slot (an empty descriptor, a queue to block on,
/// a killed queue head).
#[verifier::opaque]
pub open spec fn page_fault_entry_result(pre: KernelU, cpu_id: CpuId) -> Option<RetValueType> {
    let cpu = pre.cpu_array[cpu_id as int];
    let thread = pre.thread_map[cpu.current_thread->Some_0];
    if !(cpu.state is Running) || cpu.killed { Some(RetValueType::CpuIdle) }
    else if thread.killed { Some(RetValueType::ErrorThreadKilled) }
    else if thread.fault_endpoint_index is None { Some(RetValueType::ErrorNoFaultEndpoint) }
    else { ipc_entry_result(pre, cpu_id, thread.fault_endpoint_index->Some_0, ThreadState::CALLING { in_interrupt: true }, true) }
}

/// A page-fault call stutters when it is rejected before the fault endpoint is reached; otherwise it is the call of its `PageFault`
/// payload in the CALLING state marked `in_interrupt` on the fault endpoint slot.
#[verifier::opaque]
pub open spec fn page_fault_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, error_code: u32, addr: VAddr, rip: VAddr, flushed_default_pcid: bool,
    flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    let cpu = pre.cpu_array[cpu_id as int];
    let thread = pre.thread_map[cpu.current_thread->Some_0];
    if !(cpu.state is Running) || cpu.killed || thread.killed || thread.fault_endpoint_index is None {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        ipc_call_syscall_trace(trace, pre, post, cpu_id, thread.fault_endpoint_index->Some_0, true, IPCPayLoad::PageFault { error_code, addr, rip }, flushed_default_pcid,
            flushed_pcid, ret)
    }
}
} // verus!
