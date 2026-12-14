use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;

verus! {
/// The pager endpoint slot of the thread running on `cpu_id`.
pub open spec fn page_fault_pager_endpoint_index(pre: KernelK, cpu_id: CpuId) -> EndpointIdx {
    pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().pager_edp_idx->Some_0
}

/// The rejection of a page-fault call decided from the state at entry: a cpu no longer Running or marked by a killer, a killed running
/// thread, no pager endpoint; otherwise the rejection of a call on the pager endpoint slot (an empty descriptor, a queue to block on,
/// a killed queue head).
#[verifier::opaque]
pub open spec fn page_fault_entry_result(pre: KernelU, cpu_id: CpuId) -> Option<RetValueType> {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { Some(RetValueType::CpuIdle) }
    else if thread.being_killed { Some(RetValueType::ErrorThreadKilled) }
    else if thread.pager_edp_idx is None { Some(RetValueType::ErrorNoPager) }
    else { ipc_entry_result(pre, cpu_id, thread.pager_edp_idx->Some_0, ThreadState::CALLING { in_interrupt: true }, true) }
}

/// A page-fault call stutters when it is rejected before the pager endpoint is reached; otherwise it is the call of its `PageFault`
/// payload in the CALLING state marked `in_interrupt` on the pager endpoint slot.
#[verifier::opaque]
pub open spec fn page_fault_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, error_code: u32, addr: VAddr, rip: VAddr, flushed_default_pcid: bool,
    flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    if !(cpu.state is Running) || cpu.being_killed || thread.being_killed || thread.pager_edp_idx is None {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        ipc_call_syscall_trace(trace, pre, post, cpu_id, thread.pager_edp_idx->Some_0, true, IpcPayload::PageFault { error_code, addr, rip }, flushed_default_pcid,
            flushed_pcid, ret)
    }
}

/// The rejection of an operation of the running thread on its recorded caller, decided under the cpu, thread and caller locks in this
/// order: a cpu no longer Running or marked by a killer, a killed running thread, no recorded caller, a caller marked by a killer, the
/// dangling thread of a killed caller, a caller not blocked by the page-fault entry, and a caller of the running thread's own process.
/// No recorded caller and a caller not blocked by the page-fault entry both give `ErrorNoPageFaultCaller`.
#[verifier::opaque]
pub open spec fn page_fault_caller_entry_result(pre: KernelU, cpu_id: CpuId) -> Option<RetValueType> {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let caller_thread = pre.thrd_mp.spec_index(thread.caller->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { Some(RetValueType::CpuIdle) }
    else if thread.being_killed { Some(RetValueType::ErrorThreadKilled) }
    else if thread.caller is None { Some(RetValueType::ErrorNoPageFaultCaller) }
    else if caller_thread.being_killed { Some(RetValueType::ErrorIpcPeerKilled) }
    else if caller_thread.state is DANGLING { Some(RetValueType::ErrorIpcCallerKilled) }
    else if caller_thread.state != (ThreadState::WAITING_REPLY { in_interrupt: true }) { Some(RetValueType::ErrorNoPageFaultCaller) }
    else if caller_thread.owning_prc == thread.owning_prc { Some(RetValueType::ErrorIpcSameProcess) }
    else { None }
}

/// At entry the cpu runs a live thread with no syscall in progress whose recorded caller is a live thread of the same container in
/// another process, blocked by the page-fault entry and waiting for this thread's reply; both processes have page tables.
pub open spec fn page_fault_caller_at_entry(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = u.thrd_mp.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    let caller_thread = u.thrd_mp.spec_index(caller_thrd_ptr);
    &&& cpu_runs_live_thread_at_entry(u, cpu_id)
    &&& u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& thread.caller is Some
    &&& caller_thrd_ptr != thrd_ptr
    &&& u.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& !caller_thread.being_killed
    &&& caller_thread.state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    &&& caller_thread.callee == Some(thrd_ptr)
    &&& caller_thread.owning_ctn == thread.owning_ctn
    &&& caller_thread.owning_prc != thread.owning_prc
    &&& u.prc_mp.dom().contains(caller_thread.owning_prc)
    &&& u.prc_mp.spec_index(thread.owning_prc).pt is Some
    &&& u.prc_mp.spec_index(caller_thread.owning_prc).pt is Some
}

/// The result and the complete trace of `syscall_page_fault`, given the PCID flushes that the entry state decides.
pub open spec fn page_fault_syscall_spec(
    pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, error_code: u32, addr: VAddr, rip: VAddr,
    flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    &&& page_fault_syscall_trace(trace, pre, post, cpu_id, error_code, addr, rip, flushed_default_pcid, flushed_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == page_fault_entry_result(pre, cpu_id)
    &&& ret is CpuIdle || ret is SuccessThreeUsize || ret is ErrorThreadKilled || ret is ErrorNoPager || ret is ErrorInvalidEndpoint
        || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers
}

/// What `syscall_page_fault` ensures: `page_fault_syscall_spec` on the projected states with the PCID flushes that the entry
/// state decides; unless it returns `CpuIdle`, the cpu is Running at return.
pub open spec fn page_fault_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, error_code: u32, addr: VAddr, rip: VAddr, ret: RetValueType) -> bool {
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    let pager_edp_idx = page_fault_pager_endpoint_index(*pre, cpu_id);
    let flushed_pcid = context_switch_flushed_pcid(*pre, cpu_id, ipc_queue_head(*pre, cpu_id, pager_edp_idx));
    &&& page_fault_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, error_code, addr, rip,
        flushed_default_pcid, flushed_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
} // verus!
