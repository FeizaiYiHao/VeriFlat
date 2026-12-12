use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_page_fault_spec::*;

verus! {
/// The page-fault rejection on the user projection of `krnl` is `ret` when `ret` follows the same checks on `krnl`, the last being the
/// call entry result on the pager endpoint slot.
pub(super) proof fn page_fault_entry_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: Option<RetValueType>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret == Some(RetValueType::CpuIdle) }
            else if !krnl.thrd_mp.dom().contains(thrd_ptr) { false }
            else if thread.being_killed() { ret == Some(RetValueType::ErrorThreadKilled) }
            else if thread.view().pager_endpoint_index is None { ret == Some(RetValueType::ErrorNoPager) }
            else { ret == ipc_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id, thread.view().pager_endpoint_index->Some_0, ThreadState::CALLING { in_interrupt: true }, true) }
        }),
    ensures page_fault_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    reveal(page_fault_entry_result); kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0;
    if krnl.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(krnl, thrd_ptr); }
}

/// A page-fault call rejected before any endpoint is locked records no step: the cpu is no longer Running or is marked, the running
/// thread is marked, it has no pager endpoint, or its pager endpoint slot holds no descriptor.
pub(super) proof fn page_fault_trace_stutter(
    trace: Seq<KernelStep>, pre_k: KernelK, cpu_id: CpuId, error_code: u32, addr: VAddr, rip: VAddr, flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
)
    requires
        trace.len() == 0,
        pre_k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = pre_k.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let thread = pre_k.thrd_mp.spec_index(thrd_ptr);
            let live = cpu.view().view().state is Running && !cpu.being_killed() && pre_k.thrd_mp.dom().contains(thrd_ptr);
            ||| ret is CpuIdle && (!(cpu.view().view().state is Running) || cpu.being_killed())
            ||| ret is ErrorThreadKilled && live && thread.being_killed()
            ||| ret is ErrorNoPager && live && !thread.being_killed() && thread.view().pager_endpoint_index is None
            ||| ret is ErrorInvalidEndpoint && live && !thread.being_killed() && thread.view().pager_endpoint_index is Some
                && thread.view().endpoint_descriptors.view()[thread.view().pager_endpoint_index->Some_0 as int] is None
        }),
    ensures page_fault_syscall_trace(trace, kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(pre_k), cpu_id, error_code, addr, rip, flushed_default_pcid, flushed_pcid, ret),
{
    reveal(page_fault_syscall_trace); reveal(ipc_call_syscall_trace); kernel_cpu_projection_at(&pre_k, cpu_id);
    let thrd_ptr = pre_k.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0;
    if pre_k.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(&pre_k, thrd_ptr); }
}

/// The call trace on the running thread's pager endpoint slot `edp_idx`, for its `PageFault` payload in the CALLING state marked
/// `in_interrupt`, is the page-fault trace.
pub(super) proof fn ipc_call_trace_implies_page_fault_trace(
    trace: Seq<KernelStep>, pre_k: KernelK, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, error_code: u32, addr: VAddr, rip: VAddr, flushed_default_pcid: bool,
    flushed_pcid: Option<Pcid>, ret: RetValueType,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = pre_k.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& pre_k.thrd_mp.dom().contains(thrd_ptr)
            &&& !pre_k.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& pre_k.thrd_mp.spec_index(thrd_ptr).view().pager_endpoint_index == Some(edp_idx)
        }),
        ipc_call_syscall_trace(trace, kernel_k_to_kernel_u(pre_k), post, cpu_id, edp_idx, true, IpcPayload::PageFault { error_code, addr, rip }, flushed_default_pcid, flushed_pcid, ret),
    ensures page_fault_syscall_trace(trace, kernel_k_to_kernel_u(pre_k), post, cpu_id, error_code, addr, rip, flushed_default_pcid, flushed_pcid, ret),
{
    reveal(page_fault_syscall_trace); kernel_cpu_projection_at(&pre_k, cpu_id);
    kernel_thread_projection_at(&pre_k, pre_k.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0);
}

/// The rejection of an operation of the running thread on its recorded caller on the user projection of `krnl` is `ret` when `ret`
/// follows the same checks on `krnl`.
pub(super) proof fn page_fault_caller_entry_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: Option<RetValueType>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let caller = krnl.thrd_mp.spec_index(thread.view().caller->Some_0);
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret == Some(RetValueType::CpuIdle) }
            else if !krnl.thrd_mp.dom().contains(thrd_ptr) { false }
            else if thread.being_killed() { ret == Some(RetValueType::ErrorThreadKilled) }
            else if thread.view().caller is None { ret == Some(RetValueType::ErrorNoPageFaultCaller) }
            else if caller.being_killed() { ret == Some(RetValueType::ErrorIpcPeerKilled) }
            else if caller.view().state is DANGLING { ret == Some(RetValueType::ErrorIpcCallerKilled) }
            else if caller.view().state != (ThreadState::WAITING_REPLY { in_interrupt: true }) { ret == Some(RetValueType::ErrorNoPageFaultCaller) }
            else if caller.view().owning_proc == thread.view().owning_proc { ret == Some(RetValueType::ErrorIpcSameProcess) }
            else { ret is None }
        }),
    ensures page_fault_caller_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    reveal(page_fault_caller_entry_result); kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0;
    if krnl.thrd_mp.dom().contains(thrd_ptr) {
        kernel_thread_projection_at(krnl, thrd_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr);
        if krnl.thrd_mp.spec_index(thrd_ptr).view().caller is Some { kernel_thread_projection_at(krnl, krnl.thrd_mp.spec_index(thrd_ptr).view().caller->Some_0); }
    }
}
} // verus!
