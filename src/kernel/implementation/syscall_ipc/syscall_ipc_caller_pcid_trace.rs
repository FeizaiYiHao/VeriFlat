use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_trace::page_fault_caller_entry_result_from_k;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_caller_pcid_spec::*;

verus! {
/// The result of `caller_pcid` on the user projection of `krnl` is `pcid` when the entry checks pass on `krnl`, `caller_ptr` is the
/// running thread's recorded caller, owned by `caller_process`, and `pcid` is the PCID in that process's read-only data.
pub(super) proof fn caller_pcid_syscall_result_from_k(krnl: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, caller_process: RwLockProcessPtr, pcid: Pcid)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let caller = krnl.thrd_mp.spec_index(caller_ptr);
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& !krnl.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr)
            &&& krnl.thrd_mp.dom().contains(caller_ptr)
            &&& !caller.being_killed()
            &&& caller.view().state == (ThreadState::WAITING_REPLY { in_interrupt: true })
            &&& caller.view().owning_proc == caller_process
            &&& caller_process != krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc
            &&& krnl.prc_mp.dom().contains(caller_process)
            &&& krnl.prc_mp.spec_index(caller_process).view_rodata().view().pcid == pcid
        }),
    ensures caller_pcid_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id) == (RetValueType::SuccessUsize { value: pcid }),
{
    page_fault_caller_entry_result_from_k(krnl, cpu_id, None); kernel_cpu_projection_at(krnl, cpu_id);
    kernel_thread_projection_at(krnl, krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0); kernel_thread_projection_at(krnl, caller_ptr); kernel_process_projection_at(krnl, caller_process);
}
} // verus!
