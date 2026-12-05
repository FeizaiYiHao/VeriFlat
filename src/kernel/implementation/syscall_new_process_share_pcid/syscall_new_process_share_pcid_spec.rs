use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

#[cfg(verus_keep_ghost)]
pub use super::super::syscall_new_process::syscall_new_process_spec::{
    new_process_publish_step_pre as new_process_share_pcid_publish_step_pre, new_process_publish_step as new_process_share_pcid_publish_step,
    new_process_finish_step_pre as new_process_share_pcid_finish_step_pre, new_process_finish_step as new_process_share_pcid_finish_step,
};

verus! {
/// The result of `syscall_new_process_share_pcid` and its endpoint and IOMMU variants from the state at entry, in
/// the implementation's check order: malformed arguments, a cpu no longer Running or marked by a killer, a killed process or caller, an empty `ep_idx` descriptor, too little caller 4K quota, and a
/// range below the first user L4 index or with a page that has no present 4K RAM leaf. `Success` stands for
/// the variant's success value, whose fresh process, IOMMU table, and thread pointers the state does
/// not determine.
pub open spec fn new_process_share_pcid_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, range: usize, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> RetValueType {
    let cpu = pre.cpu_array[cpu_id as int];
    let thread = pre.thread_map[cpu.current_thread->Some_0];
    let mapping = pre.process_map[thread.owning_proc].pagetable->Some_0.mapping_4k;
    // The child's own 4K pages: its process, page-table object, L4 page, and first thread, plus the IOMMU table object and
    // its root page with an IOMMU table; every shared page may add three directory pages (L3, L2, L1) to the child's table.
    let base: usize = if with_iommu { 6 } else { 4 };
    let va_range = spec_va_range_4k(va, range);
    if range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - base) / 3 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range) {
        RetValueType::Error
    } else if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if pre.process_map[thread.owning_proc].killed { RetValueType::ErrorProcessKilled }
    else if thread.killed { RetValueType::ErrorThreadKilled }
    else if ep_idx is Some && thread.endpoint_descriptors[ep_idx->Some_0 as int] is None { RetValueType::Error }
    else if thread.quota_4k < base + 3 * range { RetValueType::ErrorNoQuota }
    else if user_va_range(pre, va_range) && forall|j: int| #![trigger va_range.view()[j]] 0 <= j < range ==> mapping.dom().contains(va_range.view()[j]) && !mapping[va_range.view()[j]].is_io {
        RetValueType::Success
    } else { RetValueType::Error }
}

/// The cpu runs a live thread of a live process; the thread has no syscall in progress; `range` is
/// a nonempty well-formed user range whose every page the process maps; the thread's container has a
/// live parent whose PCID is shared; the thread's 4K quota pays for the new process's pages and three directory pages per
/// shared page; a present `ep_idx` names a live descriptor. The cpu, the process, the thread,
/// and that endpoint are unlocked, the page table is not write-locked and its existing windows over `range` are unlocked, and
/// the container is never locked.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4K, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    let cpu = old_u.cpu_array[cpu_id as int];
    let thread = old_u.thread_map[cpu.current_thread->Some_0];
    let container = old_u.container_map[thread.owning_container];
    let process = old_u.process_map[thread.owning_proc];
    let pagetable = process.pagetable->Some_0;
    let ep_ptr = thread.endpoint_descriptors[ep_idx->Some_0 as int]->Some_0;
    // The child's own pages, as in `new_process_share_pcid_syscall_result`; each shared page may cost three directory pages.
    let base: usize = if with_iommu { 6 } else { 4 };
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& process.lock_state is Unlocked
    &&& !process.killed
    &&& process.pagetable is Some
    &&& !(pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(pagetable.pagetable_window_locks, range)
    &&& range.wf()
    &&& 0 < range.len <= (usize::MAX - base) / 3
    &&& user_va_range(old_u, range)
    &&& thread.quota_4k >= base + 3 * range.len
    &&& forall|i: int| #![trigger range.view()[i]] 0 <= i < range.len ==> pagetable.mapping_4k.dom().contains(range.view()[i]) && !pagetable.mapping_4k[range.view()[i]].is_io
    &&& ep_idx is Some ==> {
        &&& edp_idx_valid(ep_idx->Some_0)
        &&& thread.endpoint_descriptors[ep_idx->Some_0 as int] is Some
        &&& old_u.endpoint_map.dom().contains(ep_ptr)
        &&& old_u.endpoint_map[ep_ptr].lock_state is Unlocked
    }
}

/// Entering write-locks the cpu, the process, the thread, and the endpoint at `ep_idx`, read-locks the process's page table
/// and write-locks its existing windows over `range`, uses the parent's PCID, and records it with
/// the call's arguments in the thread's progress.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    let cpu = old_u.cpu_array[cpu_id as int];
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let process = old_u.process_map[thread.owning_proc];
    let pcid = process.pcid;
    let progress = SyscallProgress::NewProcess(NewProcessProgress { range, regs, endpoint_index: ep_idx, with_iommu, pcid, child: None });
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, pagetable: Some(PageTableU {
                lock_state: process.pagetable->Some_0.lock_state.with_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_locking_range(process.pagetable->Some_0.pagetable_window_locks, range, cpu_id),
                ..process.pagetable->Some_0
            }), ..process
        }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        endpoint_map: match ep_idx {
            Some(i) => old_u.endpoint_map.insert(thread.endpoint_descriptors[i as int]->Some_0, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.endpoint_map[thread.endpoint_descriptors[i as int]->Some_0] }),
            None => old_u.endpoint_map,
        },
        ..old_u
    })
}

/// Publication runs while the running thread records a process creation and holds the cpu, its
/// process, a read lock on that process's page table, and itself, and the process's depth leaves room for a child.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& forall|container: RwLockContainerPtr| #![trigger trace[0].old_u.container_map[container]]
        trace[0].old_u.container_map.dom().contains(container)
        ==> trace[0].new_u.container_map[container].free_pcids == trace[0].old_u.container_map[container].free_pcids

    &&& trace.len() == 1
    &&& trace[0].old_u == pre
    &&& new_process_share_pcid_enter_step_pre(pre, cpu_id, range, ep_idx, with_iommu)
    &&& new_process_share_pcid_enter_step(pre, trace[0].new_u, cpu_id, range, regs, ep_idx, with_iommu)
}

/// The partial trace after publishing: the partial trace after entering, then the publish step.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_trace_after_publish(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& forall|container: RwLockContainerPtr| #![trigger trace[0].old_u.container_map[container]]
        trace[0].old_u.container_map.dom().contains(container)
        ==> trace[0].new_u.container_map[container].free_pcids == trace[0].old_u.container_map[container].free_pcids
    &&& forall|container: RwLockContainerPtr| #![trigger trace[1].old_u.container_map[container]]
        trace[1].old_u.container_map.dom().contains(container)
        ==> trace[1].new_u.container_map[container].free_pcids == trace[1].old_u.container_map[container].free_pcids

    &&& trace.len() == 2
    &&& new_process_share_pcid_trace_after_enter(trace.take(1), pre, cpu_id, range, regs, ep_idx, with_iommu)
    &&& new_process_share_pcid_publish_step_pre(trace[1].old_u, cpu_id)
    &&& new_process_share_pcid_publish_step(trace[1].old_u, trace[1].new_u, cpu_id)
}

/// The steps from `start` after sharing: the partial trace after publishing at `start`, then only share steps.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_trace_after_share(trace: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& forall|j: int, container: RwLockContainerPtr| #![trigger trace[j].old_u.container_map[container]]
        start <= j < trace.len() && trace[j].old_u.container_map.dom().contains(container)
        ==> trace[j].new_u.container_map[container].free_pcids == trace[j].old_u.container_map[container].free_pcids

    &&& 0 <= start
    // Enter, publish, and one to four share steps per page: the leaf and up to three new directories.
    &&& start + range.len + 2 <= trace.len()
    &&& new_process_share_pcid_trace_after_publish(trace.subrange(start, start + 2), pre, cpu_id, range, regs, ep_idx, with_iommu)
    &&& forall|j: int| #![trigger trace[j]] start + 2 <= j < trace.len() ==> share_4k_range_step(trace[j], cpu_id)
}

/// The steps of a successful call: the partial trace after sharing, then the finish step.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_commit_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4K, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool) -> bool {
    &&& forall|j: int, container: RwLockContainerPtr| #![trigger trace[j].old_u.container_map[container]]
        0 <= j < trace.len() && trace[j].old_u.container_map.dom().contains(container)
        ==> trace[j].new_u.container_map[container].free_pcids == trace[j].old_u.container_map[container].free_pcids

    // Enter, publish, one to four share steps per page, and finish.
    &&& range.len as int + 3 <= trace.len() as int
    &&& new_process_share_pcid_trace_after_share(trace.drop_last(), 0, pre, cpu_id, range, regs, ep_idx, with_iommu)
    &&& new_process_share_pcid_finish_step_pre(trace.last().old_u, cpu_id)
    &&& new_process_share_pcid_finish_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// Complete trace of the call: the commit steps on success, a stutter otherwise.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, ep_idx: Option<EndpointIdx>, with_iommu: bool, result: RetValueType) -> bool {
    if result is SuccessPairUsize || result is SuccessThreeUsize {
        &&& new_process_share_pcid_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, range), regs, ep_idx, with_iommu)
        &&& trace.last().new_u == post
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The child shares the entry parent's PCID. Each own step preserves the container's free stack.
pub open spec fn new_process_share_pcid_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId,
    va: VAddr, range: usize, regs: Registers, ret: RetValueType,
) -> bool {
    let expected = new_process_share_pcid_syscall_result(pre, cpu_id, va, range, None, false);
    let parent = pre.thread_map[pre.cpu_array[cpu_id as int].current_thread->Some_0].owning_proc;
    &&& new_process_share_pcid_syscall_trace(trace, pre, post, cpu_id, va, range, regs, None, false, ret)
    &&& (ret is SuccessPairUsize) == (expected is Success)
    &&& !(ret is SuccessPairUsize) ==> ret == expected
    &&& ret is SuccessPairUsize ==> post.process_map.dom().contains(ret->SuccessPairUsize_value1)
        && post.process_map[ret->SuccessPairUsize_value1].pcid == pre.process_map[parent].pcid
    &&& forall|j: int, container: RwLockContainerPtr| #![trigger trace[j].old_u.container_map[container]]
        0 <= j < trace.len() && trace[j].old_u.container_map.dom().contains(container)
        ==> trace[j].new_u.container_map[container].free_pcids == trace[j].old_u.container_map[container].free_pcids
}

/// The shared-PCID entry result, complete trace, and concrete child-thread guarantee.
pub open spec fn new_process_share_pcid_syscall_post(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    va: VAddr, range: usize, regs: Registers, ret: RetValueType,
) -> bool {
    &&& new_process_share_pcid_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, va, range, regs, ret)
    &&& ret is SuccessPairUsize ==> {
        let child = ret->SuccessPairUsize_value1;
        let thread = ret->SuccessPairUsize_value2;
        &&& range > 0
        &&& spec_va_range_4k(va, range).wf()
        &&& post.thrd_mp.dom().contains(thread)
        &&& post.thrd_mp.spec_index(thread).view().state is SCHEDULED
        &&& post.thrd_mp.spec_index(thread).view().owning_proc == child
    }
}

}
