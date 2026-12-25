use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `syscall_iommu_unmap_4k`, in the implementation's check order: from the state at entry `pre`, malformed
/// arguments, a cpu no longer Running or marked by a killer, a killed container, and a container write-held by a live owner
/// below the running process's depth; from `mid`, the state the call's second section starts from once its container lock
/// step holds the container, a zombie container, a killed process or thread, a process without an IOMMU table, and then a
/// range below the first user L4 index or with an iova that has no present 4K leaf.
pub open spec fn iommu_unmap_4k_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, iova: VAddr, len: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let process = pre.prc_mp.spec_index(thread.owning_prc);
    let container = pre.ctn_mp.spec_index(thread.owning_ctn);
    let lock_owner = container.write_owner;
    let held_container = mid.ctn_mp.spec_index(thread.owning_ctn);
    let mid_process = mid.prc_mp.spec_index(thread.owning_prc);
    let mid_thread = mid.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let mapping = mid_process.it->Some_0.mapping_4k;
    let iova_range = spec_va_range_4k(iova, len);
    if len == 0 || len > usize::MAX / 4096 || !spec_va_4k_valid(iova) || iova >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(iova, len) { RetValueType::Error }
    else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if container.being_killed { RetValueType::ErrorContainerKilled }
    else if lock_owner is Some && lock_owner->Some_0 < LockOwnerId::Some(process.depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_container.zombie { RetValueType::ErrorContainerZombie }
    else if mid_process.being_killed { RetValueType::ErrorProcessKilled }
    else if mid_thread.being_killed { RetValueType::ErrorThreadKilled }
    else if mid_process.it is None { RetValueType::ErrorPciNoIommuTable }
    else if user_va_range(mid, iova_range) && forall|j: int| #![trigger iova_range.view().spec_index(j)] 0 <= j < len ==> mapping.dom().contains(iova_range.view().spec_index(j)) {
        RetValueType::Success
    } else { RetValueType::ErrorIommuIovaNotMapped }
}

/// The cpu is write-locked by itself, and its running thread and the thread's process and container are write-locked.
pub open spec fn iommu_unmap_4k_locked(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = u.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_thrd is Some
    &&& u.thrd_mp.dom().contains(thrd_ptr)
    &&& thread.lock_state is WriteLocked
    &&& u.prc_mp.dom().contains(thread.owning_prc)
    &&& u.prc_mp.spec_index(thread.owning_prc).lock_state is WriteLocked
    &&& u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& u.ctn_mp.spec_index(thread.owning_ctn).lock_state is WriteLocked
}

/// The IOMMU-unmap locks are held and the process's IOMMU table is write-locked.
pub open spec fn iommu_unmap_4k_table_locked(u: KernelU, cpu_id: CpuId) -> bool {
    let thread = u.thrd_mp.spec_index(u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let process = u.prc_mp.spec_index(thread.owning_prc);
    &&& iommu_unmap_4k_locked(u, cpu_id)
    &&& process.it is Some
    &&& process.it->Some_0.lock_state is WriteLocked
}

/// The cpu runs a live thread of a live process and container with no multi-step syscall in progress; the cpu and its
/// container are held by the cpu since the container lock step; the thread and its process are unlocked; the process has an
/// unlocked IOMMU table; and every iova of the valid, non-empty user range is mapped in it.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_enter_step_pre(old_u: KernelU, cpu_id: CpuId, iova_range: VaRange4k) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let container = old_u.ctn_mp.spec_index(thread.owning_ctn);
    let iommu_table = process.it->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& thread.lock_state is Unlocked
    &&& process.lock_state is Unlocked
    &&& !process.being_killed
    &&& process.it is Some
    &&& iommu_table.lock_state is Unlocked
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& !container.being_killed
    &&& !container.zombie
    &&& iova_range.wf()
    &&& iova_range.len > 0
    &&& user_va_range(old_u, iova_range)
    &&& forall|i: int| #![trigger iommu_table.mapping_4k.dom().contains(iova_range.view().spec_index(i))] 0 <= i < iova_range.len ==> iommu_table.mapping_4k.dom().contains(iova_range.view().spec_index(i))
}

/// Entering write-locks the running thread, the thread's process, and the process's IOMMU table, and starts progress at the
/// first iova; the cpu and the container stay held.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, iova_range: VaRange4k) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let progress = SyscallProgress::IommuUnmap4k { iova_range, unmapped: 0, flushed: false };
    new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, it: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.it->Some_0 }), ..process
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        ..old_u
    })
}

/// A leaf step hides the next iova of the recorded range, which is still mapped, under the IOMMU-unmap locks.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let progress = thread.syscall_progress->Some_0;
    &&& iommu_unmap_4k_table_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuUnmap4k
    &&& progress->IommuUnmap4k_unmapped < progress->IommuUnmap4k_iova_range.len
    &&& !progress->IommuUnmap4k_flushed
    &&& process.it->Some_0.mapping_4k.dom().contains(progress->IommuUnmap4k_iova_range.view().spec_index(progress->IommuUnmap4k_unmapped as int))
}

/// A leaf step removes the next iova of the recorded range from the 4K mapping of the process's IOMMU table and advances the
/// progress.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let iommu_table = process.it->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let iova_range = progress->IommuUnmap4k_iova_range;
    let unmapped = progress->IommuUnmap4k_unmapped;
    new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: (unmapped + 1) as usize, flushed: false }), ..thread }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            it: Some(PageTableU { mapping_4k: iommu_table.mapping_4k.remove(iova_range.view().spec_index(unmapped as int)), ..iommu_table }), ..process
        }),
        ..old_u
    })
}

/// The flush step runs under the IOMMU-unmap locks after every iova of the recorded range has been hidden.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& iommu_unmap_4k_table_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuUnmap4k
    &&& progress->IommuUnmap4k_unmapped == progress->IommuUnmap4k_iova_range.len
    &&& !progress->IommuUnmap4k_flushed
}

/// The flush step records the flush and replaces only the IOTLB of the DID of the process's IOMMU table, which afterwards is a
/// subset of what that DID may cache (`iommu_tlb_subset_of_cacheable_u`). Every other DID's IOTLB is kept, and a table without a
/// DID leaves the IOTLB unchanged.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let did = old_u.prc_mp.spec_index(thread.owning_prc).it->Some_0.did;
    let progress = thread.syscall_progress->Some_0;
    let new_progress = SyscallProgress::IommuUnmap4k { iova_range: progress->IommuUnmap4k_iova_range, unmapped: progress->IommuUnmap4k_unmapped, flushed: true };
    let iommu_tlb = match did { Some(did) => old_u.iommu_tlb.insert(did, new_u.iommu_tlb.spec_index(did)), None => old_u.iommu_tlb };
    &&& new_u == (KernelU { iommu_tlb, thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..thread }), ..old_u })
    &&& did matches Some(did) ==> iommu_tlb_subset_of_cacheable_u(new_u, did, new_u.iommu_tlb.spec_index(did))
}

/// A refund step runs under the cpu, container, process, and thread locks after the flush has been recorded.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_refund_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& iommu_unmap_4k_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuUnmap4k
    &&& progress->IommuUnmap4k_unmapped == progress->IommuUnmap4k_iova_range.len
    &&& progress->IommuUnmap4k_flushed
}

/// A refund step returns 4K quota to one container of the thread's chain or, raising it to at most `THREAD_QUOTA_4K_REFUND_CAP`,
/// to the running thread. The thread's own container is credited only with an amount that would take the thread past the cap. U
/// does not show the pending amounts, so it says neither which ancestor is credited nor how much any of them receives.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_refund_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let ctn_ptr = thread.owning_ctn;
    let new_quota_4k = new_u.thrd_mp.spec_index(thrd_ptr).quota_4k;
    ||| kernel_u_container_quota_4k_increased(old_u, new_u, ctn_ptr)
        && (new_u.ctn_mp.spec_index(ctn_ptr) != old_u.ctn_mp.spec_index(ctn_ptr) ==> thread.quota_4k + (new_u.ctn_mp.spec_index(ctn_ptr).quota_4k - old_u.ctn_mp.spec_index(ctn_ptr).quota_4k) > THREAD_QUOTA_4K_REFUND_CAP)
    ||| new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: new_quota_4k, ..thread }), ..old_u }) && thread.quota_4k < new_quota_4k <= THREAD_QUOTA_4K_REFUND_CAP
}

/// A step between entering and exiting hides one leaf, flushes the IOTLB, or refunds 4K quota to the thread's
/// container chain or the thread.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| iommu_unmap_4k_leaf_step_pre(step.old_u, cpu_id) && iommu_unmap_4k_leaf_step(step.old_u, step.new_u, cpu_id)
    ||| iommu_unmap_4k_flush_step_pre(step.old_u, cpu_id) && iommu_unmap_4k_flush_step(step.old_u, step.new_u, cpu_id)
    ||| iommu_unmap_4k_refund_step_pre(step.old_u, cpu_id) && iommu_unmap_4k_refund_step(step.old_u, step.new_u, cpu_id)
}

/// Exiting happens under the IOMMU-unmap locks after every iova has been hidden and the flush has been recorded.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& iommu_unmap_4k_table_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuUnmap4k
    &&& progress->IommuUnmap4k_unmapped == progress->IommuUnmap4k_iova_range.len
    &&& progress->IommuUnmap4k_flushed
}

/// Exiting clears the progress and unlocks the cpu, its running thread, the thread's process and container, clearing the
/// container's write owner, and the process's IOMMU table.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(thread.owning_ctn, ContainerU {
            lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp.spec_index(thread.owning_ctn)
        }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            lock_state: LockStateU::Unlocked, it: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.it->Some_0 }), ..process
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
        ..old_u
    })
}

/// The partial trace after entering: the container lock step, the enter step, and `trace.len() - 2` middle steps. Like the
/// other syscalls' partial traces it bounds only the length from below; the exec contracts count the appended steps, and
/// `iommu_unmap_4k_syscall_trace` states the bound of the finished trace.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_partial_trace(trace: Seq<KernelStep>, cpu_id: CpuId, iova_range: VaRange4k) -> bool {
    &&& 2 <= trace.len()
    &&& container_lock_step_pre(trace.spec_index(0).old_u, cpu_id)
    &&& container_lock_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& iommu_unmap_4k_enter_step_pre(trace.spec_index(1).old_u, cpu_id, iova_range)
    &&& iommu_unmap_4k_enter_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, iova_range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 1 < j < trace.len() ==> iommu_unmap_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The full trace of a successful IOMMU unmap: the container lock step; one enter step; one step per hidden leaf; one flush
/// step; at most one refund step per container level plus the direct refund; and one exit step.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, iova: VAddr, len: usize) -> bool {
    let iova_range = spec_va_range_4k(iova, len);
    // container lock + enter + one leaf per page + flush + up to one refund per container level and one direct refund + exit
    &&& len + 4 <= trace.len() <= len + MAX_CONTAINER_TREE_DEPTH + 5
    &&& container_lock_step_pre(trace.spec_index(0).old_u, cpu_id)
    &&& container_lock_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& iommu_unmap_4k_enter_step_pre(trace.spec_index(1).old_u, cpu_id, iova_range)
    &&& iommu_unmap_4k_enter_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, iova_range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 1 < j < trace.len() - 1 ==> iommu_unmap_4k_middle_step(trace.spec_index(j), cpu_id)
    &&& iommu_unmap_4k_exit_step_pre(trace.last().old_u, cpu_id)
    &&& iommu_unmap_4k_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The trace of a call rejected after its container lock: the container lock step from `pre` and the release step.
#[verifier::opaque]
pub open spec fn iommu_unmap_4k_rejected_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId) -> bool {
    &&& trace.len() == 2
    &&& trace.spec_index(0).old_u == pre
    &&& container_lock_step_pre(pre, cpu_id)
    &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
    &&& container_release_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& container_release_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// The result and the complete trace of `syscall_iommu_unmap_4k`: on success steps that start at `pre`; a rejection before the
/// container lock records no step, a later one the container lock and release steps.
pub open spec fn iommu_unmap_4k_syscall_spec(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, iova: VAddr, len: usize, ret: RetValueType) -> bool {
    let before_lock = ret is Error || ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict;
    &&& ret == iommu_unmap_4k_syscall_result(pre, second_section_state(trace, pre), cpu_id, iova, len)
    &&& ret is Success ==> trace.spec_index(0).old_u == pre
    &&& ret is Success ==> iommu_unmap_4k_syscall_trace(trace, cpu_id, iova, len)
    &&& before_lock ==> trace.len() == 0
    &&& !(ret is Success) && !before_lock ==> iommu_unmap_4k_rejected_trace(trace, pre, cpu_id)
}
} // verus!
