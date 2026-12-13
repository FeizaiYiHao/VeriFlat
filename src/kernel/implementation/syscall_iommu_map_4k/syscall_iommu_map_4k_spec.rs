use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `syscall_iommu_map_4k` from the state at entry, in the implementation's check order: malformed
/// arguments, a cpu no longer Running or marked by a killer, a killed process or thread, a process without an IOMMU table, less than
/// three 4K quota per page (one per IOMMU directory level that may be missing), a va range below the first user L4 index,
/// a va page not mapped in the page table or mapping device memory, and an iova page already mapped in the IOMMU table.
pub open spec fn iommu_map_4k_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, iova: VAddr, len: usize) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    let process = pre.process_map.spec_index(thread.owning_proc);
    let va_range = spec_va_range_4k(va, len);
    let iova_range = spec_va_range_4k(iova, len);
    if len == 0 || len > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) || !spec_va_4k_valid(iova)
        || iova >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(iova, len) { RetValueType::Error }
    else if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if process.killed { RetValueType::ErrorProcessKilled }
    else if thread.killed { RetValueType::ErrorThreadKilled }
    else if process.iommu_table is None { RetValueType::ErrorPciNoIommuTable }
    // Each page may need a new directory page under its IOMMU L4, L3, and L2 entries, one 4K quota each; the leaf costs none.
    else if thread.quota_4k < 3 * len { RetValueType::ErrorNoQuota }
    else if !user_va_range(pre, va_range) { RetValueType::Error }
    else if !(forall|i: int| #![trigger process.pagetable->Some_0.mapping_4k.dom().contains(va_range.view().spec_index(i))] 0 <= i < len
        ==> process.pagetable->Some_0.mapping_4k.dom().contains(va_range.view().spec_index(i)) && !process.pagetable->Some_0.mapping_4k.spec_index(va_range.view().spec_index(i)).is_io) {
        RetValueType::ErrorIommuVaNotMapped
    }
    else if !(forall|i: int| #![trigger process.iommu_table->Some_0.mapping_4k.dom().contains(iova_range.view().spec_index(i))] 0 <= i < len ==> !process.iommu_table->Some_0.mapping_4k.dom().contains(iova_range.view().spec_index(i))) {
        RetValueType::ErrorIommuIovaAlreadyMapped
    }
    else { RetValueType::Success }
}

/// The cpu, its running thread, and the thread's process are write-locked, and the process has a page table read-held by
/// cpu `cpu_id` and a write-held IOMMU table.
pub open spec fn iommu_map_4k_locked(u: KernelU, cpu_id: CpuId) -> bool {
    let process = u.process_map.spec_index(u.thread_map.spec_index(u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).owning_proc);
    &&& current_process_pagetable_op_locked(u, cpu_id)
    &&& process.lock_state is WriteLocked
    &&& process.pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& process.iommu_table is Some
    &&& process.iommu_table->Some_0.lock_state is WriteLocked
}

/// The cpu runs a live thread of a live process of an existing container with no multi-step syscall in progress; the cpu,
/// the thread, and its process are unlocked, the process's page table is not write-locked, its existing 2M windows of `va_range` are
/// unlocked, and its IOMMU table is unlocked; `va_range` and
/// `iova_range` are valid user ranges of equal non-zero length; every page of `va_range` is mapped to RAM in the page table and
/// no page of `iova_range` is mapped in the IOMMU table.
#[verifier::opaque]
pub open spec fn iommu_map_4k_enter_step_pre(old_u: KernelU, cpu_id: CpuId, va_range: VaRange4k, iova_range: VaRange4k) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let iommu_table = process.iommu_table->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& process.lock_state is Unlocked
    &&& !process.killed
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& process.pagetable is Some
    &&& !(pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(pagetable.pagetable_window_locks, va_range)
    &&& process.iommu_table is Some
    &&& iommu_table.lock_state is Unlocked
    &&& va_range.wf()
    &&& iova_range.wf()
    &&& va_range.len > 0
    &&& iova_range.len == va_range.len
    &&& user_va_range(old_u, va_range)
    &&& forall|i: int| #![trigger pagetable.mapping_4k.dom().contains(va_range.view().spec_index(i))] 0 <= i < va_range.len
        ==> pagetable.mapping_4k.dom().contains(va_range.view().spec_index(i)) && !pagetable.mapping_4k.spec_index(va_range.view().spec_index(i)).is_io
    &&& forall|i: int| #![trigger iommu_table.mapping_4k.dom().contains(iova_range.view().spec_index(i))] 0 <= i < iova_range.len ==> !iommu_table.mapping_4k.dom().contains(iova_range.view().spec_index(i))
}

/// Entering write-locks the cpu, its running thread, and its process, adds cpu `cpu_id` to the page table's readers, write-locks its existing
/// 2M windows of the va range, write-locks the IOMMU table, and starts progress at the first page with no directory installed.
#[verifier::opaque]
pub open spec fn iommu_map_4k_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va_range: VaRange4k, iova_range: VaRange4k) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let progress = SyscallProgress::IommuMap4k { va_range, iova_range, mapped: 0, directory: Map4kDirectory::None };
    let pagetable = process.pagetable->Some_0;
    let windows = pagetable_window_locks_after_locking_range(pagetable.pagetable_window_locks, va_range, cpu_id);
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, pagetable: Some(PageTableU { lock_state: pagetable.lock_state.with_reader(cpu_id), pagetable_window_locks: windows, ..pagetable }),
            iommu_table: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.iommu_table->Some_0 }), ..process
        }),
        ..old_u
    })
}

/// A directory step starts under the IOMMU-map locks, before the recorded range is fully mapped, with quota for one
/// directory page.
#[verifier::opaque]
pub open spec fn iommu_map_4k_directory_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& iommu_map_4k_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuMap4k
    &&& progress->IommuMap4k_mapped < progress->IommuMap4k_iova_range.len
    &&& thread.quota_4k >= 1
}

/// An IOMMU directory page consumes one 4K quota and records a deeper level than the last recorded one; directory
/// topology is not visible in `PageTableU`.
#[verifier::opaque]
pub open spec fn iommu_map_4k_directory_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let progress = thread.syscall_progress->Some_0;
    let new_progress = new_u.thread_map.spec_index(thrd_ptr).syscall_progress->Some_0;
    &&& new_u.thread_map.spec_index(thrd_ptr).syscall_progress is Some
    &&& new_progress is IommuMap4k
    &&& new_progress->IommuMap4k_va_range == progress->IommuMap4k_va_range
    &&& new_progress->IommuMap4k_iova_range == progress->IommuMap4k_iova_range
    &&& new_progress->IommuMap4k_mapped == progress->IommuMap4k_mapped
    &&& map_4k_directory_rank(progress->IommuMap4k_directory) < map_4k_directory_rank(new_progress->IommuMap4k_directory)
    &&& new_u == (KernelU { thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: Some(new_progress), ..thread }), ..old_u })
}

/// A leaf step maps the next iova of the recorded range under the IOMMU-map locks: its va is mapped to RAM in the page table and
/// the iova is not mapped in the IOMMU table.
#[verifier::opaque]
pub open spec fn iommu_map_4k_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let progress = thread.syscall_progress->Some_0;
    let va = progress->IommuMap4k_va_range.view().spec_index(progress->IommuMap4k_mapped as int);
    let iova = progress->IommuMap4k_iova_range.view().spec_index(progress->IommuMap4k_mapped as int);
    &&& iommu_map_4k_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuMap4k
    &&& progress->IommuMap4k_mapped < progress->IommuMap4k_iova_range.len
    &&& progress->IommuMap4k_iova_range.len == progress->IommuMap4k_va_range.len
    &&& process.pagetable->Some_0.mapping_4k.dom().contains(va)
    &&& !process.pagetable->Some_0.mapping_4k.spec_index(va).is_io
    &&& !process.iommu_table->Some_0.mapping_4k.dom().contains(iova)
}

/// A leaf step publishes the page table's entry for the next va at the next iova of the IOMMU table; the page table and
/// the IOTLB are unchanged.
#[verifier::opaque]
pub open spec fn iommu_map_4k_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let iommu_table = process.iommu_table->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->IommuMap4k_va_range.view().spec_index(progress->IommuMap4k_mapped as int);
    let iova = progress->IommuMap4k_iova_range.view().spec_index(progress->IommuMap4k_mapped as int);
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: iommu_map_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            iommu_table: Some(PageTableU { mapping_4k: iommu_table.mapping_4k.insert(iova, process.pagetable->Some_0.mapping_4k.spec_index(va)), ..iommu_table }), ..process
        }),
        ..old_u
    })
}

/// Exiting happens under the IOMMU-map locks after every page of the recorded range has been mapped.
#[verifier::opaque]
pub open spec fn iommu_map_4k_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& iommu_map_4k_locked(old_u, cpu_id)
    &&& thread.syscall_progress is Some
    &&& progress is IommuMap4k
    &&& progress->IommuMap4k_mapped == progress->IommuMap4k_iova_range.len
    &&& progress->IommuMap4k_directory is None
}

/// Exiting clears progress, unlocks the cpu, its running thread, its process, the IOMMU table, and the page table's existing 2M
/// windows of the recorded va range, and removes cpu `cpu_id` from its page table's readers.
#[verifier::opaque]
pub open spec fn iommu_map_4k_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let windows = pagetable_window_locks_after_unlocking_range(pagetable.pagetable_window_locks, thread.syscall_progress->Some_0->IommuMap4k_va_range);
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            lock_state: LockStateU::Unlocked, pagetable: Some(PageTableU { lock_state: pagetable.lock_state.without_reader(cpu_id), pagetable_window_locks: windows, ..pagetable }),
            iommu_table: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.iommu_table->Some_0 }), ..process
        }),
        ..old_u
    })
}

/// A step inside the IOMMU-map loop installs one IOMMU directory page or publishes one IOMMU leaf.
#[verifier::opaque]
pub open spec fn iommu_map_4k_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| iommu_map_4k_directory_step_pre(step.old_u, cpu_id) && iommu_map_4k_directory_step(step.old_u, step.new_u, cpu_id)
    ||| iommu_map_4k_leaf_step_pre(step.old_u, cpu_id) && iommu_map_4k_leaf_step(step.old_u, step.new_u, cpu_id)
}

/// The full trace of a successful IOMMU map of the `len` pages from `va` at the `len` pages from `iova`: one enter step,
/// directory steps and one leaf step per page, and one exit step.
#[verifier::opaque]
pub open spec fn iommu_map_4k_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, iova: VAddr, len: usize) -> bool {
    let va_range = spec_va_range_4k(va, len);
    let iova_range = spec_va_range_4k(iova, len);
    // enter + (one leaf + up to three directories) per page + exit
    &&& len + 2 <= trace.len()
    &&& iommu_map_4k_enter_step_pre(trace.spec_index(0).old_u, cpu_id, va_range, iova_range)
    &&& iommu_map_4k_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, va_range, iova_range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() - 1 ==> iommu_map_4k_middle_step(trace.spec_index(j), cpu_id)
    &&& iommu_map_4k_exit_step_pre(trace.last().old_u, cpu_id)
    &&& iommu_map_4k_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The syscall result and recorded user-visible steps.
pub open spec fn iommu_map_4k_syscall_post(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, iova: VAddr, range: usize, ret: RetValueType) -> bool {
    &&& ret == iommu_map_4k_syscall_result(pre, cpu_id, va, iova, range)
    &&& ret is Success ==> range + 2 <= trace.len()
    &&& ret is Success ==> trace[0].old_u == pre
    &&& ret is Success ==> iommu_map_4k_syscall_trace(trace, cpu_id, va, iova, range)
    &&& !(ret is Success) ==> trace.len() == 0
}
} // verus!
