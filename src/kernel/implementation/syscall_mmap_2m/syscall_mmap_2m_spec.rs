use vstd::prelude::*;
use crate::*;

verus! {
/// Every 2M page of the `len` pages from `va` has a present, writable, executable 2M mapping in `pagetable`.
pub open spec fn mmap_2m_syscall_range_mapped(pagetable: WholePageTable, va: VAddr, len: usize) -> bool {
    forall|i: usize| #![trigger pagetable.mapping_2m().dom().contains(spec_va_add_range_2m(va, i))] i < len ==> {
        let mapped_va = spec_va_add_range_2m(va, i);
        &&& pagetable.mapping_2m().dom().contains(mapped_va)
        &&& pagetable.mapping_2m().spec_index(mapped_va).present
        &&& pagetable.mapping_2m().spec_index(mapped_va).write
        &&& !pagetable.mapping_2m().spec_index(mapped_va).execute_disable
    }
}

/// No 1G leaf covers the 2M page at `va`, no 2M leaf maps it, and no 4K leaf maps a VA inside it.
pub open spec fn mmap_2m_page_unmapped(pagetable: PageTableU, va: VAddr) -> bool {
    let idx = spec_va2index(va);
    &&& !pagetable.mapping_1g.dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
    &&& !pagetable.mapping_2m.dom().contains(va)
    &&& forall|l1i: L1Index| #![trigger pagetable.mapping_4k.dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i)))] pei_valid(l1i)
        ==> !pagetable.mapping_4k.dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i)))
}

/// The result of `syscall_mmap_2m` from the state at entry, in the implementation's check order: malformed arguments, a
/// killed caller, less than one 2M quota and two 4K quota per page, a range below the first user L4 index, and then a
/// range page that a 4K, 2M, or 1G leaf already maps or covers.
/// A cpu no longer Running or marked by a killer returns CpuIdle after the argument checks.
pub open spec fn mmap_2m_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    let pagetable = pre.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    let va_range = spec_va_range_2m(va, len);
    if len == 0 || len > usize::MAX / 0x200000 || !spec_va_2m_valid(va) || va >= usize::MAX - len * 0x200000 || !spec_va_2m_range_valid(va, len) { RetValueType::Error }
    else if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if thread.killed { RetValueType::ErrorThreadKilled }
    else if thread.quota_2m < len || thread.quota_4k < 2 * len { RetValueType::ErrorNoQuota }
    else if !user_va_range(pre, va_range.covering_4k_range()) { RetValueType::Error }
    else if forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> mmap_2m_page_unmapped(pagetable, va_range.view().spec_index(j)) { RetValueType::Success }
    else { RetValueType::ErrorVaInUse }
}

/// Publishing a leaf moves mmap progress to the next page with no directory installed.
pub open spec fn mmap_2m_progress_after_leaf(progress: Option<SyscallProgress>) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Mmap2m { range, mapped, directory: _, phase, flushed }) => Some(SyscallProgress::Mmap2m { range, mapped: (mapped + 1) as usize, directory: Map2mDirectory::None, phase, flushed }),
        _ => progress,
    }
}

/// The cpu runs a live thread of an existing container with no multi-step syscall in progress, and
/// the thread's process has a pagetable; to read, the cpu and the thread are unlocked and the
/// pagetable is not write-locked, and to fill, the cpu and the thread are write-locked since the hold
/// step and the pagetable is unlocked; the range's existing 2M windows are unlocked, and to read every
/// 2M window of the range exists; and the thread has one 2M quota and two 4K quota per page of a valid,
/// non-empty user range none of whose 2M pages a 4K, 2M, or 1G leaf maps or covers.
#[verifier::opaque]
pub open spec fn mmap_2m_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange2m, phase: Map2mPhase) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& process.pagetable is Some
    &&& !(phase is Filled)
    &&& phase is Read ==> cpu.lock_state is Unlocked && thread.lock_state is Unlocked && !(pagetable.lock_state is WriteLocked)
    &&& phase is Fill ==> cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && pagetable.lock_state is Unlocked
    &&& pagetable_range_windows_unlocked(pagetable.pagetable_window_locks, range.covering_4k_range())
    &&& phase is Read ==> pagetable_range_windows_exist(pagetable.pagetable_window_locks, range.covering_4k_range())
    &&& range.wf()
    &&& range.len > 0
    &&& user_va_range(old_u, range.covering_4k_range())
    &&& thread.quota_2m >= range.len
    &&& thread.quota_4k >= 2 * range.len
    &&& forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> mmap_2m_page_unmapped(pagetable, range.view().spec_index(i))
}

/// Entering write-locks the cpu and its running thread, which entering to fill already holds, with
/// the cpu inside its kernel step, read-locks the thread's pagetable to read or write-locks it to
/// fill, write-locks the range's existing 2M windows, and starts progress in that phase at the
/// first page.
#[verifier::opaque]
pub open spec fn mmap_2m_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange2m, phase: Map2mPhase) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = SyscallProgress::Mmap2m { range, mapped: 0, directory: Map2mDirectory::None, phase, flushed: false };
    let table_lock = if phase is Read { pagetable.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } };
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: table_lock, pagetable_window_locks: pagetable_window_locks_after_locking_range(pagetable.pagetable_window_locks, range.covering_4k_range(), cpu_id),
                ..pagetable
            }),
            ..process
        }),
        ..old_u
    })
}

/// The cpu runs a live thread of an existing container with no multi-step syscall in progress; the
/// cpu and the thread are unlocked, the thread's process has a pagetable, and the thread has one 2M
/// quota and two 4K quota per page of a valid, non-empty user range.
#[verifier::opaque]
pub open spec fn mmap_2m_hold_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange2m) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable is Some
    &&& range.wf()
    &&& range.len > 0
    &&& user_va_range(old_u, range.covering_4k_range())
    &&& thread.quota_2m >= range.len
    &&& thread.quota_4k >= 2 * range.len
}

/// Downgrading happens in the fill phase under the mmap locks with the pagetable write-locked and
/// every 2M window of the recorded range in place.
#[verifier::opaque]
pub open spec fn mmap_2m_downgrade_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let pagetable = old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is Mmap2m
    &&& progress->Mmap2m_phase is Fill
    &&& pagetable.lock_state is WriteLocked
    &&& pagetable_range_windows_exist(pagetable.pagetable_window_locks, progress->Mmap2m_range.covering_4k_range())
}

/// Downgrading turns the pagetable's write lock into a read lock and moves progress to the filled
/// phase with no directory installed.
#[verifier::opaque]
pub open spec fn mmap_2m_downgrade_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let progress = thread.syscall_progress->Some_0;
    let new_progress = SyscallProgress::Mmap2m { range: progress->Mmap2m_range, mapped: progress->Mmap2m_mapped, directory: Map2mDirectory::None, phase: Map2mPhase::Filled, flushed: progress->Mmap2m_flushed };
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { lock_state: process.pagetable->Some_0.lock_state.with_reader(cpu_id), ..process.pagetable->Some_0 }), ..process }),
        ..old_u
    })
}

/// A leaf step maps the next page of the recorded range, which no leaf maps or covers, under the three mmap locks, outside the
/// fill phase.
#[verifier::opaque]
pub open spec fn mmap_2m_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap2m_range.view().spec_index(progress->Mmap2m_mapped as int);
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is Mmap2m
    &&& !(progress->Mmap2m_phase is Fill)
    &&& progress->Mmap2m_mapped < progress->Mmap2m_range.len
    &&& thread.quota_2m >= 1
    &&& mmap_2m_page_unmapped(old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0, va)
}

/// A leaf step consumes one 2M quota of the thread and publishes a present, writable, executable 2M mapping, owned by the
/// thread's container, of a frame that no other mapping reaches, no 1G frame contains, and no translation a cpu may use right now
/// or IOTLB translation names.
#[verifier::opaque]
pub open spec fn mmap_2m_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let leaf_va = progress->Mmap2m_range.view().spec_index(progress->Mmap2m_mapped as int);
    let entry = new_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.mapping_2m.spec_index(leaf_va);
    &&& entry.present
    &&& entry.write
    &&& !entry.execute_disable
    &&& entry.owning_container.view() == thread.owning_container
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.dom().contains(va)
        ==> old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va).addr != entry.addr
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.dom().contains(va)
        ==> !(entry.addr <= old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.spec_index(va).addr < entry.addr + 0x200000)
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).iommu_table is Some && old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.dom().contains(va)
        ==> !(entry.addr <= old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.spec_index(va).addr < entry.addr + 0x200000)
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.dom().contains(va)
        ==> !(old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va).addr <= entry.addr < old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va).addr + 0x40000000)
    &&& kernel_u_no_current_translation_overlaps_frame(old_u, PageSize::SZ2m, entry.addr)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_2m: (thread.quota_2m - 1) as usize, syscall_progress: mmap_2m_progress_after_leaf(thread.syscall_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { mapping_2m: pagetable.mapping_2m.insert(leaf_va, entry), ..pagetable }), ..process }),
        ..old_u
    })
}

/// Exiting happens outside the fill phase, while this cpu read-holds the thread's pagetable, after every page of the recorded
/// range has been mapped.
#[verifier::opaque]
pub open spec fn mmap_2m_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& progress is Mmap2m
    &&& !(progress->Mmap2m_phase is Fill)
    &&& progress->Mmap2m_mapped == progress->Mmap2m_range.len
    &&& progress->Mmap2m_directory is None
}

/// Exiting clears mmap progress, unlocks the cpu, its running thread, and the recorded range's 2M
/// windows, returns the cpu to its trap path, and releases this cpu's read hold on the thread's pagetable,
/// which other readers may still hold.
#[verifier::opaque]
pub open spec fn mmap_2m_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: pagetable.lock_state.without_reader(cpu_id),
                pagetable_window_locks: pagetable_window_locks_after_unlocking_range(pagetable.pagetable_window_locks, thread.syscall_progress->Some_0->Mmap2m_range.covering_4k_range()),
                ..pagetable
            }),
            ..process
        }),
        ..old_u
    })
}

/// Flushing the TLBs once after hiding the empty L1 tables of the range's windows and recording that flush happen outside the
/// fill phase, before the first leaf and before the flush is recorded, under the three mmap locks, in an existing container.
// The flush and its record share this pre: the flush exists only when a hidden L1 made it necessary, and the steps differ by their bodies.
#[verifier::opaque]
pub open spec fn mmap_2m_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& progress is Mmap2m
    &&& !(progress->Mmap2m_phase is Fill)
    &&& progress->Mmap2m_mapped == 0
    &&& !progress->Mmap2m_flushed
}

/// Recording the flush, while this cpu read-holds the cpu set of the thread's container, releases that read hold and marks the
/// hidden L1 tables of the range flushed from every cpu, and changes nothing else.
#[verifier::opaque]
pub open spec fn mmap_2m_record_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let container = old_u.container_map.spec_index(thread.owning_container);
    let progress = thread.syscall_progress->Some_0;
    let new_progress = SyscallProgress::Mmap2m { range: progress->Mmap2m_range, mapped: progress->Mmap2m_mapped, directory: progress->Mmap2m_directory, phase: progress->Mmap2m_phase, flushed: true };
    &&& container.cpu_set_lock.read_held_by(cpu_id)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..thread }),
        container_map: old_u.container_map.insert(thread.owning_container, ContainerU { cpu_set_lock: container.cpu_set_lock.without_reader(cpu_id), ..container }),
        ..old_u
    })
}

/// Reclaiming a hidden L1 table happens outside the fill phase, before the first leaf, after the flush of the hidden tables
/// was recorded, under the three mmap locks, in an existing container.
#[verifier::opaque]
pub open spec fn mmap_2m_reclaim_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& progress is Mmap2m
    &&& !(progress->Mmap2m_phase is Fill)
    &&& progress->Mmap2m_mapped == 0
    &&& progress->Mmap2m_flushed
}

/// A step inside the mmap loop installs one directory page, downgrades the pagetable lock, flushes the TLBs after hiding the
/// range's empty L1 tables, records that flush, credits one hidden L1 table's 4K quota to a single container, the thread's
/// container or one of its ancestors, or publishes one leaf.
#[verifier::opaque]
pub open spec fn mmap_2m_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let thread = step.old_u.thread_map.spec_index(step.old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    ||| mmap_2m_directory_step_pre(step.old_u, cpu_id) && mmap_2m_directory_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_2m_downgrade_step_pre(step.old_u, cpu_id) && mmap_2m_downgrade_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_2m_flush_step_pre(step.old_u, cpu_id) && current_process_tlb_flush_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_2m_flush_step_pre(step.old_u, cpu_id) && mmap_2m_record_flush_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_2m_reclaim_step_pre(step.old_u, cpu_id) && kernel_u_container_quota_4k_increased(step.old_u, step.new_u, thread.owning_container)
    ||| mmap_2m_leaf_step_pre(step.old_u, cpu_id) && mmap_2m_leaf_step(step.old_u, step.new_u, cpu_id)
}

/// The partial trace after holding: the single hold step.
#[verifier::opaque]
pub open spec fn mmap_2m_trace_after_hold(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange2m) -> bool {
    &&& trace.len() == 1
    &&& mmap_2m_hold_step_pre(trace.spec_index(0).old_u, cpu_id, range)
    &&& mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
}

/// The partial trace after entering in `phase`: the enter step, preceded by the hold step when
/// entering to fill.
#[verifier::opaque]
pub open spec fn mmap_2m_trace_after_enter(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange2m, phase: Map2mPhase) -> bool {
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    &&& trace.len() == enter_idx + 1
    &&& phase is Fill ==> mmap_2m_hold_step_pre(trace.spec_index(0).old_u, cpu_id, range) && mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_2m_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, range, phase)
    &&& mmap_2m_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, range, phase)
}

/// The partial trace after mapping the range: the partial trace after entering in `phase` followed by
/// one middle step per recorded mutation: one downgrade, directory pages, TLB flushes and their
/// record, L1 reclaims, and one leaf per page.
#[verifier::opaque]
pub open spec fn mmap_2m_trace_after_middle(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange2m, phase: Map2mPhase) -> bool {
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    // At least hold (e) + enter + one leaf per page; at most also two directories per page, one downgrade, one flush per
    // cpu, the flush record, and one L1 reclaim per page.
    &&& enter_idx + range.len + 1 <= trace.len()
    &&& phase is Fill ==> mmap_2m_hold_step_pre(trace.spec_index(0).old_u, cpu_id, range) && mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_2m_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, range, phase)
    &&& mmap_2m_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, range, phase)
    &&& forall|j: int| #![trigger trace.spec_index(j)] enter_idx < j < trace.len() ==> mmap_2m_middle_step(trace.spec_index(j), cpu_id)
}

/// The full trace of a successful mmap entering in `phase`: one enter step to read, or a hold step and
/// an enter step to fill; one middle step per recorded mutation; and one exit step.
#[verifier::opaque]
pub open spec fn mmap_2m_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize, phase: Map2mPhase) -> bool {
    let va_range = spec_va_range_2m(va, len);
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    // at least: the hold step when filling, enter, one leaf step per page, and exit
    &&& enter_idx + len + 2 <= trace.len()
    &&& phase is Fill ==> mmap_2m_hold_step_pre(trace.spec_index(0).old_u, cpu_id, va_range) && mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_2m_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, va_range, phase)
    &&& mmap_2m_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, va_range, phase)
    &&& forall|j: int| #![trigger trace.spec_index(j)] enter_idx < j < trace.len() - 1 ==> mmap_2m_middle_step(trace.spec_index(j), cpu_id)
    &&& mmap_2m_exit_step_pre(trace.last().old_u, cpu_id)
    &&& mmap_2m_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The nonempty trace of a failed mmap, which only the fill section records: the hold step after the
/// read section found a 2M window of the range without an L2 page, and the release step after the fill
/// section rejected the range. A failure decided in the read section records no step.
#[verifier::opaque]
pub open spec fn mmap_2m_syscall_failure_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    &&& trace.len() == 2
    &&& mmap_2m_hold_step_pre(trace.spec_index(0).old_u, cpu_id, spec_va_range_2m(va, len))
    &&& mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_release_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& mmap_release_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// A successful mmap maps every page of the requested range in the current process's pagetable.
pub open spec fn mmap_2m_syscall_success_mapped(post: &KernelK, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    let prc_ptr = post.cpu_arr.spec_index(cpu_id).view().view().view().current_process->Some_0;
    let pt_ptr = post.prc_mp.spec_index(prc_ptr).view().pagetable;
    &&& len > 0
    &&& va_2m_valid(va)
    &&& post.pt_mp.dom().contains(pt_ptr)
    &&& mmap_2m_syscall_range_mapped(whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr), va, len)
}

/// The syscall result and recorded user-visible steps.
pub open spec fn mmap_2m_syscall_spec(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType) -> bool {
    let entry_result = mmap_2m_syscall_result(pre, cpu_id, va, range);
    let entry_error = !(entry_result is Success) && !(entry_result is ErrorVaInUse);
    if ret is Success {
        &&& {
            ||| mmap_2m_syscall_trace(trace, cpu_id, va, range, Map2mPhase::Read) && ret == mmap_2m_syscall_result(trace[0].old_u, cpu_id, va, range) && (entry_error ==> trace[0].old_u == pre)
            ||| mmap_2m_syscall_trace(trace, cpu_id, va, range, Map2mPhase::Fill) && ret == mmap_2m_syscall_result(trace[1].old_u, cpu_id, va, range) && (entry_error ==> trace[1].old_u == pre)
        }
    } else if trace.len() == 0 {
        ret == entry_result
    } else {
        &&& mmap_2m_syscall_failure_trace(trace, cpu_id, va, range)
        &&& ret == mmap_2m_syscall_result(trace[1].old_u, cpu_id, va, range)
        &&& entry_error ==> trace[1].old_u == pre
    }
}

/// The user-visible behavior and the concrete kernel guarantees.
pub open spec fn mmap_2m_syscall_post(pre: KernelU, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType) -> bool {
    &&& mmap_2m_syscall_spec(pre, trace, cpu_id, va, range, ret)
    &&& ret is Success ==> mmap_2m_syscall_success_mapped(post, cpu_id, va, range)
}
} // verus!
