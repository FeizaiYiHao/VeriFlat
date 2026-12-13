use vstd::prelude::*;
use crate::*;

verus! {
/// Every 4K page of the `len` pages from `va` has a present, writable, executable 4K mapping in `mapping`.
pub open spec fn mmap_4k_mapping_range_mapped(mapping: Map<VAddr, MapEntry>, va: VAddr, len: usize) -> bool {
    forall|i: usize| #![trigger mapping.dom().contains(spec_va_add_range_4k(va, i))] i < len ==> {
        let mapped_va = spec_va_add_range_4k(va, i);
        &&& mapping.dom().contains(mapped_va)
        &&& mapping.spec_index(mapped_va).present
        &&& mapping.spec_index(mapped_va).write
        &&& !mapping.spec_index(mapped_va).execute_disable
    }
}

/// The requested range is mapped in the physical pagetable.
pub open spec fn mmap_4k_syscall_range_mapped(pagetable: WholePageTable, va: VAddr, len: usize) -> bool {
    mmap_4k_mapping_range_mapped(pagetable.mapping_4k(), va, len)
}

/// The result of `syscall_mmap_4k` from the state at entry, in the implementation's check order:
/// malformed arguments, a killed caller, less than four 4K quota per page, a range below the first user
/// L4 index, and then a range page covered by a 4K, 2M, or 1G leaf.
/// A cpu no longer Running or marked by a killer returns CpuIdle after the argument checks.
pub open spec fn mmap_4k_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    let pagetable = pre.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    let va_range = spec_va_range_4k(va, len);
    if len == 0 || len > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) { RetValueType::Error }
    else if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if thread.killed { RetValueType::ErrorThreadKilled }
    else if thread.quota_4k < 4 * len { RetValueType::ErrorNoQuota }
    else if !user_va_range(pre, va_range) { RetValueType::Error }
    else if forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> {
        let idx = spec_va2index(va_range.view().spec_index(j));
        &&& !pagetable.mapping_1g.dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
        &&& !pagetable.mapping_2m.dom().contains(spec_index2va((idx.0, idx.1, idx.2, 0)))
        &&& !pagetable.mapping_4k.dom().contains(va_range.view().spec_index(j))
    } { RetValueType::Success }
    else { RetValueType::ErrorVaInUse }
}

/// Publishing a leaf moves mmap progress to the next page with no directory installed.
pub open spec fn mmap_4k_progress_after_leaf(progress: Option<SyscallProgress>) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Mmap4k { range, mapped, directory: _, phase }) => Some(SyscallProgress::Mmap4k { range, mapped: (mapped + 1) as usize, directory: Map4kDirectory::None, phase }),
        _ => progress,
    }
}

/// The cpu runs a live thread of an existing container with no multi-step syscall in progress; to
/// read, the cpu and the thread are unlocked and its process's pagetable is not write-locked, and to
/// fill, the cpu and the thread are write-locked since the hold step and the pagetable is unlocked;
/// the range's existing 2M windows are unlocked, and to read every 2M window of the range exists; and
/// the thread has four 4K quota per page of a valid, non-empty user range none of whose VAs is covered
/// by a 4K, 2M, or 1G leaf.
#[verifier::opaque]
pub open spec fn mmap_4k_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4k, phase: Map4kPhase) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let pagetable = old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable is Some
    &&& !(phase is Filled)
    &&& phase is Read ==> cpu.lock_state is Unlocked && thread.lock_state is Unlocked && !(pagetable.lock_state is WriteLocked)
    &&& phase is Fill ==> cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && pagetable.lock_state is Unlocked
    &&& pagetable_range_windows_unlocked(pagetable.pagetable_window_locks, range)
    &&& phase is Read ==> pagetable_range_windows_exist(pagetable.pagetable_window_locks, range)
    &&& range.wf()
    &&& range.len > 0
    &&& user_va_range(old_u, range)
    &&& thread.quota_4k >= 4 * range.len
    &&& forall|i: int| #![trigger pagetable.mapping_4k.dom().contains(range.view().spec_index(i))] 0 <= i < range.len ==> !pagetable.mapping_4k.dom().contains(range.view().spec_index(i))
    &&& forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> {
        let idx = spec_va2index(range.view().spec_index(i));
        &&& !pagetable.mapping_2m.dom().contains(spec_index2va((idx.0, idx.1, idx.2, 0)))
        &&& !pagetable.mapping_1g.dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
    }
}

/// Entering write-locks the cpu and its running thread, which entering to fill already holds, with
/// the cpu inside its kernel step, read-locks the thread's pagetable to read or write-locks it to
/// fill, write-locks the range's existing 2M windows, and starts progress in that phase at the
/// first page.
#[verifier::opaque]
pub open spec fn mmap_4k_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, phase: Map4kPhase) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = SyscallProgress::Mmap4k { range, mapped: 0, directory: Map4kDirectory::None, phase };
    let table_lock = if phase is Read { pagetable.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } };
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU { lock_state: table_lock, pagetable_window_locks: pagetable_window_locks_after_locking_range(pagetable.pagetable_window_locks, range, cpu_id), ..pagetable }),
            ..process
        }),
        ..old_u
    })
}

/// The cpu runs a live thread of an existing container with no multi-step syscall in progress; the
/// cpu and the thread are unlocked, the thread's process has a pagetable, and the thread has four 4K
/// quota per page of a valid, non-empty user range.
#[verifier::opaque]
pub open spec fn mmap_4k_hold_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4k) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable is Some
    &&& range.wf()
    &&& range.len > 0
    &&& user_va_range(old_u, range)
    &&& thread.quota_4k >= 4 * range.len
}

/// Downgrading happens in the fill phase under the mmap locks with the pagetable write-locked and
/// every 2M window of the recorded range in place.
#[verifier::opaque]
pub open spec fn mmap_4k_downgrade_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let pagetable = old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is Mmap4k
    &&& progress->Mmap4k_phase is Fill
    &&& pagetable.lock_state is WriteLocked
    &&& pagetable_range_windows_exist(pagetable.pagetable_window_locks, progress->Mmap4k_range)
}

/// Downgrading turns the pagetable's write lock into a read lock and moves progress to the filled
/// phase with no directory installed.
#[verifier::opaque]
pub open spec fn mmap_4k_downgrade_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let progress = thread.syscall_progress->Some_0;
    let new_progress = SyscallProgress::Mmap4k { range: progress->Mmap4k_range, mapped: progress->Mmap4k_mapped, directory: Map4kDirectory::None, phase: Map4kPhase::Filled };
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { lock_state: process.pagetable->Some_0.lock_state.with_reader(cpu_id), ..process.pagetable->Some_0 }), ..process }),
        ..old_u
    })
}

/// A leaf step maps the next unmapped VA of the recorded range under the three mmap locks, outside
/// the fill phase.
#[verifier::opaque]
pub open spec fn mmap_4k_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap4k_range.view().spec_index(progress->Mmap4k_mapped as int);
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is Mmap4k
    &&& !(progress->Mmap4k_phase is Fill)
    &&& progress->Mmap4k_mapped < progress->Mmap4k_range.len
    &&& thread.quota_4k >= 1
    &&& !old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.mapping_4k.dom().contains(va)
}

/// A leaf step consumes one 4K quota of the thread and publishes a present, writable, executable mapping, owned by the thread's
/// container, of a frame that no other mapping reaches, no 2M or 1G frame contains, and no translation a cpu may use right now or
/// IOTLB translation names.
#[verifier::opaque]
pub open spec fn mmap_4k_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let leaf_va = progress->Mmap4k_range.view().spec_index(progress->Mmap4k_mapped as int);
    let entry = new_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.mapping_4k.spec_index(leaf_va);
    &&& entry.present
    &&& entry.write
    &&& !entry.execute_disable
    &&& entry.owning_container.view() == thread.owning_container
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.dom().contains(va)
        ==> old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.spec_index(va).addr != entry.addr
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).iommu_table is Some && old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.dom().contains(va)
        ==> old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.spec_index(va).addr != entry.addr
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.dom().contains(va)
        ==> !(old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va).addr <= entry.addr < old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va).addr + 0x200000)
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.dom().contains(va)
        ==> !(old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va).addr <= entry.addr < old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va).addr + 0x40000000)
    &&& kernel_u_no_current_translation_overlaps_frame(old_u, PageSize::SZ4k, entry.addr)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: mmap_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { mapping_4k: pagetable.mapping_4k.insert(leaf_va, entry), ..pagetable }), ..process }),
        ..old_u
    })
}

/// Exiting happens outside the fill phase with the cpu reading its thread's pagetable after every page of the recorded range
/// has been mapped.
#[verifier::opaque]
pub open spec fn mmap_4k_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& progress is Mmap4k
    &&& !(progress->Mmap4k_phase is Fill)
    &&& progress->Mmap4k_mapped == progress->Mmap4k_range.len
    &&& progress->Mmap4k_directory is None
}

/// Exiting clears mmap progress, unlocks the cpu, its running thread, and the recorded range's 2M
/// windows, returns the cpu to its trap path, and drops the cpu's read hold on the thread's pagetable,
/// which other readers may still hold.
#[verifier::opaque]
pub open spec fn mmap_4k_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let table_lock = pagetable.lock_state.without_reader(cpu_id);
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: table_lock, pagetable_window_locks: pagetable_window_locks_after_unlocking_range(pagetable.pagetable_window_locks, thread.syscall_progress->Some_0->Mmap4k_range), ..pagetable
            }),
            ..process
        }),
        ..old_u
    })
}

/// A step inside the mmap loop installs one directory page, downgrades the pagetable lock, or
/// publishes one leaf.
#[verifier::opaque]
pub open spec fn mmap_4k_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| mmap_4k_directory_step_pre(step.old_u, cpu_id) && mmap_4k_directory_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_4k_downgrade_step_pre(step.old_u, cpu_id) && mmap_4k_downgrade_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_4k_leaf_step_pre(step.old_u, cpu_id) && mmap_4k_leaf_step(step.old_u, step.new_u, cpu_id)
}

/// The partial trace after holding: the single hold step.
#[verifier::opaque]
pub open spec fn mmap_4k_trace_after_hold(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k) -> bool {
    &&& trace.len() == 1
    &&& mmap_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, range)
    &&& mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
}

/// The partial trace after entering in `phase`: the enter step, preceded by the hold step when
/// entering to fill.
#[verifier::opaque]
pub open spec fn mmap_4k_trace_after_enter(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k, phase: Map4kPhase) -> bool {
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    &&& trace.len() == enter_idx + 1
    &&& phase is Fill ==> mmap_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, range) && mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_4k_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, range, phase)
    &&& mmap_4k_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, range, phase)
}

/// The partial trace after mapping the range: the partial trace after entering in `phase` followed by
/// one directory, downgrade, or leaf step per recorded mutation.
#[verifier::opaque]
pub open spec fn mmap_4k_trace_after_middle(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k, phase: Map4kPhase) -> bool {
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    // [hold +] enter + per page one leaf and at most three directories (L4, L3, L2) + at most one downgrade
    &&& enter_idx + range.len + 1 <= trace.len()
    &&& phase is Fill ==> mmap_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, range) && mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_4k_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, range, phase)
    &&& mmap_4k_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, range, phase)
    &&& forall|j: int| #![trigger trace.spec_index(j)] enter_idx < j < trace.len() ==> mmap_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The full trace of a successful mmap entering in `phase`: one enter step to read, or a hold step and
/// an enter step to fill; one directory, downgrade, or leaf step per recorded mutation; and one exit step.
#[verifier::opaque]
pub open spec fn mmap_4k_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize, phase: Map4kPhase) -> bool {
    let va_range = spec_va_range_4k(va, len);
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    // at least: the hold step when filling, enter, one leaf step per page, and exit
    &&& enter_idx + len + 2 <= trace.len()
    &&& phase is Fill ==> mmap_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, va_range) && mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_4k_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, va_range, phase)
    &&& mmap_4k_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, va_range, phase)
    &&& forall|j: int| #![trigger trace.spec_index(j)] enter_idx < j < trace.len() - 1 ==> mmap_4k_middle_step(trace.spec_index(j), cpu_id)
    &&& mmap_4k_exit_step_pre(trace.last().old_u, cpu_id)
    &&& mmap_4k_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The nonempty trace of a failed mmap: the hold step after reading found a 2M window of the range
/// missing, and the release step after the fill section rejected the range.
#[verifier::opaque]
pub open spec fn mmap_4k_syscall_failure_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    &&& trace.len() == 2
    &&& mmap_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, spec_va_range_4k(va, len))
    &&& mmap_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& mmap_release_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& mmap_release_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// The result, deciding snapshot, trace, and visible mappings of an anonymous 4K mmap.
pub open spec fn mmap_4k_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType) -> bool {
    let entry_result = mmap_4k_syscall_result(pre, cpu_id, va, range);
    let entry_error = !(entry_result is Success) && !(entry_result is ErrorVaInUse);
    if ret is Success {
        let process = post.cpu_array[cpu_id as int].current_process;
        let pagetable = post.process_map[process->Some_0].pagetable;
        &&& {
            ||| mmap_4k_syscall_trace(trace, cpu_id, va, range, Map4kPhase::Read) && ret == mmap_4k_syscall_result(trace[0].old_u, cpu_id, va, range) && (entry_error ==> trace[0].old_u == pre)
            ||| mmap_4k_syscall_trace(trace, cpu_id, va, range, Map4kPhase::Fill) && ret == mmap_4k_syscall_result(trace[1].old_u, cpu_id, va, range) && (entry_error ==> trace[1].old_u == pre)
        }
        &&& process is Some
        &&& post.process_map.dom().contains(process->Some_0)
        &&& pagetable is Some
        &&& mmap_4k_mapping_range_mapped(pagetable->Some_0.mapping_4k, va, range)
    } else if trace.len() == 0 {
        ret == entry_result
    } else {
        &&& mmap_4k_syscall_failure_trace(trace, cpu_id, va, range)
        &&& ret == mmap_4k_syscall_result(trace[1].old_u, cpu_id, va, range)
        &&& entry_error ==> trace[1].old_u == pre
    }
}

/// The user-visible syscall behavior and the physical success guarantee at return.
pub open spec fn mmap_4k_syscall_post(pre: KernelU, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType) -> bool {
    &&& mmap_4k_syscall_spec(pre, kernel_k_to_kernel_u(*post), trace, cpu_id, va, range, ret)
    &&& ret is Success ==> mmap_4k_syscall_success_mapped(post, cpu_id, va, range)
}

/// A successful mmap maps every page of the requested range in the current process's pagetable.
pub open spec fn mmap_4k_syscall_success_mapped(post: &KernelK, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    let current_process = post.cpu_arr.spec_index(cpu_id).view().view().view().current_process;
    let pt_ptr = post.prc_mp.spec_index(current_process->Some_0).view().pagetable;
    &&& len > 0
    &&& va_4k_valid(va)
    &&& current_process is Some
    &&& post.pt_mp.dom().contains(pt_ptr)
    &&& mmap_4k_syscall_range_mapped(whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr), va, len)
}
} // verus!
