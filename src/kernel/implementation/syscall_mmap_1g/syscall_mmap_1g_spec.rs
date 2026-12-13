use vstd::prelude::*;
use crate::*;

verus! {
/// Every 1G page of the `len` pages from `va` has a present, writable, executable 1G mapping in `pagetable`.
pub open spec fn mmap_1g_syscall_range_mapped(pagetable: WholePageTable, va: VAddr, len: usize) -> bool {
    let range = spec_va_range_1g(va, len);
    forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < len ==> {
        let mapped_va = range.view().spec_index(j);
        &&& pagetable.mapping_1g().dom().contains(mapped_va)
        &&& pagetable.mapping_1g().spec_index(mapped_va).present
        &&& pagetable.mapping_1g().spec_index(mapped_va).write
        &&& !pagetable.mapping_1g().spec_index(mapped_va).execute_disable
    }
}

/// No 1G leaf maps the 1G page at `va`, and no 2M or 4K leaf maps a VA inside it.
pub open spec fn mmap_1g_page_unmapped(pagetable: PageTableU, va: VAddr) -> bool {
    let idx = spec_va2index(va);
    &&& !pagetable.mapping_1g.dom().contains(va)
    &&& forall|l2i: L2Index| #![trigger pagetable.mapping_2m.dom().contains(spec_index2va((idx.0, idx.1, l2i, 0)))] pei_valid(l2i)
        ==> !pagetable.mapping_2m.dom().contains(spec_index2va((idx.0, idx.1, l2i, 0)))
    &&& forall|l2i: L2Index, l1i: L1Index| #![trigger pagetable.mapping_4k.dom().contains(spec_index2va((idx.0, idx.1, l2i, l1i)))] pei_valid(l2i) && pei_valid(l1i)
        ==> !pagetable.mapping_4k.dom().contains(spec_index2va((idx.0, idx.1, l2i, l1i)))
}

/// The result of `syscall_mmap_1g` from the state at entry, in the implementation's check order: malformed arguments, a cpu no longer
/// Running or marked by a killer, a killed caller, less than one 1G quota and one 4K quota per page, a range below the first user L4
/// index, and then a range with a 1G page that a 1G leaf maps or that contains a 2M or 4K leaf.
pub open spec fn mmap_1g_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize) -> RetValueType {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    let pagetable = pre.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    let va_range = spec_va_range_1g(va, len);
    if len == 0 || len > usize::MAX / 0x40000000 || !spec_va_1g_valid(va) || va >= usize::MAX - len * 0x40000000 || !spec_va_1g_range_valid(va, len) { RetValueType::Error }
    else if !(cpu.state is Running) || cpu.killed { RetValueType::CpuIdle }
    else if thread.killed { RetValueType::ErrorThreadKilled }
    else if thread.quota_1g < len || thread.quota_4k < len { RetValueType::ErrorNoQuota }
    else if !user_va_range(pre, va_range.covering_4k_range()) { RetValueType::Error }
    else if forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> mmap_1g_page_unmapped(pagetable, va_range.view().spec_index(j)) { RetValueType::Success }
    else { RetValueType::ErrorVaInUse }
}

/// Publishing a leaf moves mmap progress to the next page with no directory installed.
pub open spec fn mmap_1g_progress_after_leaf(progress: Option<SyscallProgress>) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Mmap1g { range, mapped, directory: _, hidden, flushed }) => Some(SyscallProgress::Mmap1g { range, mapped: (mapped + 1) as usize, directory: false, hidden, flushed }),
        _ => progress,
    }
}

/// The cpu runs a live thread of an existing container with no multi-step syscall in progress; the cpu, the thread, and the pagetable
/// of the thread's process are unlocked; and the thread has one 1G quota and one 4K quota per page of a valid, non-empty user range
/// none of whose 1G pages is mapped by a 1G leaf or contains a 2M or 4K leaf.
#[verifier::opaque]
pub open spec fn mmap_1g_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange1g) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& process.pagetable is Some
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& pagetable.lock_state is Unlocked
    &&& range.wf()
    &&& range.len > 0
    &&& user_va_range(old_u, range.covering_4k_range())
    &&& thread.quota_1g >= range.len
    &&& thread.quota_4k >= range.len
    &&& forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> mmap_1g_page_unmapped(pagetable, range.view().spec_index(i))
}

/// Entering write-locks the cpu, with the cpu inside its kernel step, its running thread, and the thread's pagetable, and starts progress at the first page.
#[verifier::opaque]
pub open spec fn mmap_1g_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange1g) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let progress = SyscallProgress::Mmap1g { range, mapped: 0, directory: false, hidden: false, flushed: false };
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.pagetable->Some_0 }), ..process
        }),
        ..old_u
    })
}

/// Hiding L3 entries of the range that link an L2 page happens under the three mmap locks before the first leaf and before the flush is recorded.
#[verifier::opaque]
pub open spec fn mmap_1g_hide_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is Mmap1g
    &&& progress->Mmap1g_mapped == 0
    &&& !progress->Mmap1g_flushed
}

/// Hiding drops from the table's window locks every window under one 1G page of the range and no other window, keeps every other window with its lock state,
/// records the hide in progress, and changes nothing else.
#[verifier::opaque]
pub open spec fn mmap_1g_hide_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let range = progress->Mmap1g_range;
    let new_progress = SyscallProgress::Mmap1g { range, mapped: progress->Mmap1g_mapped, directory: progress->Mmap1g_directory, hidden: true, flushed: progress->Mmap1g_flushed };
    let new_locks = new_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.pagetable_window_locks;
    &&& new_locks.dom().subset_of(pagetable.pagetable_window_locks.dom())
    &&& forall|w: WindowVa| #![trigger pagetable.pagetable_window_locks.dom().contains(w)] pagetable.pagetable_window_locks.dom().contains(w)
        && !range.view().contains(spec_index2va((w.l4i(), w.l3i(), 0, 0))) ==> new_locks.dom().contains(w)
    &&& forall|w: WindowVa| #![trigger new_locks.dom().contains(w)] new_locks.dom().contains(w) ==> new_locks.spec_index(w) == pagetable.pagetable_window_locks.spec_index(w)
    &&& forall|wi: WindowVa, wj: WindowVa| #![trigger pagetable.pagetable_window_locks.dom().contains(wi), pagetable.pagetable_window_locks.dom().contains(wj)]
        pagetable.pagetable_window_locks.dom().contains(wi) && !new_locks.dom().contains(wi) && pagetable.pagetable_window_locks.dom().contains(wj)
            ==> new_locks.dom().contains(wj) == (wj.l4i() != wi.l4i() || wj.l3i() != wi.l3i())
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { pagetable_window_locks: new_locks, ..pagetable }), ..process }),
        ..old_u
    })
}

/// Flushing the TLBs once after the hide and recording that flush happen under the three mmap locks before the first leaf and before the flush is recorded, in an existing container.
// The flush and its record share this pre: the steps differ by their bodies.
#[verifier::opaque]
pub open spec fn mmap_1g_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& progress is Mmap1g
    &&& progress->Mmap1g_mapped == 0
    &&& progress->Mmap1g_hidden
    &&& !progress->Mmap1g_flushed
}

/// Recording the flush, while this cpu read-holds the cpu set of the thread's container, releases that read hold and marks the hidden L3 entries of the range flushed from every cpu, and changes nothing else.
#[verifier::opaque]
pub open spec fn mmap_1g_record_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let container = old_u.container_map.spec_index(thread.owning_container);
    let progress = thread.syscall_progress->Some_0;
    let new_progress = SyscallProgress::Mmap1g { range: progress->Mmap1g_range, mapped: progress->Mmap1g_mapped, directory: progress->Mmap1g_directory, hidden: progress->Mmap1g_hidden, flushed: true };
    &&& container.cpu_set_lock.read_held_by(cpu_id)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..thread }),
        container_map: old_u.container_map.insert(thread.owning_container, ContainerU { cpu_set_lock: container.cpu_set_lock.without_reader(cpu_id), ..container }),
        ..old_u
    })
}

/// Reclaiming an L1 or L2 page under a hidden L3 entry happens under the three mmap locks before the first leaf, after the flush was recorded, in an existing container.
#[verifier::opaque]
pub open spec fn mmap_1g_reclaim_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& progress is Mmap1g
    &&& progress->Mmap1g_mapped == 0
    &&& progress->Mmap1g_flushed
}

/// A leaf step maps the next page of the recorded range, which no 1G leaf maps and which contains no 2M or 4K leaf, under the three
/// mmap locks.
#[verifier::opaque]
pub open spec fn mmap_1g_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap1g_range.view().spec_index(progress->Mmap1g_mapped as int);
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is Mmap1g
    &&& progress->Mmap1g_mapped < progress->Mmap1g_range.len
    &&& thread.quota_1g >= 1
    &&& mmap_1g_page_unmapped(old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0, va)
}

/// A leaf step consumes one 1G quota of the thread and publishes a present, writable, executable 1G mapping, owned by the thread's
/// container, of a frame that no other 1G mapping reaches, that contains no 2M, 4K, or IOMMU 4K frame, and that no translation a cpu
/// may use right now or IOTLB translation names.
#[verifier::opaque]
pub open spec fn mmap_1g_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let leaf_va = progress->Mmap1g_range.view().spec_index(progress->Mmap1g_mapped as int);
    let entry = new_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.mapping_1g.spec_index(leaf_va);
    &&& entry.present
    &&& entry.write
    &&& !entry.execute_disable
    &&& entry.owning_container.view() == thread.owning_container
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.dom().contains(va)
        ==> old_u.process_map.spec_index(p).pagetable->Some_0.mapping_1g.spec_index(va).addr != entry.addr
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.dom().contains(va)
        ==> !(entry.addr <= old_u.process_map.spec_index(p).pagetable->Some_0.mapping_2m.spec_index(va).addr < entry.addr + 0x40000000)
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).pagetable is Some && old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.dom().contains(va)
        ==> !(entry.addr <= old_u.process_map.spec_index(p).pagetable->Some_0.mapping_4k.spec_index(va).addr < entry.addr + 0x40000000)
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.spec_index(va)]
        old_u.process_map.dom().contains(p) && old_u.process_map.spec_index(p).iommu_table is Some && old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.dom().contains(va)
        ==> !(entry.addr <= old_u.process_map.spec_index(p).iommu_table->Some_0.mapping_4k.spec_index(va).addr < entry.addr + 0x40000000)
    &&& kernel_u_no_current_translation_overlaps_frame(old_u, PageSize::SZ1g, entry.addr)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { quota_1g: (thread.quota_1g - 1) as usize, syscall_progress: mmap_1g_progress_after_leaf(thread.syscall_progress), ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU { pagetable: Some(PageTableU { mapping_1g: pagetable.mapping_1g.insert(leaf_va, entry), ..pagetable }), ..process }),
        ..old_u
    })
}

/// Exiting happens under the three mmap locks, this cpu write-holding the pagetable, after every page of the recorded range has been mapped.
#[verifier::opaque]
pub open spec fn mmap_1g_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& current_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& progress is Mmap1g
    &&& progress->Mmap1g_mapped == progress->Mmap1g_range.len
    &&& !progress->Mmap1g_directory
}

/// Exiting clears mmap progress, unlocks the cpu, its running thread, and the thread's pagetable, and returns the cpu to its trap path.
#[verifier::opaque]
pub open spec fn mmap_1g_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let process = old_u.process_map.spec_index(thread.owning_proc);
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU { lock_state: LockStateU::Unlocked, ..process.pagetable->Some_0 }), ..process
        }),
        ..old_u
    })
}

/// A step inside the mmap loop hides L3 entries of the range that link an L2 page, flushes the TLBs after the hides, records the flush, credits one reclaimed L1 or L2 page's 4K quota to a single container, the thread's container or one of its ancestors, installs one L3 directory page, or
/// publishes one leaf.
#[verifier::opaque]
pub open spec fn mmap_1g_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let thread = step.old_u.thread_map.spec_index(step.old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    ||| mmap_1g_hide_step_pre(step.old_u, cpu_id) && mmap_1g_hide_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_1g_flush_step_pre(step.old_u, cpu_id) && current_process_tlb_flush_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_1g_flush_step_pre(step.old_u, cpu_id) && mmap_1g_record_flush_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_1g_reclaim_step_pre(step.old_u, cpu_id) && kernel_u_container_quota_4k_increased(step.old_u, step.new_u, thread.owning_container)
    ||| mmap_1g_directory_step_pre(step.old_u, cpu_id) && mmap_1g_directory_step(step.old_u, step.new_u, cpu_id)
    ||| mmap_1g_leaf_step_pre(step.old_u, cpu_id) && mmap_1g_leaf_step(step.old_u, step.new_u, cpu_id)
}

/// The partial trace after entering: the single enter step.
#[verifier::opaque]
pub open spec fn mmap_1g_trace_after_enter(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange1g) -> bool {
    &&& trace.len() == 1
    &&& mmap_1g_enter_step_pre(trace.spec_index(0).old_u, cpu_id, range)
    &&& mmap_1g_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, range)
}

/// The partial trace after mapping the range: the enter step followed by one middle step per recorded mutation: one hide, 513
/// reclaimed table pages, and one directory page per page, one TLB flush per cpu and its record, and one leaf per page.
#[verifier::opaque]
pub open spec fn mmap_1g_trace_after_middle(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange1g) -> bool {
    &&& range.len + 1 <= trace.len()
    &&& mmap_1g_enter_step_pre(trace.spec_index(0).old_u, cpu_id, range)
    &&& mmap_1g_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() ==> mmap_1g_middle_step(trace.spec_index(j), cpu_id)
}

/// The full trace of a successful mmap: one enter step, one middle step per recorded mutation, and one exit step.
#[verifier::opaque]
pub open spec fn mmap_1g_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    let va_range = spec_va_range_1g(va, len);
    // at least: enter, one leaf step per page, and exit
    &&& len + 2 <= trace.len()
    &&& mmap_1g_enter_step_pre(trace.spec_index(0).old_u, cpu_id, va_range)
    &&& mmap_1g_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, va_range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() - 1 ==> mmap_1g_middle_step(trace.spec_index(j), cpu_id)
    &&& mmap_1g_exit_step_pre(trace.last().old_u, cpu_id)
    &&& mmap_1g_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// A successful mmap maps every page of the requested range in the current process's pagetable.
pub open spec fn mmap_1g_syscall_success_mapped(post: &KernelK, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    let prc_ptr = post.cpu_arr.spec_index(cpu_id).view().view().view().current_process->Some_0;
    let pt_ptr = post.prc_mp.spec_index(prc_ptr).view().pagetable;
    &&& len > 0
    &&& va_1g_valid(va)
    &&& post.pt_mp.dom().contains(pt_ptr)
    &&& mmap_1g_syscall_range_mapped(whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr), va, len)
}

/// The syscall result and recorded user-visible steps.
pub open spec fn mmap_1g_syscall_spec(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize, ret: RetValueType) -> bool {
    &&& ret == mmap_1g_syscall_result(pre, cpu_id, va, len)
    &&& !(ret is Success) ==> trace.len() == 0
    &&& ret is Success ==> mmap_1g_syscall_trace(trace, cpu_id, va, len)
}

/// The user-visible behavior and the concrete kernel guarantees.
pub open spec fn mmap_1g_syscall_post(pre: KernelU, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize, ret: RetValueType) -> bool {
    &&& mmap_1g_syscall_spec(pre, trace, cpu_id, va, len, ret)
    &&& ret is Success ==> mmap_1g_syscall_success_mapped(post, cpu_id, va, len)
}
} // verus!
