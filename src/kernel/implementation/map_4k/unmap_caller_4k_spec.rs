use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::unmap_4k_spec::*;

verus! {
/// The cpu, its running thread, and the thread's recorded caller of the same container are write-locked, the caller is still blocked
/// by the page-fault entry, the page table of the caller's process is locked in either mode, and the running thread records a syscall
/// in progress.
pub open spec fn caller_process_pagetable_op_in_progress(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = u.thread_map.spec_index(thrd_ptr);
    let caller_thread = u.thread_map.spec_index(thread.caller->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thread is Some
    &&& u.thread_map.dom().contains(thrd_ptr)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.caller is Some
    &&& u.thread_map.dom().contains(thread.caller->Some_0)
    &&& caller_thread.lock_state is WriteLocked
    &&& caller_thread.state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    &&& caller_thread.owning_container == thread.owning_container
    &&& u.process_map.dom().contains(caller_thread.owning_proc)
    &&& u.process_map.spec_index(caller_thread.owning_proc).pagetable is Some
    &&& !(u.process_map.spec_index(caller_thread.owning_proc).pagetable->Some_0.lock_state is Unlocked)
}

/// A leaf step clears the next VA of the recorded range, which is still mapped to RAM in the caller's process, before the flush.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let mapping = old_u.process_map.spec_index(old_u.thread_map.spec_index(thread.caller->Some_0).owning_proc).pagetable->Some_0.mapping_4k;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->UnmapCaller4k_range.view().spec_index(progress->UnmapCaller4k_unmapped as int);
    &&& caller_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is UnmapCaller4k
    &&& progress->UnmapCaller4k_unmapped < progress->UnmapCaller4k_range.len
    &&& !progress->UnmapCaller4k_flushed
    &&& mapping.dom().contains(va)
    &&& !mapping.spec_index(va).is_io
}

/// A leaf step removes the next VA of the recorded range from the user mapping of the caller's process and advances the progress.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_prc_ptr = old_u.thread_map.spec_index(thread.caller->Some_0).owning_proc;
    let process = old_u.process_map.spec_index(caller_prc_ptr);
    let pagetable = process.pagetable->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let range = progress->UnmapCaller4k_range;
    let unmapped = progress->UnmapCaller4k_unmapped;
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::UnmapCaller4k { range, unmapped: (unmapped + 1) as usize, flushed: false }), ..thread }),
        process_map: old_u.process_map.insert(caller_prc_ptr, ProcessU { pagetable: Some(PageTableU { mapping_4k: pagetable.mapping_4k.remove(range.view().spec_index(unmapped as int)), ..pagetable }), ..process }),
        ..old_u
    })
}

/// A flush step runs after every recorded VA has been cleared and before the flush is recorded, while the thread's container exists.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_flush_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    &&& caller_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& old_u.container_map.dom().contains(thread.owning_container)
    &&& progress is UnmapCaller4k
    &&& progress->UnmapCaller4k_unmapped == progress->UnmapCaller4k_range.len
    &&& !progress->UnmapCaller4k_flushed
}

/// A TLB flush step takes or keeps this cpu's read hold on the cpu set of the thread's container, which no cpu write-holds, and
/// flushes the PCID of the caller's process on at most one cpu of that container (`kernel_u_cpu_tlb_pcid_flushed`). Which cpus flush
/// depends on their hardware cr3/pcid words, which U does not show, so the step does not say when a cpu flushes.
#[verifier::opaque]
pub open spec fn caller_process_tlb_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let pcid = old_u.process_map.spec_index(old_u.thread_map.spec_index(thread.caller->Some_0).owning_proc).pcid;
    let container = old_u.container_map.spec_index(thread.owning_container);
    let locked = KernelU { container_map: old_u.container_map.insert(thread.owning_container, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(cpu_id), ..container }), ..old_u };
    &&& !(container.cpu_set_lock is WriteLocked)
    &&& new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, new_u, pcid, Some(thread.owning_container))
}

/// A per-address TLB flush step takes or keeps this cpu's read hold on the cpu set of the thread's container, which no cpu
/// write-holds, and every TLB entry it changes is a flush of the `len` pages from `start_va`, 4K or 2M apart by `stride_2m`, under the
/// PCID of the caller's process on that entry's cpu, which changes no other entry. As for the whole-PCID step, U cannot say which
/// cpus flush.
#[verifier::opaque]
pub open spec fn caller_process_tlb_va_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, start_va: VAddr, len: usize, stride_2m: bool) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let pcid = old_u.process_map.spec_index(old_u.thread_map.spec_index(thread.caller->Some_0).owning_proc).pcid;
    let container = old_u.container_map.spec_index(thread.owning_container);
    let locked = KernelU { container_map: old_u.container_map.insert(thread.owning_container, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(cpu_id), ..container }), ..old_u };
    &&& !(container.cpu_set_lock is WriteLocked)
    &&& new_u == locked || ({
        &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..locked })
        &&& locked.cpu_tlb.dom().subset_of(new_u.cpu_tlb.dom())
        &&& forall|key: (CpuId, Pcid)| #![trigger new_u.cpu_tlb.dom().contains(key)]
            new_u.cpu_tlb.dom().contains(key) && !(locked.cpu_tlb.dom().contains(key) && locked.cpu_tlb.spec_index(key) == new_u.cpu_tlb.spec_index(key))
                ==> key.1 == pcid && kernel_u_cpu_tlb_va_flushed(locked, new_u, key.0, pcid, start_va, len, stride_2m, thread.owning_container)
    })
}

/// Recording the flush changes the progress and releases this cpu's read hold on the cpu set of the thread's container.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_record_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let progress = thread.syscall_progress->Some_0;
    let container = old_u.container_map.spec_index(thread.owning_container);
    &&& container.cpu_set_lock.read_held_by(cpu_id)
    &&& new_u == (KernelU {
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU {
            syscall_progress: Some(SyscallProgress::UnmapCaller4k { range: progress->UnmapCaller4k_range, unmapped: progress->UnmapCaller4k_unmapped, flushed: true }), ..thread
        }),
        container_map: old_u.container_map.insert(thread.owning_container, ContainerU { cpu_set_lock: container.cpu_set_lock.without_reader(cpu_id), ..container }),
        ..old_u
    })
}

/// A refund step, and the exit step, run after every page of the recorded range has been cleared and the flush has been recorded.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_refund_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let progress = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).syscall_progress->Some_0;
    &&& caller_process_pagetable_op_in_progress(old_u, cpu_id)
    &&& progress is UnmapCaller4k
    &&& progress->UnmapCaller4k_unmapped == progress->UnmapCaller4k_range.len
    &&& progress->UnmapCaller4k_flushed
}

/// A step inside a caller unmap clears one leaf, flushes on one cpu the PCID of the caller's process or, for a range of at most
/// `TLB_FLUSH_VA_RANGE_MAX_PAGES_4K` pages, the range's addresses, records the flush, or refunds 4K quota to the running thread's
/// container chain or the running thread (`unmap_4k_refund_step`).
#[verifier::opaque]
pub open spec fn unmap_caller_4k_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let thread = step.old_u.thread_map.spec_index(step.old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let range = thread.syscall_progress->Some_0->UnmapCaller4k_range;
    ||| unmap_caller_4k_leaf_step_pre(step.old_u, cpu_id) && unmap_caller_4k_leaf_step(step.old_u, step.new_u, cpu_id)
    ||| unmap_caller_4k_flush_step_pre(step.old_u, cpu_id) && TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < range.len && caller_process_tlb_flush_step(step.old_u, step.new_u, cpu_id)
    ||| unmap_caller_4k_flush_step_pre(step.old_u, cpu_id) && range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_4K
        && caller_process_tlb_va_flush_step(step.old_u, step.new_u, cpu_id, range.start, range.len, false)
    ||| unmap_caller_4k_flush_step_pre(step.old_u, cpu_id) && unmap_caller_4k_record_flush_step(step.old_u, step.new_u, cpu_id)
    ||| unmap_caller_4k_refund_step_pre(step.old_u, cpu_id) && unmap_4k_refund_step(step.old_u, step.new_u, cpu_id)
}
} // verus!
