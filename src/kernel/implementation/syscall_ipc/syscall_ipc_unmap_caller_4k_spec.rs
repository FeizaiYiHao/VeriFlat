use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;

verus! {
/// The result of `syscall_unmap_caller_4k` from the state at entry, in the implementation's check order: malformed arguments, the
/// rejections of `page_fault_caller_entry_result`, and then a range below the first user L4 index or with a page that has no 4K mapping
/// in the caller's process or maps device memory, which is refused as a whole.
pub open spec fn unmap_caller_4k_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize) -> RetValueType {
    let thread = pre.thread_map.spec_index(pre.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let mapping = pre.process_map.spec_index(pre.thread_map.spec_index(thread.caller->Some_0).owning_proc).pagetable->Some_0.mapping_4k;
    let va_range = spec_va_range_4k(va, len);
    if len == 0 || len > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) { RetValueType::Error }
    else if page_fault_caller_entry_result(pre, cpu_id) is Some { page_fault_caller_entry_result(pre, cpu_id)->Some_0 }
    else if user_va_range(pre, va_range) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> mapping.dom().contains(va_range.view().spec_index(j)) && !mapping.spec_index(va_range.view().spec_index(j)).is_io {
        RetValueType::Success
    } else { RetValueType::Error }
}

/// The cpu runs a live thread whose recorded caller is blocked by the page-fault entry; the cpu, the thread, and the caller are
/// unlocked; no thread write-holds the caller's page table; every 2M window of the range exists and is unlocked; and every VA of the
/// valid, non-empty user range is mapped to RAM in the caller's process.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4k) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let caller_thread = old_u.thread_map.spec_index(thread.caller->Some_0);
    let pagetable = old_u.process_map.spec_index(caller_thread.owning_proc).pagetable->Some_0;
    &&& page_fault_caller_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& caller_thread.lock_state is Unlocked
    &&& !(pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(pagetable.pagetable_window_locks, range)
    &&& pagetable_range_windows_exist(pagetable.pagetable_window_locks, range)
    &&& range.wf()
    &&& range.len > 0
    &&& user_va_range(old_u, range)
    &&& forall|i: int| #![trigger pagetable.mapping_4k.dom().contains(range.view().spec_index(i))] 0 <= i < range.len
        ==> pagetable.mapping_4k.dom().contains(range.view().spec_index(i)) && !pagetable.mapping_4k.spec_index(range.view().spec_index(i)).is_io
}

/// Entering write-locks the cpu, which enters its kernel step, its running thread, and the thread's recorded caller, read-locks the
/// caller's page table, write-locks the existing 2M windows of the range, and starts the progress at the first page.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let process = old_u.process_map.spec_index(caller_thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let progress = SyscallProgress::UnmapCaller4k { range, unmapped: 0, flushed: false };
    let windows = pagetable_window_locks_after_locking_range(pagetable.pagetable_window_locks, range, cpu_id);
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        process_map: old_u.process_map.insert(caller_thread.owning_proc, ProcessU { pagetable: Some(PageTableU { lock_state: pagetable.lock_state.with_reader(cpu_id), pagetable_window_locks: windows, ..pagetable }), ..process }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread })
            .insert(caller_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller_thread }),
        ..old_u
    })
}

/// Exiting clears the progress, unlocks the cpu, which leaves its kernel step for its trap path, its running thread, the thread's
/// recorded caller, and the existing 2M windows of the recorded range, and, with this cpu read-holding the caller's page table,
/// drops that read hold.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let process = old_u.process_map.spec_index(caller_thread.owning_proc);
    let pagetable = process.pagetable->Some_0;
    let windows = pagetable_window_locks_after_unlocking_range(pagetable.pagetable_window_locks, thread.syscall_progress->Some_0->UnmapCaller4k_range);
    &&& pagetable.lock_state.read_held_by(cpu_id)
    &&& new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        process_map: old_u.process_map.insert(caller_thread.owning_proc, ProcessU { pagetable: Some(PageTableU { lock_state: pagetable.lock_state.without_reader(cpu_id), pagetable_window_locks: windows, ..pagetable }), ..process }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread })
            .insert(caller_thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..caller_thread }),
        ..old_u
    })
}

/// The partial trace after entering: the single enter step.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_trace_after_enter(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k) -> bool {
    &&& trace.len() == 1
    &&& unmap_caller_4k_enter_step_pre(trace.spec_index(0).old_u, cpu_id, range)
    &&& unmap_caller_4k_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, range)
}

/// The partial trace after unmapping the range: the enter step followed by one step per cleared leaf, flushed cpu TLB, recorded flush,
/// or quota refund.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_trace_after_middle(trace: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k) -> bool {
    // enter + one leaf per page + at most one TLB flush per cpu + the recorded flush + one refund per container of the running
    // thread's chain, at most MAX_CONTAINER_TREE_DEPTH + 1
    &&& range.len + 2 <= trace.len()
    &&& unmap_caller_4k_enter_step_pre(trace.spec_index(0).old_u, cpu_id, range)
    &&& unmap_caller_4k_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() ==> unmap_caller_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The full trace of a successful caller unmap: one enter step; one step per cleared leaf, flushed cpu TLB, recorded flush, or quota
/// refund; and one exit step.
#[verifier::opaque]
pub open spec fn unmap_caller_4k_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize) -> bool {
    let va_range = spec_va_range_4k(va, len);
    // at least: enter + one leaf step per page + the recorded flush + exit
    &&& len + 3 <= trace.len()
    &&& unmap_caller_4k_enter_step_pre(trace.spec_index(0).old_u, cpu_id, va_range)
    &&& unmap_caller_4k_enter_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id, va_range)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() - 1 ==> unmap_caller_4k_middle_step(trace.spec_index(j), cpu_id)
    &&& unmap_caller_4k_refund_step_pre(trace.last().old_u, cpu_id)
    &&& unmap_caller_4k_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The user-visible result and full trace.
pub open spec fn unmap_caller_4k_syscall_post(pre_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, range: usize,
    ret: RetValueType,
) -> bool {
    &&& ret == unmap_caller_4k_syscall_result(pre_u, cpu_id, va, range)
    &&& !(ret is Success) ==> trace.len() == 0
    &&& ret is Success ==> unmap_caller_4k_syscall_trace(trace, cpu_id, va, range)
}
}
