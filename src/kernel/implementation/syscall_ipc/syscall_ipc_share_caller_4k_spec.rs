use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;

verus! {
/// The caller-share table checks and their concrete conflict witness on one K state.
#[verifier::opaque]
pub open spec fn share_caller_4k_check_result_k(
    krnl: &KernelK, lctx: &LocalContext, source_range: &VaRange4k, target_range: &VaRange4k, source_pagetable: RwLockPageTableRoot,
    target_pagetable: RwLockPageTableRoot, ctn_ptr: RwLockContainerPtr, ret: RetValueType, found: Option<(L4Index, L3Index, L2Index, L1Index)>,
) -> bool {
    &&& ({
        let source_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
        let target_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
        let target_start = spec_va2index(target_range.start);
        let target_end = spec_va2index(target_range.view().spec_index(target_range.len - 1));
        let target_clear = target_table.spec_mapping_4k_range_empty(target_start, target_end) && forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
            let indices = spec_va2index(target_range.view().spec_index(j));
            &&& !target_table.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
            &&& !target_table.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
            &&& !target_table.mapping_4k().dom().contains(target_range.view().spec_index(j))
        };
        &&& ret == if !(forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& source_table.mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& source_table.mapping_4k().spec_index(source_range.view().spec_index(j)).present
            }) { RetValueType::ErrorIpcSourceUnmapped }
            else if !source_table.spec_mapping_4k_va_range_ram(source_range) { RetValueType::ErrorIpcPageOwnerMismatch }
            else if !target_clear { RetValueType::ErrorVaInUse }
            else { RetValueType::Success }
        &&& ret is ErrorVaInUse && found is Some ==> {
            let f = found->Some_0;
            &&& pei_valid(f.0) && pei_valid(f.1) && pei_valid(f.2) && pei_valid(f.3)
            &&& spec_l4_index_path_le(target_start, f)
            &&& spec_l4_index_path_le(f, target_end)
            &&& target_table.mapping_4k().dom().contains(spec_index2va(f))
        }
        &&& ret is ErrorVaInUse && found is None ==> target_table.spec_mapping_4k_range_empty(target_start, target_end)
        &&& ret is ErrorVaInUse && found is None ==> target_table.spec_mapping_4k_va_range_empty(target_range.start, target_range.view().spec_index(target_range.len - 1))
        &&& ret is Success ==> share_mapping_4k_range_owner_compatible(krnl, source_pagetable, ctn_ptr, source_range)
    })
    &&& ret is Success ==> forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
        &&& lctx.pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
        &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
        &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
    }
}

/// The checks of a caller share under both locked page tables, in the implementation's order: both ranges lie above the user-VA
/// bound, every source page is mapped in the running thread's process, no source page maps device memory, and no target page of
/// the caller's process has a 4K, 2M, or 1G leaf.
#[verifier::opaque]
pub open spec fn share_caller_4k_check_result(u: KernelU, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k) -> RetValueType {
    let thread = u.thread_map.spec_index(u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let source_pagetable = u.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    let target_pagetable = u.process_map.spec_index(u.thread_map.spec_index(thread.caller->Some_0).owning_proc).pagetable->Some_0;
    if !user_va_range(u, source_range) || !user_va_range(u, target_range) { RetValueType::ErrorIpcRangeNotUser }
    else if !ipc_pages_source_mapped(source_pagetable, source_range) { RetValueType::ErrorIpcSourceUnmapped }
    else if !(forall|i: int| #![trigger source_range.view().spec_index(i)] 0 <= i < source_range.len ==> !source_pagetable.mapping_4k.spec_index(source_range.view().spec_index(i)).is_io) { RetValueType::ErrorIpcPageOwnerMismatch }
    else if !ipc_pages_target_free(target_pagetable, target_range) { RetValueType::ErrorVaInUse }
    else { RetValueType::Success }
}

/// The result of `syscall_share_caller_4k` from the state `pre` of the section that decided it, in `phase`: malformed arguments, the
/// rejections of `page_fault_caller_entry_result`, the checks under both page tables, and, only on the fill attempt, less than three
/// 4K quota of the caller per page. The read attempt checks no quota. The fill attempt gives this result when a page-table page is
/// still missing, and `Success` when none is; U decides that only when a target 2M window is missing, since L1 pages are not in U.
pub open spec fn share_caller_4k_syscall_result(pre: KernelU, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, len: usize, phase: Map4kPhase) -> RetValueType {
    let thread = pre.thread_map.spec_index(pre.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let check_result = share_caller_4k_check_result(pre, cpu_id, spec_va_range_4k(source_va, len), spec_va_range_4k(target_va, len));
    if ipc_pages_args_invalid(source_va, len) || ipc_pages_args_invalid(target_va, len) { RetValueType::Error }
    else if page_fault_caller_entry_result(pre, cpu_id) is Some { page_fault_caller_entry_result(pre, cpu_id)->Some_0 }
    else if !(check_result is Success) { check_result }
    else if phase is Fill && pre.thread_map.spec_index(thread.caller->Some_0).quota_4k < 3 * len { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu runs a live thread whose recorded caller is blocked by the page-fault entry; the cpu, the thread, and the caller are unlocked;
/// and the two ranges are valid, non-empty user ranges of one length. The read attempt found a target page without its L3, L2, or L1
/// page; U shows a missing L3 or L2 page as a missing 2M window but does not project L1 pages, so that cause is not a condition here.
#[verifier::opaque]
pub open spec fn share_caller_4k_hold_step_pre(old_u: KernelU, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let caller_thread = old_u.thread_map.spec_index(thread.caller->Some_0);
    &&& page_fault_caller_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& caller_thread.lock_state is Unlocked
    &&& source_range.wf()
    &&& target_range.wf()
    &&& source_range.len == target_range.len
    &&& source_range.len > 0
    &&& user_va_range(old_u, source_range)
    &&& user_va_range(old_u, target_range)
}

/// Holding write-locks the cpu, its running thread, and the thread's recorded caller with the cpu inside its kernel step and changes
/// nothing else.
#[verifier::opaque]
pub open spec fn share_caller_4k_hold_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..thread })
            .insert(caller_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thread_map.spec_index(caller_thrd_ptr) }),
        ..old_u
    })
}

/// To read, the cpu, its running thread and the caller are unlocked, the caller's page table is not write-locked, and every 2M window
/// of the target range exists, with no condition on the caller's quota. To fill, the three are write-locked by this cpu since the hold
/// step, the caller records no progress, the caller's page table is unlocked, and the caller has three 4K quota per page unless every
/// 2M window of the target range exists. With every window present, the fill attempt checks quota only if an L1 page is missing, which U does not project, so U
/// cannot say more there. In both phases, the running thread's page table is not write-locked, the existing 2M windows of both ranges
/// are unlocked, the two ranges are valid, non-empty and of one length, and the checks under both page tables pass.
#[verifier::opaque]
pub open spec fn share_caller_4k_enter_step_pre(old_u: KernelU, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k, phase: Map4kPhase) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let caller_thread = old_u.thread_map.spec_index(thread.caller->Some_0);
    let source_pagetable = old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0;
    let target_pagetable = old_u.process_map.spec_index(caller_thread.owning_proc).pagetable->Some_0;
    &&& page_fault_caller_at_entry(old_u, cpu_id)
    &&& phase is Read || phase is Fill
    &&& phase is Read ==> cpu.lock_state is Unlocked && thread.lock_state is Unlocked && caller_thread.lock_state is Unlocked
    &&& phase is Read ==> !(target_pagetable.lock_state is WriteLocked) && pagetable_range_windows_exist(target_pagetable.pagetable_window_locks, target_range)
    &&& phase is Fill ==> cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        && caller_thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& phase is Fill ==> caller_thread.syscall_progress is None
    &&& phase is Fill ==> target_pagetable.lock_state is Unlocked
    &&& phase is Fill ==> caller_thread.quota_4k >= 3 * target_range.len || pagetable_range_windows_exist(target_pagetable.pagetable_window_locks, target_range)
    &&& !(source_pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(source_pagetable.pagetable_window_locks, source_range)
    &&& pagetable_range_windows_unlocked(target_pagetable.pagetable_window_locks, target_range)
    &&& source_range.wf()
    &&& target_range.wf()
    &&& source_range.len == target_range.len
    &&& source_range.len > 0
    &&& share_caller_4k_check_result(old_u, cpu_id, source_range, target_range) is Success
}

/// Entering write-locks the cpu, its running thread and the caller, which entering to fill already holds, with the cpu inside its
/// kernel step, read-locks the running thread's page table, read-locks the caller's page table to read or write-locks it to fill,
/// write-locks the existing 2M windows of both ranges, and starts the running thread's share at the first page.
#[verifier::opaque]
pub open spec fn share_caller_4k_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k, phase: Map4kPhase) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    let source_process = old_u.process_map.spec_index(thread.owning_proc);
    let target_process = old_u.process_map.spec_index(caller_thread.owning_proc);
    let source_pagetable = source_process.pagetable->Some_0;
    let target_pagetable = target_process.pagetable->Some_0;
    let progress = SyscallProgress::Share4k { source_range, target_range, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::ShareCaller4k };
    let target_lock = if phase is Read { target_pagetable.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } };
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread })
            .insert(caller_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller_thread }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: source_pagetable.lock_state.with_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_locking_range(source_pagetable.pagetable_window_locks, source_range, cpu_id),
                ..source_pagetable
            }),
            ..source_process
        }).insert(caller_thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: target_lock, pagetable_window_locks: pagetable_window_locks_after_locking_range(target_pagetable.pagetable_window_locks, target_range, cpu_id), ..target_pagetable
            }),
            ..target_process
        }),
        ..old_u
    })
}

/// Downgrading runs in a caller share before its first page is shared, with the running thread's page table read-held and the
/// caller's write-held by this cpu and every 2M window of the target range in place; the caller is write-held by this cpu, and the
/// caller's process is in the running thread's container.
#[verifier::opaque]
pub open spec fn share_caller_4k_downgrade_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let target_prc_ptr = share_4k_objects(old_u, cpu_id).target;
    let target_process = old_u.process_map.spec_index(target_prc_ptr);
    let target_pagetable = target_process.pagetable->Some_0;
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_origin is ShareCaller4k
    &&& thread.caller is Some
    &&& old_u.thread_map.dom().contains(thread.caller->Some_0)
    &&& old_u.thread_map.spec_index(thread.caller->Some_0).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& target_process.owning_container == thread.owning_container
    &&& progress->Share4k_shared == 0
    &&& thread.owning_proc != target_prc_ptr
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& old_u.process_map.dom().contains(target_prc_ptr)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable is Some
    &&& target_process.pagetable is Some
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& target_pagetable.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& pagetable_range_windows_exist(target_pagetable.pagetable_window_locks, progress->Share4k_target_range)
}

/// Downgrading turns this cpu's write lock on the caller's page table into a read lock.
#[verifier::opaque]
pub open spec fn share_caller_4k_downgrade_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let target_prc_ptr = share_4k_objects(old_u, cpu_id).target;
    let process = old_u.process_map.spec_index(target_prc_ptr);
    new_u == (KernelU {
        process_map: old_u.process_map.insert(target_prc_ptr, ProcessU { pagetable: Some(PageTableU { lock_state: process.pagetable->Some_0.lock_state.with_reader(cpu_id), ..process.pagetable->Some_0 }), ..process }),
        ..old_u
    })
}

/// A step inside a caller share installs one target directory page, downgrades the caller's page table, or shares one leaf.
#[verifier::opaque]
pub open spec fn share_caller_4k_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| share_4k_middle_step(step, cpu_id)
    ||| share_caller_4k_downgrade_step_pre(step.old_u, cpu_id) && share_caller_4k_downgrade_step(step.old_u, step.new_u, cpu_id)
}

/// Exiting runs after every page of a caller share is shared, with both page tables read-held by this cpu; the caller is write-held
/// by this cpu, and the caller's process is in the running thread's container.
#[verifier::opaque]
pub open spec fn share_caller_4k_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    let progress = thread.syscall_progress->Some_0;
    let target_prc_ptr = share_4k_objects(old_u, cpu_id).target;
    let target_process = old_u.process_map.spec_index(target_prc_ptr);
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_origin is ShareCaller4k
    &&& thread.caller is Some
    &&& old_u.thread_map.dom().contains(thread.caller->Some_0)
    &&& old_u.thread_map.spec_index(thread.caller->Some_0).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& target_process.owning_container == thread.owning_container
    &&& progress->Share4k_shared == progress->Share4k_source_range.len
    &&& thread.owning_proc != target_prc_ptr
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& old_u.process_map.dom().contains(target_prc_ptr)
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable is Some
    &&& target_process.pagetable is Some
    &&& old_u.process_map.spec_index(thread.owning_proc).pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& target_process.pagetable->Some_0.lock_state.read_held_by(cpu_id)
}

/// Exiting clears the running thread's progress, unlocks the cpu, which returns to its trap path, the thread, the caller, and the 2M
/// windows of both ranges, and drops this cpu's read holds on both page tables, which other readers may still hold.
#[verifier::opaque]
pub open spec fn share_caller_4k_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let target_prc_ptr = old_u.thread_map.spec_index(caller_thrd_ptr).owning_proc;
    let source_process = old_u.process_map.spec_index(thread.owning_proc);
    let target_process = old_u.process_map.spec_index(target_prc_ptr);
    let source_pagetable = source_process.pagetable->Some_0;
    let target_pagetable = target_process.pagetable->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread })
            .insert(caller_thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thread_map.spec_index(caller_thrd_ptr) }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: source_pagetable.lock_state.without_reader(cpu_id),
                pagetable_window_locks: pagetable_window_locks_after_unlocking_range(source_pagetable.pagetable_window_locks, progress->Share4k_source_range), ..source_pagetable
            }),
            ..source_process
        }).insert(target_prc_ptr, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: target_pagetable.lock_state.without_reader(cpu_id),
                pagetable_window_locks: pagetable_window_locks_after_unlocking_range(target_pagetable.pagetable_window_locks, progress->Share4k_target_range), ..target_pagetable
            }),
            ..target_process
        }),
        ..old_u
    })
}

/// Releasing happens with the cpu, its running thread, and the thread's recorded caller, another thread that still waits for its page
/// fault reply, write-locked by this cpu and no progress recorded on either thread.
#[verifier::opaque]
pub open spec fn share_caller_4k_release_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(thrd_ptr)
    &&& thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& thread.syscall_progress is None
    &&& thread.caller is Some
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& caller_thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& caller_thrd_ptr != thrd_ptr
    &&& caller_thread.state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    &&& caller_thread.syscall_progress is None
}

/// Releasing unlocks the cpu, its running thread, and the thread's recorded caller, returns the cpu to its trap path, and changes
/// nothing else.
#[verifier::opaque]
pub open spec fn share_caller_4k_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let caller_thrd_ptr = thread.caller->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array.spec_index(cpu_id as int) }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..thread })
            .insert(caller_thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thread_map.spec_index(caller_thrd_ptr) }),
        ..old_u
    })
}

/// The partial trace after holding: the single hold step.
#[verifier::opaque]
pub open spec fn share_caller_4k_trace_after_hold(trace: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4k, target: VaRange4k) -> bool {
    &&& trace.len() == 1
    &&& share_caller_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, source, target)
    &&& share_caller_4k_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
}

/// The partial trace after entering in `phase`: the enter step, preceded by the hold step when entering to fill.
#[verifier::opaque]
pub open spec fn share_caller_4k_trace_after_enter(trace: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4k, target: VaRange4k, phase: Map4kPhase) -> bool {
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    &&& trace.len() == enter_idx + 1
    &&& phase is Fill ==> share_caller_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, source, target) && share_caller_4k_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& share_caller_4k_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, source, target, phase)
    &&& share_caller_4k_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, source, target, phase)
}

/// The partial trace after sharing every page: the partial trace after entering in `phase` followed by one directory, downgrade, or
/// leaf step per recorded change. In the fill phase, a first step after entering that installs a page-table page shows that one was
/// still missing, so the caller had three 4K quota per page when the fill attempt started.
#[verifier::opaque]
pub open spec fn share_caller_4k_trace_after_middle(trace: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4k, target: VaRange4k, phase: Map4kPhase) -> bool {
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    let start = trace.spec_index(enter_idx).old_u;
    let caller = start.thread_map.spec_index(start.thread_map.spec_index(start.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).caller->Some_0);
    // [hold +] enter + per page one leaf and at most three directories + at most one downgrade
    &&& enter_idx + target.len + 1 <= trace.len()
    &&& phase is Fill ==> share_caller_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, source, target) && share_caller_4k_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& share_caller_4k_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, source, target, phase)
    &&& share_caller_4k_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, source, target, phase)
    &&& forall|j: int| #![trigger trace.spec_index(j)] enter_idx < j < trace.len() ==> share_caller_4k_middle_step(trace.spec_index(j), cpu_id)
    &&& phase is Fill && share_4k_middle_step(trace.spec_index(enter_idx + 1), cpu_id) ==> caller.quota_4k >= 3 * target.len
}

/// The full trace of a successful caller share entering in `phase`: one enter step to read, or a hold step and an enter step to fill;
/// one directory, downgrade, or leaf step per recorded change; and one exit step. In the fill phase, a first step after entering
/// that installs a page-table page shows that one was still missing, so the caller had three 4K quota per page when the fill attempt
/// started; a first step that downgrades shows that none was, and no quota was checked.
#[verifier::opaque]
pub open spec fn share_caller_4k_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, len: usize, phase: Map4kPhase) -> bool {
    let source_range = spec_va_range_4k(source_va, len);
    let target_range = spec_va_range_4k(target_va, len);
    let enter_idx: int = if phase is Fill { 1 } else { 0 };
    let start = trace.spec_index(enter_idx).old_u;
    let caller_thread = start.thread_map.spec_index(start.thread_map.spec_index(start.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).caller->Some_0);
    // at least: the hold step when filling, enter, one leaf step per page, and exit
    &&& enter_idx + len + 2 <= trace.len()
    &&& phase is Fill ==> share_caller_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, source_range, target_range) && share_caller_4k_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& share_caller_4k_enter_step_pre(trace.spec_index(enter_idx).old_u, cpu_id, source_range, target_range, phase)
    &&& share_caller_4k_enter_step(trace.spec_index(enter_idx).old_u, trace.spec_index(enter_idx).new_u, cpu_id, source_range, target_range, phase)
    &&& forall|j: int| #![trigger trace.spec_index(j)] enter_idx < j < trace.len() - 1 ==> share_caller_4k_middle_step(trace.spec_index(j), cpu_id)
    &&& phase is Fill && share_4k_middle_step(trace.spec_index(enter_idx + 1), cpu_id) ==> caller_thread.quota_4k >= 3 * len
    &&& share_caller_4k_exit_step_pre(trace.last().old_u, cpu_id)
    &&& share_caller_4k_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The nonempty trace of a rejected caller share: the hold step after the read attempt found a target page without its L3, L2, or L1
/// page, and the release step after the fill attempt under the write-locked caller page table rejected the share, by its table checks
/// or, a page-table page still missing at its second look, by less than three 4K quota of the caller per page. The result is the
/// fill-phase result of the state the fill attempt started from.
#[verifier::opaque]
pub open spec fn share_caller_4k_syscall_failure_trace(trace: Seq<KernelStep>, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, len: usize) -> bool {
    let source_range = spec_va_range_4k(source_va, len);
    let target_range = spec_va_range_4k(target_va, len);
    &&& trace.len() == 2
    &&& share_caller_4k_hold_step_pre(trace.spec_index(0).old_u, cpu_id, source_range, target_range)
    &&& share_caller_4k_hold_step(trace.spec_index(0).old_u, trace.spec_index(0).new_u, cpu_id)
    &&& !(share_caller_4k_syscall_result(trace.spec_index(1).old_u, cpu_id, source_va, target_va, len, Map4kPhase::Fill) is Success)
    &&& share_caller_4k_release_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& share_caller_4k_release_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// A rejection is decided at entry if the trace is empty, or at the start of the fill attempt.
pub open spec fn share_caller_4k_syscall_post(pre_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, range: usize, ret: RetValueType) -> bool {
    &&& trace.len() == 0 ==> ret == share_caller_4k_syscall_result(pre_u, cpu_id, source_va, target_va, range, Map4kPhase::Read)
    &&& ret is Success ==> share_caller_4k_syscall_trace(trace, cpu_id, source_va, target_va, range, Map4kPhase::Read)
        || share_caller_4k_syscall_trace(trace, cpu_id, source_va, target_va, range, Map4kPhase::Fill)
    &&& !(ret is Success) ==> trace.len() == 0 || share_caller_4k_syscall_failure_trace(trace, cpu_id, source_va, target_va, range)
        && ret == share_caller_4k_syscall_result(trace[1].old_u, cpu_id, source_va, target_va, range, Map4kPhase::Fill)
}
} // verus!
