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
    krnl: &KernelK, lctx: &LocalContext, source_range: &VaRange4K, target_range: &VaRange4K, source_pagetable: RwLockPageTableRoot,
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
pub open spec fn share_caller_4k_tables_result(u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K) -> RetValueType {
    let thread = u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0];
    let source_table = u.process_map[thread.owning_proc].pagetable->Some_0;
    let target_table = u.process_map[u.thread_map[thread.caller->Some_0].owning_proc].pagetable->Some_0;
    if !user_va_range(u, source) || !user_va_range(u, target) { RetValueType::ErrorIpcRangeNotUser }
    else if !ipc_pages_source_mapped(source_table, source) { RetValueType::ErrorIpcSourceUnmapped }
    else if !(forall|i: int| #![trigger source.view()[i]] 0 <= i < source.len ==> !source_table.mapping_4k[source.view()[i]].is_io) { RetValueType::ErrorIpcPageOwnerMismatch }
    else if !ipc_pages_target_free(target_table, target) { RetValueType::ErrorVaInUse }
    else { RetValueType::Success }
}

/// The result of `syscall_share_caller_4k` from the state `pre` of the section that decided it, in `phase`: malformed arguments, the
/// rejections of `page_fault_caller_entry_result`, the checks under both page tables, and, only on the fill attempt, less than three
/// 4K quota of the caller per page. The read attempt checks no quota. The fill attempt gives this result when a page-table page is
/// still missing, and `Success` when none is; U decides that only when a target 2M window is missing, since L1 pages are not in U.
pub open spec fn share_caller_4k_syscall_result(pre: KernelU, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, range: usize, phase: Mmap4kPhase) -> RetValueType {
    let thread = pre.thread_map[pre.cpu_array[cpu_id as int].current_thread->Some_0];
    let tables = share_caller_4k_tables_result(pre, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range));
    if ipc_pages_args_invalid(source_va, range) || ipc_pages_args_invalid(target_va, range) { RetValueType::Error }
    else if page_fault_caller_entry_result(pre, cpu_id) is Some { page_fault_caller_entry_result(pre, cpu_id)->Some_0 }
    else if !(tables is Success) { tables }
    else if phase is Fill && pre.thread_map[thread.caller->Some_0].quota_4k < 3 * range { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu runs a live thread whose recorded caller is blocked by the page-fault entry; the cpu, the thread, and the caller are unlocked;
/// and the two ranges are valid, non-empty user ranges of one length. The read attempt found a target page without its L3, L2, or L1
/// page; U shows a missing L3 or L2 page as a missing 2M window but does not project L1 pages, so that cause is not a condition here.
#[verifier::opaque]
pub open spec fn share_caller_4k_hold_step_pre(old_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K) -> bool {
    let cpu = old_u.cpu_array[cpu_id as int];
    let thread = old_u.thread_map[cpu.current_thread->Some_0];
    let caller = old_u.thread_map[thread.caller->Some_0];
    &&& page_fault_caller_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& caller.lock_state is Unlocked
    &&& source.wf()
    &&& target.wf()
    &&& source.len == target.len
    &&& source.len > 0
    &&& user_va_range(old_u, source)
    &&& user_va_range(old_u, target)
}

/// Holding write-locks the cpu, its running thread, and the thread's recorded caller with the cpu inside its kernel step and changes
/// nothing else.
#[verifier::opaque]
pub open spec fn share_caller_4k_hold_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array[cpu_id as int] }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thread_map[caller_ptr] }),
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
pub open spec fn share_caller_4k_enter_step_pre(old_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase) -> bool {
    let cpu = old_u.cpu_array[cpu_id as int];
    let thread = old_u.thread_map[cpu.current_thread->Some_0];
    let caller = old_u.thread_map[thread.caller->Some_0];
    let source_table = old_u.process_map[thread.owning_proc].pagetable->Some_0;
    let target_table = old_u.process_map[caller.owning_proc].pagetable->Some_0;
    &&& page_fault_caller_at_entry(old_u, cpu_id)
    &&& phase is Read || phase is Fill
    &&& phase is Read ==> cpu.lock_state is Unlocked && thread.lock_state is Unlocked && caller.lock_state is Unlocked
    &&& phase is Read ==> !(target_table.lock_state is WriteLocked) && pagetable_range_windows_exist(target_table.pagetable_window_locks, target)
    &&& phase is Fill ==> cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
        && caller.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& phase is Fill ==> caller.syscall_progress is None
    &&& phase is Fill ==> target_table.lock_state is Unlocked
    &&& phase is Fill ==> caller.quota_4k >= 3 * target.len || pagetable_range_windows_exist(target_table.pagetable_window_locks, target)
    &&& !(source_table.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(source_table.pagetable_window_locks, source)
    &&& pagetable_range_windows_unlocked(target_table.pagetable_window_locks, target)
    &&& source.wf()
    &&& target.wf()
    &&& source.len == target.len
    &&& source.len > 0
    &&& share_caller_4k_tables_result(old_u, cpu_id, source, target) is Success
}

/// Entering write-locks the cpu, its running thread and the caller, which entering to fill already holds, with the cpu inside its
/// kernel step, read-locks the running thread's page table, read-locks the caller's page table to read or write-locks it to fill,
/// write-locks the existing 2M windows of both ranges, and starts the running thread's share at the first page.
#[verifier::opaque]
pub open spec fn share_caller_4k_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase) -> bool {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let caller = old_u.thread_map[caller_ptr];
    let source_process = old_u.process_map[thread.owning_proc];
    let target_process = old_u.process_map[caller.owning_proc];
    let source_table = source_process.pagetable->Some_0;
    let target_table = target_process.pagetable->Some_0;
    let progress = SyscallProgress::Share4k { source_range: source, target_range: target, shared: 0, directory: Mmap4kDirectory::None, origin: Share4kOrigin::ShareCaller4k };
    let target_lock = if phase is Read { target_table.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } };
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..old_u.cpu_array[cpu_id as int] }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: source_table.lock_state.with_reader(cpu_id), pagetable_window_locks: pagetable_window_locks_after_locking_range(source_table.pagetable_window_locks, source, cpu_id),
                ..source_table
            }),
            ..source_process
        }).insert(caller.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: target_lock, pagetable_window_locks: pagetable_window_locks_after_locking_range(target_table.pagetable_window_locks, target, cpu_id), ..target_table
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
    let thread = old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0];
    let progress = thread.syscall_progress->Some_0;
    let target = share_4k_objects(old_u, cpu_id).target;
    let target_table = old_u.process_map[target].pagetable->Some_0;
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_origin is ShareCaller4k
    &&& thread.caller is Some
    &&& old_u.thread_map.dom().contains(thread.caller->Some_0)
    &&& old_u.thread_map[thread.caller->Some_0].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.process_map[target].owning_container == thread.owning_container
    &&& progress->Share4k_shared == 0
    &&& thread.owning_proc != target
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& old_u.process_map.dom().contains(target)
    &&& old_u.process_map[thread.owning_proc].pagetable is Some
    &&& old_u.process_map[target].pagetable is Some
    &&& old_u.process_map[thread.owning_proc].pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& target_table.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& pagetable_range_windows_exist(target_table.pagetable_window_locks, progress->Share4k_target_range)
}

/// Downgrading turns this cpu's write lock on the caller's page table into a read lock.
#[verifier::opaque]
pub open spec fn share_caller_4k_downgrade_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let target = share_4k_objects(old_u, cpu_id).target;
    let process = old_u.process_map[target];
    new_u == (KernelU {
        process_map: old_u.process_map.insert(target, ProcessU { pagetable: Some(PageTableU { lock_state: process.pagetable->Some_0.lock_state.with_reader(cpu_id), ..process.pagetable->Some_0 }), ..process }),
        ..old_u
    })
}

/// A step inside a caller share installs one target directory page, downgrades the caller's page table, or shares one leaf.
#[verifier::opaque]
pub open spec fn share_caller_4k_range_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| share_4k_range_step(step, cpu_id)
    ||| share_caller_4k_downgrade_step_pre(step.old_u, cpu_id) && share_caller_4k_downgrade_step(step.old_u, step.new_u, cpu_id)
}

/// Exiting runs after every page of a caller share is shared, with both page tables read-held by this cpu; the caller is write-held
/// by this cpu, and the caller's process is in the running thread's container.
#[verifier::opaque]
pub open spec fn share_caller_4k_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0];
    let progress = thread.syscall_progress->Some_0;
    let target = share_4k_objects(old_u, cpu_id).target;
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_origin is ShareCaller4k
    &&& thread.caller is Some
    &&& old_u.thread_map.dom().contains(thread.caller->Some_0)
    &&& old_u.thread_map[thread.caller->Some_0].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.process_map[target].owning_container == thread.owning_container
    &&& progress->Share4k_shared == progress->Share4k_source_range.len
    &&& thread.owning_proc != target
    &&& old_u.process_map.dom().contains(thread.owning_proc)
    &&& old_u.process_map.dom().contains(target)
    &&& old_u.process_map[thread.owning_proc].pagetable is Some
    &&& old_u.process_map[target].pagetable is Some
    &&& old_u.process_map[thread.owning_proc].pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& old_u.process_map[target].pagetable->Some_0.lock_state.read_held_by(cpu_id)
}

/// Exiting clears the running thread's progress, unlocks the cpu, which returns to its trap path, the thread, the caller, and the 2M
/// windows of both ranges, and drops this cpu's read holds on both page tables, which other readers may still hold.
#[verifier::opaque]
pub open spec fn share_caller_4k_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let target = old_u.thread_map[caller_ptr].owning_proc;
    let source_process = old_u.process_map[thread.owning_proc];
    let target_process = old_u.process_map[target];
    let source_table = source_process.pagetable->Some_0;
    let target_table = target_process.pagetable->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array[cpu_id as int] }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thread_map[caller_ptr] }),
        process_map: old_u.process_map.insert(thread.owning_proc, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: source_table.lock_state.without_reader(cpu_id),
                pagetable_window_locks: pagetable_window_locks_after_unlocking_range(source_table.pagetable_window_locks, progress->Share4k_source_range), ..source_table
            }),
            ..source_process
        }).insert(target, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: target_table.lock_state.without_reader(cpu_id),
                pagetable_window_locks: pagetable_window_locks_after_unlocking_range(target_table.pagetable_window_locks, progress->Share4k_target_range), ..target_table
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
    let cpu = old_u.cpu_array[cpu_id as int];
    let thread = old_u.thread_map[cpu.current_thread->Some_0];
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& thread.syscall_progress is None
    &&& thread.caller is Some
    &&& old_u.thread_map.dom().contains(thread.caller->Some_0)
    &&& old_u.thread_map[thread.caller->Some_0].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& thread.caller->Some_0 != cpu.current_thread->Some_0
    &&& old_u.thread_map[thread.caller->Some_0].state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    &&& old_u.thread_map[thread.caller->Some_0].syscall_progress is None
}

/// Releasing unlocks the cpu, its running thread, and the thread's recorded caller, returns the cpu to its trap path, and changes
/// nothing else.
#[verifier::opaque]
pub open spec fn share_caller_4k_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_array[cpu_id as int] }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thread_map[caller_ptr] }),
        ..old_u
    })
}

/// The partial trace after holding: the single hold step.
#[verifier::opaque]
pub open spec fn share_caller_4k_trace_after_hold(trace: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4K, target: VaRange4K) -> bool {
    &&& trace.len() == 1
    &&& share_caller_4k_hold_step_pre(trace[0].old_u, cpu_id, source, target)
    &&& share_caller_4k_hold_step(trace[0].old_u, trace[0].new_u, cpu_id)
}

/// The partial trace after entering in `phase`: the enter step, preceded by the hold step when entering to fill.
#[verifier::opaque]
pub open spec fn share_caller_4k_trace_after_enter(trace: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase) -> bool {
    let e: int = if phase is Fill { 1 } else { 0 };
    &&& trace.len() == e + 1
    &&& phase is Fill ==> share_caller_4k_hold_step_pre(trace[0].old_u, cpu_id, source, target) && share_caller_4k_hold_step(trace[0].old_u, trace[0].new_u, cpu_id)
    &&& share_caller_4k_enter_step_pre(trace[e].old_u, cpu_id, source, target, phase)
    &&& share_caller_4k_enter_step(trace[e].old_u, trace[e].new_u, cpu_id, source, target, phase)
}

/// The partial trace after sharing every page: the partial trace after entering in `phase` followed by one directory, downgrade, or
/// leaf step per recorded change. In the fill phase, a first step after entering that installs a page-table page shows that one was
/// still missing, so the caller had three 4K quota per page when the fill attempt started.
#[verifier::opaque]
pub open spec fn share_caller_4k_trace_after_range(trace: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase) -> bool {
    let e: int = if phase is Fill { 1 } else { 0 };
    let start = trace[e].old_u;
    let caller = start.thread_map[start.thread_map[start.cpu_array[cpu_id as int].current_thread->Some_0].caller->Some_0];
    // [hold +] enter + per page one leaf and at most three directories + at most one downgrade
    &&& e + target.len + 1 <= trace.len()
    &&& phase is Fill ==> share_caller_4k_hold_step_pre(trace[0].old_u, cpu_id, source, target) && share_caller_4k_hold_step(trace[0].old_u, trace[0].new_u, cpu_id)
    &&& share_caller_4k_enter_step_pre(trace[e].old_u, cpu_id, source, target, phase)
    &&& share_caller_4k_enter_step(trace[e].old_u, trace[e].new_u, cpu_id, source, target, phase)
    &&& forall|j: int| #![trigger trace[j]] e < j < trace.len() ==> share_caller_4k_range_step(trace[j], cpu_id)
    &&& phase is Fill && share_4k_range_step(trace[e + 1], cpu_id) ==> caller.quota_4k >= 3 * target.len
}

/// The full trace of a successful caller share entering in `phase`: one enter step to read, or a hold step and an enter step to fill;
/// one directory, downgrade, or leaf step per recorded change; and one exit step. In the fill phase, a first step after entering
/// that installs a page-table page shows that one was still missing, so the caller had three 4K quota per page when the fill attempt
/// started; a first step that downgrades shows that none was, and no quota was checked.
#[verifier::opaque]
pub open spec fn share_caller_4k_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, range: usize, phase: Mmap4kPhase) -> bool {
    let source = spec_va_range_4k(source_va, range);
    let target = spec_va_range_4k(target_va, range);
    let e: int = if phase is Fill { 1 } else { 0 };
    let start = trace[e].old_u;
    let caller = start.thread_map[start.thread_map[start.cpu_array[cpu_id as int].current_thread->Some_0].caller->Some_0];
    // the partial trace after sharing every page + exit
    &&& e + range + 2 <= trace.len()
    &&& phase is Fill ==> share_caller_4k_hold_step_pre(trace[0].old_u, cpu_id, source, target) && share_caller_4k_hold_step(trace[0].old_u, trace[0].new_u, cpu_id)
    &&& share_caller_4k_enter_step_pre(trace[e].old_u, cpu_id, source, target, phase)
    &&& share_caller_4k_enter_step(trace[e].old_u, trace[e].new_u, cpu_id, source, target, phase)
    &&& forall|j: int| #![trigger trace[j]] e < j < trace.len() - 1 ==> share_caller_4k_range_step(trace[j], cpu_id)
    &&& phase is Fill && share_4k_range_step(trace[e + 1], cpu_id) ==> caller.quota_4k >= 3 * range
    &&& share_caller_4k_exit_step_pre(trace.last().old_u, cpu_id)
    &&& share_caller_4k_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// The nonempty trace of a rejected caller share: the hold step after the read attempt found a target page without its L3, L2, or L1
/// page, and the release step after the fill attempt under the write-locked caller page table rejected the share, by its table checks
/// or, a page-table page still missing at its second look, by less than three 4K quota of the caller per page. The result is the
/// fill-phase result of the state the fill attempt started from.
#[verifier::opaque]
pub open spec fn share_caller_4k_syscall_failure_trace(trace: Seq<KernelStep>, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, range: usize) -> bool {
    let source = spec_va_range_4k(source_va, range);
    let target = spec_va_range_4k(target_va, range);
    &&& trace.len() == 2
    &&& share_caller_4k_hold_step_pre(trace[0].old_u, cpu_id, source, target)
    &&& share_caller_4k_hold_step(trace[0].old_u, trace[0].new_u, cpu_id)
    &&& !(share_caller_4k_syscall_result(trace[1].old_u, cpu_id, source_va, target_va, range, Mmap4kPhase::Fill) is Success)
    &&& share_caller_4k_release_step_pre(trace[1].old_u, cpu_id)
    &&& share_caller_4k_release_step(trace[1].old_u, trace[1].new_u, cpu_id)
}

/// A rejection is decided at entry if the trace is empty, or at the start of the fill attempt.
pub open spec fn share_caller_4k_syscall_post(
    pre_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, source_va: VAddr, target_va: VAddr,
    range: usize, ret: RetValueType,
) -> bool {
    &&& trace.len() == 0 ==> ret == share_caller_4k_syscall_result(pre_u, cpu_id, source_va, target_va, range, Mmap4kPhase::Read)
    &&& ret is Success ==> share_caller_4k_syscall_trace(trace, cpu_id, source_va, target_va, range, Mmap4kPhase::Read)
        || share_caller_4k_syscall_trace(trace, cpu_id, source_va, target_va, range, Mmap4kPhase::Fill)
    &&& !(ret is Success) ==> trace.len() == 0 || share_caller_4k_syscall_failure_trace(trace, cpu_id, source_va, target_va, range)
        && ret == share_caller_4k_syscall_result(trace[1].old_u, cpu_id, source_va, target_va, range, Mmap4kPhase::Fill)
}
} // verus!
