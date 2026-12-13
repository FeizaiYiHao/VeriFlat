use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_trace::page_fault_caller_entry_result_from_k;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_unmap_caller_4k_spec::*;

verus! {
/// With the arguments well formed and the entry checks of the running thread's recorded caller `caller_ptr` passed, the entry state's
/// K facts on the caller's process and page table decide the caller unmap result `ret`.
pub(super) proof fn unmap_caller_4k_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, caller_ptr: RwLockThreadPtr, ret: RetValueType)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range)),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let caller = krnl.thrd_mp.spec_index(caller_ptr);
            let process = krnl.prc_mp.spec_index(caller.view().owning_proc);
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pagetable);
            let va_range = spec_va_range_4k(va, range);
            let mapped = spec_v2l4index(va) >= table.kernel_l4_end() && forall|j: int| #![trigger va_range.view()[j]] 0 <= j < range
                ==> table.mapping_4k().dom().contains(va_range.view()[j]) && table.mapping_4k()[va_range.view()[j]].present && !table.mapping_4k()[va_range.view()[j]].is_io;
            &&& cpu.view().view().state is Running && !cpu.being_killed()
            &&& krnl.thrd_mp.dom().contains(thrd_ptr) && !thread.being_killed()
            &&& thread.view().caller == Some(caller_ptr)
            &&& krnl.thrd_mp.dom().contains(caller_ptr) && !caller.being_killed()
            &&& caller.view().state == (ThreadState::WAITING_REPLY { in_interrupt: true })
            &&& caller.view().owning_proc != thread.view().owning_proc
            &&& krnl.prc_mp.dom().contains(caller.view().owning_proc) && !process.view().zombie && krnl.pt_mp.dom().contains(process.view().pagetable)
            &&& ret is Success ==> mapped
            &&& ret is Error ==> !mapped
            &&& ret is Success || ret is Error
        }),
    ensures unmap_caller_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) == ret,
{
    let prc_ptr = krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc;
    page_fault_caller_entry_result_from_k(krnl, cpu_id, None); kernel_cpu_projection_at(krnl, cpu_id);
    kernel_thread_projection_at(krnl, krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread->Some_0); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_l4_end_projection_at(krnl, krnl.prc_mp.spec_index(prc_ptr).view().pagetable); kernel_process_projection_at(krnl, prc_ptr);
}

/// Write-locking the cpu, with the cpu inside its kernel step, and its running thread (`held`), then write-locking the thread's recorded
/// caller, read-locking the page table `pagetable_ptr` of the caller's process, setting the table's window locks to those of `krnl`
/// after locking the range's windows, and recording the first page (`entered`) is the enter step from `krnl`'s projection when the
/// syscall succeeds there.
pub(super) proof fn unmap_caller_4k_enter_step_from_u(
    krnl: &KernelK, held: &KernelK, entered: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, thrd_prc: RwLockProcessPtr, caller_ptr: RwLockThreadPtr,
    prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot, va: VAddr, len: usize, range: VaRange4k,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        range == spec_va_range_4k(va, len),
        range.wf(),
        unmap_caller_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, len) is Success,
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_process == Some(thrd_prc),
        krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        krnl.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == thrd_prc,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_container == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc == prc_ptr,
        krnl.ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container),
        krnl.prc_mp.dom().contains(thrd_prc),
        !krnl.prc_mp.spec_index(thrd_prc).view().zombie,
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pagetable == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        !krnl.pt_mp.spec_index(pagetable_ptr).wlocked(),
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks, range),
        held.pt_mp == krnl.pt_mp,
        held.pt_lower == krnl.pt_lower,
        held.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        held.cpu_op.view().view()[cpu_id as int] == CpuOpState::InStep,
        ({
            let pre_u = kernel_k_to_kernel_u(*krnl);
            let lock_state = held.thrd_mp.spec_index(thrd_ptr).lock_state_u();
            kernel_k_to_kernel_u(*held) == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state, op: held.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(thrd_ptr, ThreadU { lock_state, ..pre_u.thread_map.spec_index(thrd_ptr) }),
                ..pre_u
            })
        }),
        entered.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: 0, flushed: false }),
        entered.pt_mp.spec_index(pagetable_ptr).lock_state_u() == krnl.pt_mp.spec_index(pagetable_ptr).lock_state_u().with_reader(cpu_id),
        whole_pagetable(entered.pt_mp, entered.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks, range, cpu_id),
        ({
            let a = kernel_k_to_kernel_u(*held);
            let t = a.process_map[prc_ptr].pagetable->Some_0;
            kernel_k_to_kernel_u(*entered) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] })
                    .insert(caller_ptr, ThreadU { lock_state: entered.thrd_mp.spec_index(caller_ptr).lock_state_u(), ..a.thread_map[caller_ptr] }),
                process_map: a.process_map.insert(prc_ptr, ProcessU {
                    pagetable: Some(PageTableU { lock_state: entered.pt_mp.spec_index(pagetable_ptr).lock_state_u(),
                        pagetable_window_locks: whole_pagetable(entered.pt_mp, entered.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks, ..t }), ..a.process_map[prc_ptr]
                }),
                ..a
            })
        }),
    ensures
        unmap_caller_4k_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range),
        unmap_caller_4k_enter_step(kernel_k_to_kernel_u(*krnl), kernel_k_to_kernel_u(*entered), cpu_id, range),
{
    reveal(page_fault_caller_entry_result);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl); kernel_cpu_thread_projection_at(krnl, cpu_id, thrd_prc, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_process_projection_at(krnl, thrd_prc); kernel_pagetable_mappings_projection_at(krnl, prc_ptr); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
    kernel_l4_end_projection_at(krnl, pagetable_ptr); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k_contains_range_implies_range_windows_linked(range);
    whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).range_windows_linked_implies_pagetable_range_windows_exist(range);
    reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step);
    let pre = kernel_k_to_kernel_u(*krnl);
    let thread = pre.thread_map[thrd_ptr];
    let caller = pre.thread_map[caller_ptr];
    assert_maps_equal!(kernel_k_to_kernel_u(*entered).thread_map, pre.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id },
        syscall_progress: Some(SyscallProgress::UnmapCaller4k { range, unmapped: 0, flushed: false }), ..thread }).insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller }));
}

/// Clearing the progress, releasing the windows of the recorded range and this cpu's read hold on the page table `pagetable_ptr` of the
/// caller's process, and unlocking the running thread's recorded caller (`unlocked`), then unlocking the cpu, which returns to its trap
/// path, and the running thread (`exit_k`), after the flushed range is the exit step from `krnl`'s projection.
pub(super) proof fn unmap_caller_4k_exit_step_from_u(
    krnl: &KernelK, unlocked: &KernelK, exit_k: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr,
    pagetable_ptr: RwLockPageTableRoot, range: VaRange4k,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        krnl.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::UnmapCaller4k { range, unmapped: range.len, flushed: true }),
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_container == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc == prc_ptr,
        krnl.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pagetable == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        krnl.pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(cpu_id),
        unlocked.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        unlocked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        unlocked.pt_mp.spec_index(pagetable_ptr).lock_state_u() == krnl.pt_mp.spec_index(pagetable_ptr).lock_state_u().without_reader(cpu_id),
        whole_pagetable(unlocked.pt_mp, unlocked.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks, range),
        ({
            let a = kernel_k_to_kernel_u(*krnl);
            let t = a.process_map[prc_ptr].pagetable->Some_0;
            kernel_k_to_kernel_u(*unlocked) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: unlocked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] })
                    .insert(caller_ptr, ThreadU { lock_state: unlocked.thrd_mp.spec_index(caller_ptr).lock_state_u(), ..a.thread_map[caller_ptr] }),
                process_map: a.process_map.insert(prc_ptr, ProcessU {
                    pagetable: Some(PageTableU { lock_state: unlocked.pt_mp.spec_index(pagetable_ptr).lock_state_u(),
                        pagetable_window_locks: whole_pagetable(unlocked.pt_mp, unlocked.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks, ..t }), ..a.process_map[prc_ptr]
                }),
                ..a
            })
        }),
        exit_k.cpu_op.view().view()[cpu_id as int] == CpuOpState::Trap,
        ({
            let pre = kernel_k_to_kernel_u(*unlocked);
            kernel_k_to_kernel_u(*exit_k) == (KernelU {
                cpu_array: pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: exit_k.cpu_op.view().view()[cpu_id as int], ..pre.cpu_array[cpu_id as int] }),
                thread_map: pre.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thread_map[thrd_ptr] }),
                ..pre
            })
        }),
    ensures
        unmap_caller_4k_refund_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        unmap_caller_4k_exit_step(kernel_k_to_kernel_u(*krnl), kernel_k_to_kernel_u(*exit_k), cpu_id),
{
    let a = kernel_k_to_kernel_u(*krnl);
    let m = kernel_k_to_kernel_u(*unlocked);
    kernel_cpu_projection_at(krnl, cpu_id); kernel_thread_projection_at(krnl, thrd_ptr); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step);
    assert_maps_equal!(m.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..m.thread_map[thrd_ptr] }),
        a.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..a.thread_map[thrd_ptr] })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..a.thread_map[caller_ptr] }));
}

/// The enter step pushed onto an empty trace is the partial trace after entering.
pub(super) proof fn unmap_caller_4k_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange4k)
    requires
        before.len() == 0,
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        unmap_caller_4k_enter_step_pre(pre, cpu_id, range),
        unmap_caller_4k_enter_step(pre, post, cpu_id, range),
    ensures unmap_caller_4k_trace_after_enter(steps.view(), cpu_id, range),
{ reveal(unmap_caller_4k_trace_after_enter); }

/// The range steps appended after the enter step give the partial trace after unmapping the range.
pub(super) proof fn unmap_caller_4k_trace_middle_steps(steps: &KernelSteps, before: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k)
    requires
        unmap_caller_4k_trace_after_enter(before, cpu_id, range),
        before.len() + range.len + 1 <= steps.view().len() <= before.len() + range.len + NUM_CPUS + MAX_CONTAINER_TREE_DEPTH + 2,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> unmap_caller_4k_middle_step(steps.view()[j], cpu_id),
    ensures unmap_caller_4k_trace_after_middle(steps.view(), cpu_id, range),
{ reveal(unmap_caller_4k_trace_after_enter); reveal(unmap_caller_4k_trace_after_middle); }

/// The exit step pushed after the unmapped partial trace completes the syscall trace.
pub(super) proof fn unmap_caller_4k_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize)
    requires
        unmap_caller_4k_trace_after_middle(before, cpu_id, spec_va_range_4k(va, range)),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        unmap_caller_4k_refund_step_pre(pre, cpu_id),
        unmap_caller_4k_exit_step(pre, post, cpu_id),
    ensures unmap_caller_4k_syscall_trace(steps.view(), cpu_id, va, range),
{ reveal(unmap_caller_4k_trace_after_middle); reveal(unmap_caller_4k_syscall_trace); }
} // verus!
