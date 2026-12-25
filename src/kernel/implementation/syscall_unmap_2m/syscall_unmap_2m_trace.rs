use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;
use super::syscall_unmap_2m_spec::*;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_alloc_page::free_2m_page::refund_unmap_2m_quota_trace::refund_unmap_2m_steps_from_k;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::free_2m_page::refund_unmap_2m_quota_trace::refund_unmap_2m_steps_from_k;

verus! {
/// The entry state's K facts on the running thread's cpu, process, and pagetable decide the unmap result `ret`.
pub(super) proof fn unmap_2m_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        !(range == 0 || range > usize::MAX / 0x200000 || !spec_va_2m_valid(va) || va >= usize::MAX - range * 0x200000 || !spec_va_2m_range_valid(va, range)),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let process = krnl.prc_mp.spec_index(thread.view().owning_prc);
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pt_ptr);
            let va_range = spec_va_range_2m(va, range);
            let mapped = spec_v2l4index(va) >= table.kernel_l4_end() && forall|j: int| #![trigger va_range.view()[j]] 0 <= j < range
                ==> table.mapping_2m().dom().contains(va_range.view()[j]) && table.mapping_2m()[va_range.view()[j]].present && !table.mapping_2m()[va_range.view()[j]].is_io;
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_thrd is Some
            &&& !(ret is CpuIdle) ==> krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(thread.view().owning_prc)
            &&& ret is ErrorThreadKilled ==> thread.being_killed()
            &&& (ret is Success || ret is Error) ==> !thread.being_killed() && !process.view().zombie && krnl.pt_mp.dom().contains(process.view().pt_ptr)
            &&& ret is Success ==> mapped
            &&& ret is Error ==> !mapped
            &&& ret is CpuIdle || ret is ErrorThreadKilled || ret is Success || ret is Error
        }),
    ensures
        unmap_2m_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
    let thread = krnl.thrd_mp.spec_index(c.current_thrd->Some_0).view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if !(ret is CpuIdle) {
        kernel_cpu_thread_projection_at(krnl, cpu_id, thread.owning_prc, c.current_thrd->Some_0, None);
        if ret is Success || ret is Error {
            kernel_l4_end_projection_at(krnl, krnl.prc_mp.spec_index(thread.owning_prc).view().pt_ptr); kernel_process_projection_at(krnl, thread.owning_prc);
        }
    }
}

/// A rejection by `unmap_4k_lock_current_thread`, stated on the entry state, is the unmap result `ret`.
pub(super) proof fn unmap_2m_lock_rejected_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        !(range == 0 || range > usize::MAX / 0x200000 || !spec_va_2m_valid(va) || va >= usize::MAX - range * 0x200000 || !spec_va_2m_range_valid(va, range)),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            &&& ret is CpuIdle || ret is ErrorThreadKilled
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_thrd is Some
            &&& !(ret is CpuIdle) ==> krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(thread.view().owning_prc)
            &&& ret is ErrorThreadKilled ==> thread.being_killed()
        }),
    ensures
        unmap_2m_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) == ret,
{ unmap_2m_result_from_k(krnl, cpu_id, va, range, ret); }

/// Write-locking the caller's cpu, with the cpu inside its kernel step, and its running thread, read-locking the pagetable
/// `pagetable_ptr` of its process, setting the table's window locks to `windows`, those of `krnl` after locking the windows of
/// the range's covering 4K range, and recording the first page is the enter step from `krnl`'s projection to `post` when the
/// syscall succeeds there.
pub(super) proof fn unmap_2m_enter_step_from_u(
    krnl: &KernelK, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, va: VAddr, len: usize,
    range: VaRange2m, windows: Map<WindowVa, LockStateU>,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        range == spec_va_range_2m(va, len),
        range.wf(),
        range.covering_4k_range().wf(),
        unmap_2m_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, len) is Success,
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        krnl.ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        windows == pagetable_window_locks_after_locking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range.covering_4k_range(), cpu_id),
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range.covering_4k_range()),
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let pagetable = process.pt->Some_0;
            &&& cpu.lock_state is Unlocked
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& thread.owning_prc == prc_ptr
            &&& !(pagetable.lock_state is WriteLocked)
            &&& post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::Unmap2m { range, unmapped: 0, flushed: false }), ..thread }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { lock_state: pagetable.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..pagetable }), ..process }),
                ..pre
            })
        }),
    ensures
        unmap_2m_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range),
        unmap_2m_enter_step(kernel_k_to_kernel_u(*krnl), post, cpu_id, range),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl); kernel_cpu_projection_at(krnl, cpu_id); kernel_thread_projection_at(krnl, thrd_ptr); kernel_process_projection_at(krnl, prc_ptr);
    kernel_l4_end_projection_at(krnl, pagetable_ptr); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_2m_contains_range_implies_range_windows_linked(range);
    whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).range_windows_linked_implies_pagetable_range_windows_exist(range.covering_4k_range());
    reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step);
}

/// Clearing the progress, unlocking the caller's cpu, which leaves its kernel step for its trap path, and its running thread,
/// and releasing this cpu's read hold on the pagetable `pagetable_ptr` of its process, which it holds, with `windows`, the
/// window locks of `krnl` after unlocking the windows of the range's covering 4K range, after the flushed range is the exit step
/// from `krnl`'s projection to `post`.
pub(super) proof fn unmap_2m_exit_step_from_u(
    krnl: &KernelK, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot,
    range: VaRange2m, windows: Map<WindowVa, LockStateU>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        windows == pagetable_window_locks_after_unlocking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range.covering_4k_range()),
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let progress = thread.syscall_progress->Some_0;
            &&& pre.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is WriteLocked
            &&& thread.owning_prc == prc_ptr
            &&& !(process.pt->Some_0.lock_state is Unlocked)
            &&& process.pt->Some_0.lock_state == krnl.pt_mp.spec_index(pagetable_ptr).lock_state_u()
            &&& thread.syscall_progress is Some
            &&& progress is Unmap2m
            &&& progress->Unmap2m_range == range
            &&& progress->Unmap2m_unmapped == progress->Unmap2m_range.len
            &&& progress->Unmap2m_flushed
            &&& post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..pre.cpu_arr[cpu_id as int] }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { lock_state: process.pt->Some_0.lock_state.without_reader(cpu_id), pt_window_locks: windows,
                    ..process.pt->Some_0 }), ..process }),
                ..pre
            })
        }),
    ensures
        unmap_2m_refund_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        unmap_2m_exit_step(kernel_k_to_kernel_u(*krnl), post, cpu_id),
{ kernel_process_projection_at(krnl, prc_ptr); reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); }

/// The enter step pushed onto an empty trace is the partial trace after entering.
pub(super) proof fn unmap_2m_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange2m)
    requires
        before.len() == 0,
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        unmap_2m_enter_step_pre(pre, cpu_id, range),
        unmap_2m_enter_step(pre, post, cpu_id, range),
    ensures
        unmap_2m_trace_after_enter(steps.view(), cpu_id, range),
{ reveal(unmap_2m_trace_after_enter); }

/// The middle steps appended after the enter step give the partial trace after unmapping the range.
pub(super) proof fn unmap_2m_trace_middle_steps(steps: &KernelSteps, before: Seq<KernelStep>, cpu_id: CpuId, range: VaRange2m)
    requires
        unmap_2m_trace_after_enter(before, cpu_id, range),
        before.len() + range.len + 1 <= steps.view().len() <= before.len() + range.len + NUM_CPUS + MAX_CONTAINER_TREE_DEPTH + 2,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
    ensures
        unmap_2m_trace_after_middle(steps.view(), cpu_id, range),
{ reveal(unmap_2m_trace_after_enter); reveal(unmap_2m_trace_after_middle); }

/// The exit step pushed after the unmapped partial trace completes the syscall trace.
pub(super) proof fn unmap_2m_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize)
    requires
        unmap_2m_trace_after_middle(before, cpu_id, spec_va_range_2m(va, range)),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        unmap_2m_refund_step_pre(pre, cpu_id),
        unmap_2m_exit_step(pre, post, cpu_id),
    ensures
        unmap_2m_syscall_trace(steps.view(), cpu_id, va, range),
{ reveal(unmap_2m_trace_after_middle); reveal(unmap_2m_syscall_trace); }

/// Removing `va`, the `unmapped`-th page of the range, from `pre`'s projection to `post` while the caller write-holds its cpu
/// and thread and holds the pagetable of the thread's present process in either mode, as `clear_2m_mapping_present_in_window`
/// records it, after middle steps that start at `start` leaves only middle steps.
pub(super) proof fn unmap_2m_leaf_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, range: VaRange2m, unmapped: usize, va: VAddr,
)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_2m_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.pt_mp.dom().contains(pagetable),
        pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped, flushed: false }),
        unmapped < range.len,
        range.view()[unmapped as int] == va,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable, post.pt_lower.view().spec_index(pagetable)),
        post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view() == pre.pt_mp.spec_index(pagetable).view(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom().contains(va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().spec_index(va).present,
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().spec_index(va).is_io,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m()
            == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().insert(va, MapEntry { present: false, ..whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().spec_index(va) }),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks,
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).view()
            == (Thread { syscall_progress: Ghost(Some(SyscallProgress::Unmap2m { range, unmapped: (unmapped + 1) as usize, flushed: false })), ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
{
    kernel_pagetable_2m_present_cleared_and_progress_changed_implies_u_step(pre, post, pagetable, va, thrd_ptr);
    write_held_context_implies_projected_context_write_locked(pre, lctx, cpu_id, prc_ptr, thrd_ptr, None);
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    } else {
        pre.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, prc_ptr);
    reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); reveal(unmap_2m_middle_step);
}

/// The caller write-holding its cpu and thread and holding the pagetable of the thread's present process in either mode after
/// clearing the whole range and before recording the flush, while the thread's container exists, satisfies the flush
/// precondition and projects its K anchors.
pub(super) proof fn unmap_2m_flush_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot,
    pcid: Pcid, range: VaRange2m,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: false }),
    ensures
        unmap_2m_flush_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_prc == prc_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: false }),
        kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pcid == pcid,
{
    reveal(unmap_2m_flush_step_pre);
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    } else {
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(krnl, prc_ptr);
}

/// TLB flushes of the caller's PCID recorded from `entry` after middle steps that start at `start`, while the caller write-holds
/// its cpu and thread and holds the pagetable of the thread's present process with the whole range cleared and the thread's
/// container exists, leave only middle steps.
pub(super) proof fn unmap_2m_tlb_flush_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, pcid: Pcid, range: VaRange2m,
)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_2m_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        entry.prc_mp.dom().contains(prc_ptr),
        entry.ctn_mp.dom().contains(ctn_ptr),
        !entry.prc_mp.spec_index(prc_ptr).view().zombie,
        entry.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        entry.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: false }),
        TLB_FLUSH_VA_RANGE_MAX_PAGES_2M < range.len,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(cpu_id), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
            &&& steps.view()[j].new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, steps.view()[j].new_u, pcid, Some(ctn_ptr))
            &&& !(old_u.ctn_mp[ctn_ptr].cpu_set_lock is WriteLocked)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
{
    unmap_2m_flush_step_pre_from_k(entry, lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, pagetable, pcid, range);
    reveal(unmap_2m_middle_step); reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step);
}

/// Per-address TLB flushes of the range's 2M addresses under the caller's PCID recorded from `entry` after middle steps that
/// start at `start`, while the caller write-holds its cpu and thread and holds the pagetable of the thread's present process
/// with the whole range of at most `TLB_FLUSH_VA_RANGE_MAX_PAGES_2M` pages cleared and the thread's container exists, leave
/// only middle steps.
pub(super) proof fn unmap_2m_tlb_va_flush_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, entry: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, pcid: Pcid, range: VaRange2m,
)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_2m_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        typed_lock_maps_aligned(entry, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        entry.prc_mp.dom().contains(prc_ptr),
        entry.ctn_mp.dom().contains(ctn_ptr),
        !entry.prc_mp.spec_index(prc_ptr).view().zombie,
        entry.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        entry.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: false }),
        range.len <= TLB_FLUSH_VA_RANGE_MAX_PAGES_2M,
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            let old_u = steps.view()[j].old_u;
            let entry_u = kernel_k_to_kernel_u(*entry);
            &&& current_process_tlb_va_flush_step(old_u, steps.view()[j].new_u, cpu_id, range.start, range.len, true)
            &&& old_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& old_u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr] == entry_u.thrd_mp[thrd_ptr]
            &&& old_u.prc_mp.dom().contains(prc_ptr)
            &&& old_u.prc_mp[prc_ptr].pt is Some
            &&& !(old_u.prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked)
            &&& old_u.prc_mp[prc_ptr].pcid == entry_u.prc_mp[prc_ptr].pcid
            &&& old_u.ctn_mp.dom().contains(ctn_ptr)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
{
    unmap_2m_flush_step_pre_from_k(entry, lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, pagetable, pcid, range);
    reveal(unmap_2m_middle_step); reveal(unmap_2m_flush_step_pre);
}

/// Recording the flush in the progress from `pre` to `post` after middle steps that start at `start`, where `pre` extends the
/// step's start `snap` by page-table ghost state and by this cpu's released read hold on the cpu set of its container,
/// while the caller write-holds its cpu and thread and holds the pagetable of the thread's present process with the whole
/// range cleared, leaves only middle steps.
pub(super) proof fn unmap_2m_flushed_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, snap: &KernelK, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, pcid: Pcid, range: VaRange2m,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_2m_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*snap), new_u: kernel_k_to_kernel_u(*post) }),
        pre.inv(),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: false }),
        *pre == (KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, cpu_set_mp: pre.cpu_set_mp, ..*snap }),
        pre.pt_mp.dom() == snap.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(pt)] snap.pt_mp.dom().contains(pt) ==> {
            &&& pre.pt_mp.spec_index(pt).locking_thread() == snap.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_1g()
            &&& pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == snap.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).lower.pt_window_locks
        },
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.cpu_set_mp.unchanged_except(&snap.cpu_set_mp, pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed()
            == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
        snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().read_held_by(cpu_id),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u()
            == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().without_reader(cpu_id),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: true }),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
{
    kernel_cpu_tlb_flushed_cpu_set_runlocked_and_progress_changed_implies_u_step(snap, pre, post, cpu_id, ctn_ptr, thrd_ptr);
    unmap_2m_flush_step_pre_from_k(pre, lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, pagetable, pcid, range);
    assert(unmap_2m_flush_step_pre(kernel_k_to_kernel_u(*snap), cpu_id)) by { reveal(unmap_2m_flush_step_pre); };
    reveal(unmap_2m_record_flush_step); reveal(unmap_2m_middle_step);
}

/// 2M quota refunds to the caller's container chain from the refund snapshots `refunds` to `posts`, taken from `entry` held as `held`
/// after the flush is recorded, which credit the thread's container only with the thread's direct pending amount and only when it
/// would take the thread's quota past the cap, after middle steps that start at `start` leave only middle steps.
pub(super) proof fn unmap_2m_container_refund_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, refunds: Seq<KernelK>, posts: Seq<KernelK>, entry: &KernelK, held: &LocalContext, cpu_id: CpuId,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, pagetable: RwLockPageTableRoot, range: VaRange2m,
)
    requires
        0 <= start <= before.len(),
        steps.view().len() == before.len() + refunds.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_2m_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        posts.len() == refunds.len(),
        entry.inv(),
        typed_lock_maps_aligned(entry, held),
        held.cpu_id() == cpu_id,
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(held.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.process_lock_map(), entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc, TypedLockMode::Write) || !thread_is_dangling(entry.thrd_mp.spec_index(thrd_ptr)),
        typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Read),
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: true }),
        entry.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view() == 0
            || entry.thrd_mp.spec_index(thrd_ptr).view().quota_2m + entry.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view() > THREAD_QUOTA_2M_REFUND_CAP,
        !entry.prc_mp.spec_index(prc_ptr).view().zombie,
        entry.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        forall|k: int| #![trigger refunds[k]] 0 <= k < refunds.len() ==> {
            let thread = entry.thrd_mp.spec_index(thrd_ptr).view();
            let q_pre = refunds[k].allc_2m_mp.spec_index(refunds[k].ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().allc_ptr_2m).quota.view().view();
            let q_post = posts[k].allc_2m_mp.spec_index(posts[k].ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().allc_ptr_2m).quota.view().view();
            &&& steps.view()[before.len() + k].old_u == kernel_k_to_kernel_u(refunds[k])
            &&& kernel_u_container_quota_2m_increased(steps.view()[before.len() + k].old_u, steps.view()[before.len() + k].new_u, thread.owning_ctn)
            &&& steps.view()[before.len() + k].new_u == kernel_k_to_kernel_u(posts[k])
            &&& posts[k] == (KernelK { cpu_op: posts[k].cpu_op, thrd_mp: posts[k].thrd_mp, allc_2m_mp: posts[k].allc_2m_mp, ..refunds[k] })
            &&& q_post != q_pre ==> 0 < thread.direct_free_quota_pending_2m.view() && q_post == q_pre + thread.direct_free_quota_pending_2m.view()
            &&& refunds[k].inv()
            &&& typed_lock_maps_aligned(&refunds[k], held)
            &&& refunds[k].thrd_mp.dom().contains(thrd_ptr)
            &&& refunds[k].thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_2m: refunds[k].thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m,
                indirect_free_quota_pending_2m: refunds[k].thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m, ..entry.thrd_mp.spec_index(thrd_ptr).view() })
            &&& held_processes_unchanged(entry.prc_mp, refunds[k].prc_mp, held)
            &&& held_cpus_unchanged(entry.cpu_arr, refunds[k].cpu_arr, held)
            &&& refunds[k].cpu_op.view().view()[held.cpu_id() as int] == entry.cpu_op.view().view()[held.cpu_id() as int]
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
{
    refund_unmap_2m_steps_from_k(steps.view(), before.len() as int, refunds, posts, entry, held, thrd_ptr, refunds.len() as int);
    reveal(unmap_2m_middle_step); reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step);
}

/// Moving the direct pending 2M quota of the running thread `thrd_ptr` into its 2M quota, which stays at most
/// `THREAD_QUOTA_2M_REFUND_CAP`, from `pre` to `post` after the flush is recorded and under the unmap locks, and recording it after
/// middle steps that start at `start` leaves only middle steps.
pub(super) proof fn unmap_2m_thread_refund_middle_steps_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, range: VaRange2m,
)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> unmap_2m_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lctx.pagetable_lock_map().dom().contains(pagetable),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.pt_mp.dom().contains(pagetable),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Unmap2m { range, unmapped: range.len, flushed: true }),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_2m: post.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            direct_free_quota_pending_2m: post.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m < post.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= THREAD_QUOTA_2M_REFUND_CAP,
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> unmap_2m_middle_step(steps.view()[j], cpu_id),
{
    reveal(unmap_2m_middle_step); reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step);
    write_held_context_implies_projected_context_write_locked(pre, lctx, cpu_id, prc_ptr, thrd_ptr, None);
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write) {
        pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    } else {
        pre.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    kernel_pagetable_mappings_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, prc_ptr); kernel_thread_projection_at(pre, thrd_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU { quota_2m: post.thrd_mp.spec_index(thrd_ptr).view().quota_2m, ..pre_u.thrd_mp[thrd_ptr] }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}
} // verus!
