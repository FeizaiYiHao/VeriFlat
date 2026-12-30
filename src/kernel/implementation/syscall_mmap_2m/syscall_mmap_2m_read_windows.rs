// Module group: `syscall_mmap_2m_finish`, `syscall_mmap_2m_read_windows`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_mmap_2m_spec::*;
use super::syscall_mmap_2m_trace::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use super::syscall_mmap_2m_map_range::mmap_2m_map_leaves_and_finish;
use super::syscall_mmap_2m_precheck::{mmap_2m_precheck, Mmap2mPrecheck};

// ---- syscall_mmap_2m_finish.rs ----
verus! {
/// With every page of `va_range` mapped by a present, writable, executable 2M leaf of the read-held pagetable, while holding
/// `cpu_id`, its current `thrd_ptr` and the 2M windows of the range: clears the thread's progress, releases the windows, the
/// pagetable, the thread and the cpu, and records the exit step that completes the syscall trace.
pub(super) fn mmap_2m_unlock_range_and_finish(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, va_range: &VaRange2m,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot, Ghost(enter_phase): Ghost<Map2mPhase>, Ghost(flushed): Ghost<bool>,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(pagetable_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(window_perms): Tracked<Map<WindowVa, LockPerm>>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        range > 0,
        va_4k_valid(va),
        *va_range == spec_va_range_2m(va, range),
        va_range.wf(),
        enter_phase is Read || enter_phase is Fill,
        mmap_2m_trace_after_middle(old(steps).view(), cpu_id, *va_range, enter_phase),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Mmap2m {
            range: *va_range, mapped: range, directory: Map2mDirectory::None, phase: if enter_phase is Read { Map2mPhase::Read } else { Map2mPhase::Filled }, flushed
        }),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.token()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= spec_v2l4index(va_range.start),
        va_range.covering_4k_range().wf(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.spec_mapping_4k_va_range_windows_exist(&va_range.covering_4k_range()),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == pagetable_ptr && va_range_2m_windows(va_range.covering_4k_range()).contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(va_range.covering_4k_range()).contains(w)] va_range_2m_windows(va_range.covering_4k_range()).contains(w) ==> {
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
            let l2_page = table.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va));
            &&& window_perms.dom().contains(w)
            &&& window_perms.index(w).state() is WriteLock
            &&& window_perms.index(w).thread_id() == old(lctx).thread_id()
            &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (pagetable_ptr, w), TypedLockMode::Write)
            &&& table.lower.l2_locking_thread(l2_page, spec_v2l2index(w.va)) == (RwLockState::Write { thrd_id: window_perms.index(w).thread_id(), lock_id: window_perms.index(w).token() })
            &&& table.window_leaves_present(w)
            &&& !table.lower.window_stale_cpus.dom().contains((l2_page, spec_v2l2index(w.va)))
            &&& !table.lower.l2_entry_hides_l1(l2_page, spec_v2l2index(w.va))
        },
        forall|j: int| #![trigger va_range.view()[j]] 0 <= j < va_range.len ==> {
            let post = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
            &&& post.mapping_2m().dom().contains(va_range.view()[j])
            &&& post.mapping_2m().spec_index(va_range.view()[j]).present
            &&& post.mapping_2m().spec_index(va_range.view()[j]).write
            &&& !post.mapping_2m().spec_index(va_range.view()[j]).execute_disable
        },
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![pagetable_ptr],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view().len() == old(steps).view().len() + 1,
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        mmap_2m_syscall_trace(final(steps).view(), cpu_id, va, range, enter_phase),
        mmap_2m_syscall_success_mapped(final(krnl), cpu_id, va, range),
{
    let ghost middle_steps = steps.view();
    let ghost exit_start = *krnl;
    let ghost exit_lctx = *lctx;
    let cover_exec = VaRange4k { start: va_range.start, len: range * 512, view: Ghost(va_range.covering_4k_range().view.view()) };
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_lock_perm));
    krnl.unlock_pagetable_range_windows::<false>(pagetable_ptr, &cover_exec, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx), Tracked(window_perms));
    proof { krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr); }
    krnl.runlock_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx), Tracked(pagetable_lock_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    proof { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    let ghost exit_k = *krnl;
    proof {
        steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, thrd_ptr);
        assert(mmap_2m_syscall_trace(steps.view(), cpu_id, va, range, enter_phase)) by {
            kernel_cpu_thread_unlocked_pagetable_runlocked_and_progress_changed_implies_u_step(&exit_start, &exit_k, &exit_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr);
            process_cpu_wf_at(exit_start.prc_mp, exit_start.cpu_arr, cpu_id); process_pagetable_wf_process_at(exit_start.prc_mp, exit_start.pt_mp, prc_ptr);
            mmap_2m_exit_step_from_u(&exit_start, kernel_k_to_kernel_u(exit_k), cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, *va_range,
                whole_pagetable(exit_k.pt_mp, exit_k.pt_lower.view(), pagetable_ptr).lower.pt_window_locks);
            mmap_2m_trace_exit_step(&*steps, middle_steps, kernel_k_to_kernel_u(exit_start), kernel_k_to_kernel_u(exit_k), cpu_id, va, range, enter_phase);
        };
        assert(mmap_2m_syscall_success_mapped(krnl, cpu_id, va, range)) by { va_range.wf_implies_view_index_is_start_plus_offset(); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); };
    }
}
} // verus!

// ---- syscall_mmap_2m_read_windows.rs ----
verus! {
/// With `pagetable_ptr` just read-locked through `pagetable_lock_perm` from `pre_k` and `pre_lctx`, which met the entry
/// conditions of the read section, `va_range` above the kernel L4 entries and every 2M window of it present: holds those
/// windows and maps the range with the recorded steps when it is free, or releases every lock and finishes without recording
/// a step when it is not.
pub(super) fn mmap_2m_read_lock_windows_and_map(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, va_range: &VaRange2m,
    cover: &VaRange4k, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    Ghost(entry_lctx): Ghost<LocalContext>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>, Tracked(pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == pre_lctx.cpu_id(),
        pre_k.inv(),
        pre_lctx.lock_phase() is Acquire,
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        old(steps).view().len() == 0,
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &pre_k),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, pre_k.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &pre_k),
        !(range == 0 || range > usize::MAX / 0x200000 || !spec_va_2m_valid(va) || va >= usize::MAX - range * 0x200000 || !spec_va_2m_range_valid(va, range)),
        *va_range == spec_va_range_2m(va, range),
        va_range.wf(),
        va_range.len > 0,
        *cover == va_range.covering_4k_range(),
        cover.wf(),
        pre_k == (KernelK { cpu_arr: pre_k.cpu_arr, cpu_op: pre_k.cpu_op, thrd_mp: pre_k.thrd_mp, ..old(steps).snapshot_k() }),
        pre_k.cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        pre_k.cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
        pre_k.cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: pre_lctx.thread_id(), lock_id: cpu_lock_perm.token() }),
        pre_k.cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre_k.cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == pre_lctx.thread_id(),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre_k.ctn_mp.dom().contains(ctn_ptr),
        pre_k.prc_mp.dom().contains(prc_ptr),
        !pre_k.prc_mp.spec_index(prc_ptr).view().zombie,
        pre_k.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre_k.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        pre_k.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        pre_k.thrd_mp.dom().contains(thrd_ptr),
        pre_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), pre_k.thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), &pre_lctx, thread_lock_perm),
        !pre_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable_ptr,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().quota_2m >= range,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 2 * range,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !pre_k.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        pre_k.pt_mp.dom().contains(pagetable_ptr),
        typed_lock_map_contains_mode(pre_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        pre_lctx.cpu_lock_map().dom() =~= set![cpu_id],
        pre_lctx.thread_lock_map().dom() =~= set![thrd_ptr],
        pre_lctx.pagetable_lock_map().dom().is_empty(),
        pre_lctx.pagetable_window_lock_map().dom().is_empty(),
        pre_lctx.page_lock_map().dom().is_empty(),
        pre_lctx.container_lock_map().dom().is_empty(),
        pre_lctx.process_lock_map().dom().is_empty(),
        pre_lctx.endpoint_lock_map().dom().is_empty(),
        pre_lctx.scheduler_lock_map().dom().is_empty(),
        pre_lctx.pcid_allocator_lock_map().dom().is_empty(),
        pre_lctx.pcid_counter_lock_map().dom().is_empty(),
        pre_lctx.cpu_set_lock_map().dom().is_empty(),
        pre_lctx.iommu_table_lock_map().dom().is_empty(),
        pre_lctx.iommu_root_table_lock_map().dom().is_empty(),
        pre_lctx.allocator_quota_4k_lock_map().dom().is_empty(),
        pre_lctx.allocator_cache_4k_lock_map().dom().is_empty(),
        pre_lctx.allocator_global_pool_4k_lock_map().dom().is_empty(),
        pre_lctx.allocator_quota_2m_lock_map().dom().is_empty(),
        pre_lctx.allocator_cache_2m_lock_map().dom().is_empty(),
        pre_lctx.allocator_global_pool_2m_lock_map().dom().is_empty(),
        pre_lctx.allocator_quota_1g_lock_map().dom().is_empty(),
        pre_lctx.allocator_cache_1g_lock_map().dom().is_empty(),
        pre_lctx.allocator_global_pool_1g_lock_map().dom().is_empty(),
        pre_lctx.cpu_offline_flag_lock_map().dom().is_empty(),
        pre_lctx.pcid_needflush_lock_map().dom().is_empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).hidden_leaves_in_locked_windows(),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(krnl).inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { pt_mp: old(krnl).pt_mp, ..pre_k }),
        old(krnl).pt_mp.unchanged_except(&pre_k.pt_mp, pagetable_ptr),
        old(krnl).pt_mp.lock_id_by_key(pagetable_ptr) == pre_k.pt_mp.lock_id_by_key(pagetable_ptr),
        forall|other_pagetable: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.lock_id_by_key(other_pagetable)] other_pagetable != pagetable_ptr && pre_k.pt_mp.dom().contains(other_pagetable)
            ==> old(krnl).pt_mp.dom().contains(other_pagetable) && old(krnl).pt_mp.lock_id_by_key(other_pagetable) == pre_k.pt_mp.lock_id_by_key(other_pagetable),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() == pre_lctx.lock_phase(),
        rlock_ensures(pre_k.pt_mp.spec_index(pagetable_ptr), old(krnl).pt_mp.spec_index(pagetable_ptr), pre_k.pt_mp.lock_id_by_key(pagetable_ptr), old(lctx), pagetable_lock_perm),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::PageTable(pagetable_ptr), TypedHeldLock { lock_id: old(krnl).pt_mp.lock_id_by_key(pagetable_ptr), mode: TypedLockMode::Read }),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end <= spec_va2index(va).0,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.spec_mapping_4k_va_range_windows_exist(cover),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).no_locks_held(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(lctx).lock_phase() is Release,
        final(krnl).all_objects_unlocked(final(lctx)),
        ret == mmap_2m_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range),
        ret is Success ==> mmap_2m_syscall_trace(final(steps).view(), cpu_id, va, range, Map2mPhase::Read) && kernel_k_to_kernel_u(old(steps).snapshot_k()) == final(steps).view()[0].old_u,
        ret is Success ==> mmap_2m_syscall_success_mapped(final(krnl), cpu_id, va, range),
        !(ret is Success) ==> final(steps).view().len() == 0,
{
    proof {
        pre_k.pt_mp.typed_lock_map_aligned_locked_at(pre_lctx.pagetable_lock_map(), pre_lctx.thread_id(), pagetable_ptr); pagetable_objects_wf_implies_map_perms_wf(pre_k.pt_mp); pagetable_objects_wf_at(pre_k.pt_mp, pagetable_ptr);
        pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr);
    }
    let ghost unlocked_windows = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks;
    let Tracked(window_perms) = krnl.lock_pagetable_range_windows::<false>(pagetable_ptr, cover, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx));
    let ghost checked = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    let (precheck, Ghost(found), Ghost(at)) = mmap_2m_precheck(krnl, va_range, cover, pagetable_ptr, Tracked(&*lctx), Tracked(&pagetable_lock_perm));
    let ready = match precheck { Mmap2mPrecheck::Ready => true, _ => false };
    if !ready {
        krnl.unlock_pagetable_range_windows::<false>(pagetable_ptr, cover, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx), Tracked(window_perms));
        proof { assert_maps_equal!(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, unlocked_windows); }
        mmap_4k_unlock_read_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, pagetable_ptr, Tracked(pagetable_lock_perm), Tracked(thread_lock_perm),
            Tracked(cpu_lock_perm));
        proof { cpu_op_wf_at(old(steps).snapshot_k().cpu_op.view().view(), old(steps).snapshot_k().cpu_arr, cpu_id); mmap_2m_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::ErrorVaInUse, Some(checked), found, at); }
        return RetValueType::ErrorVaInUse;
    }
    proof { cpu_op_wf_at(old(steps).snapshot_k().cpu_op.view().view(), old(steps).snapshot_k().cpu_arr, cpu_id); mmap_2m_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::Success, Some(checked), None, 0); }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::Mmap2m { range: *va_range, mapped: 0, directory: Map2mDirectory::None, phase: Map2mPhase::Read, flushed: false })),
        Tracked(&*lctx), Tracked(&thread_lock_perm));
    let ghost entered_k = *krnl;
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(mmap_2m_trace_after_enter(steps.view(), cpu_id, *va_range, Map2mPhase::Read)) by {
            kernel_cpu_thread_wlocked_pagetable_rlocked_and_progress_changed_implies_u_step(&old(steps).snapshot_k(), &entered_k, &entry_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr);
            mmap_2m_enter_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, prc_ptr, thrd_ptr);
            mmap_2m_enter_step_from_u(&old(steps).snapshot_k(), kernel_k_to_kernel_u(entered_k), cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, va, range, *va_range,
                Map2mPhase::Read, whole_pagetable(entered_k.pt_mp, entered_k.pt_lower.view(), pagetable_ptr).lower.pt_window_locks);
            mmap_2m_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(entered_k), cpu_id, *va_range, Map2mPhase::Read);
        };
        broadcast use spec_va_2m_valid_index_roundtrip;
    }
    let ghost entered = steps.view();
    mmap_2m_map_leaves_and_finish(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, va_range, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr,
        Ghost(Map2mPhase::Read), Ghost(entered), Ghost(checked), Tracked(thread_lock_perm), Tracked(pagetable_lock_perm), Tracked(cpu_lock_perm), Tracked(window_perms));
    RetValueType::Success
}
} // verus!
