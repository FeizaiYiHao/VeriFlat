use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;
use super::syscall_mmap_2m_fill_structure::mmap_2m_fill_range_structure;
use super::syscall_mmap_2m_map_range::mmap_2m_map_leaves_and_finish;
use super::syscall_mmap_2m_precheck::{mmap_2m_precheck, Mmap2mPrecheck};
use super::syscall_mmap_2m_spec::*;
use super::syscall_mmap_2m_trace::*;

verus! {
/// At the start of the fill section, with `cpu_id` and its current `thrd_ptr` write-held since the recorded hold step and
/// the thread's quota sufficient: write-locks the process pagetable and, if `va_range` is free, holds its existing 2M windows,
/// installs every missing L4 and L3 directory of the range, downgrades to a read lock, and maps the range with the recorded
/// steps; otherwise releases every lock and records the release step.
pub(super) fn mmap_2m_fill_enter(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, va_range: &VaRange2m,
    cover: &VaRange4k, alloc_ptr_4k: RwLockPageAllocatorPtr, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        mmap_2m_trace_after_hold(old(steps).view(), cpu_id, *va_range),
        old(steps).view().len() == 1,
        !(range == 0 || range > usize::MAX / 0x200000 || !spec_va_2m_valid(va) || va >= usize::MAX - range * 0x200000 || !spec_va_2m_range_valid(va, range)),
        *va_range == spec_va_range_2m(va, range),
        va_range.wf(),
        va_range.len > 0,
        *cover == va_range.covering_4k_range(),
        cover.wf(),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: thread_lock_perm.token() }),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m >= range,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 2 * range,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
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
        ret == mmap_2m_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range),
        ret is Success ==> 0 < final(steps).view().len(),
        ret is Success ==> final(steps).view()[1].old_u == kernel_k_to_kernel_u(*old(krnl)),
        ret is Success ==> mmap_2m_syscall_trace(final(steps).view(), cpu_id, va, range, Map2mPhase::Fill),
        ret is Success ==> mmap_2m_syscall_success_mapped(final(krnl), cpu_id, va, range),
        !(ret is Success) ==> final(steps).view().len() == 2 && mmap_2m_syscall_failure_trace(final(steps).view(), cpu_id, va, range)
            && final(steps).view()[1].old_u == kernel_k_to_kernel_u(*old(krnl)),
{
    let ghost entry_lctx = *lctx;
    let Tracked(pagetable_lock_perm) = krnl.wlock_pagetable(pagetable_ptr, Tracked(&mut *lctx));
    let ghost checked = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    let (precheck, Ghost(found), Ghost(at)) = mmap_2m_precheck(krnl, va_range, cover, pagetable_ptr, Tracked(&*lctx), Tracked(&pagetable_lock_perm));
    let (ready, invalid) = match precheck { Mmap2mPrecheck::Ready => (true, false), Mmap2mPrecheck::Invalid => (false, true), Mmap2mPrecheck::InUse => (false, false) };
    if !ready {
        let ret = if invalid { RetValueType::Error } else { RetValueType::ErrorVaInUse };
        proof { cpu_op_wf_at(old(steps).snapshot_k().cpu_op.view().view(), old(steps).snapshot_k().cpu_arr, cpu_id); mmap_2m_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, ret, if invalid { None } else { Some(checked) }, found, at); }
        krnl.wunlock_pagetable(pagetable_ptr, Tracked(&mut *lctx), Tracked(pagetable_lock_perm));
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
            assert(steps.view().len() == 2 && mmap_2m_syscall_failure_trace(steps.view(), cpu_id, va, range) && steps.view()[1].old_u == kernel_k_to_kernel_u(old(steps).snapshot_k())) by {
                kernel_cpu_thread_lock_states_changed_implies_u_step(&old(steps).snapshot_k(), &*krnl, &entry_lctx, cpu_id, thrd_ptr, Some(pagetable_ptr));
                mmap_2m_release_step_from_u(&old(steps).snapshot_k(), kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr);
                mmap_2m_trace_release_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, va, range);
            };
        }
        ret
    } else {
        mmap_2m_fill_and_map_ready_range(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, va_range, cover, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr,
            pagetable_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm), Tracked(pagetable_lock_perm), Ghost(entry_lctx), Ghost(checked));
        RetValueType::Success
    }
}

/// The free-range branch of `mmap_2m_fill_enter`, after the pagetable's write lock and a Ready precheck, against its own entry state:
/// `entry_lctx` is the context before the lock and `checked` the checked table. Holds the range's windows, fills its directories,
/// downgrades and maps it with the recorded steps.
#[inline(always)]
fn mmap_2m_fill_and_map_ready_range(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, va_range: &VaRange2m,
    cover: &VaRange4k, alloc_ptr_4k: RwLockPageAllocatorPtr, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
    Tracked(pagetable_lock_perm): Tracked<LockPerm>, Ghost(entry_lctx): Ghost<LocalContext>, Ghost(checked): Ghost<WholePageTable>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == entry_lctx.cpu_id(),
        old(steps).snapshot_k().inv(),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
        entry_lctx.lock_phase() is Acquire,
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        mmap_2m_trace_after_hold(old(steps).view(), cpu_id, *va_range),
        old(steps).view().len() == 1,
        !(range == 0 || range > usize::MAX / 0x200000 || !spec_va_2m_valid(va) || va >= usize::MAX - range * 0x200000 || !spec_va_2m_range_valid(va, range)),
        *va_range == spec_va_range_2m(va, range),
        va_range.wf(),
        va_range.len > 0,
        *cover == va_range.covering_4k_range(),
        cover.wf(),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == entry_lctx.thread_id(),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: entry_lctx.thread_id(), lock_id: cpu_lock_perm.token() }),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(steps).snapshot_k().ctn_mp.dom().contains(ctn_ptr),
        old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(steps).snapshot_k().allc_4k_mp.dom().contains(alloc_ptr_4k),
        old(steps).snapshot_k().prc_mp.dom().contains(prc_ptr),
        !old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).view().zombie,
        old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        old(steps).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == entry_lctx.thread_id(),
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() == (RwLockState::Write { thrd_id: entry_lctx.thread_id(), lock_id: thread_lock_perm.token() }),
        !old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable_ptr,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_2m >= range,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 2 * range,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(steps).snapshot_k().pt_mp.dom().contains(pagetable_ptr),
        typed_lock_map_contains_mode(entry_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(entry_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        entry_lctx.cpu_lock_map().dom() =~= set![cpu_id],
        entry_lctx.thread_lock_map().dom() =~= set![thrd_ptr],
        entry_lctx.pagetable_lock_map().dom().is_empty(),
        entry_lctx.pagetable_window_lock_map().dom().is_empty(),
        entry_lctx.page_lock_map().dom().is_empty(),
        entry_lctx.container_lock_map().dom().is_empty(),
        entry_lctx.process_lock_map().dom().is_empty(),
        entry_lctx.endpoint_lock_map().dom().is_empty(),
        entry_lctx.scheduler_lock_map().dom().is_empty(),
        entry_lctx.pcid_allocator_lock_map().dom().is_empty(),
        entry_lctx.pcid_counter_lock_map().dom().is_empty(),
        entry_lctx.cpu_set_lock_map().dom().is_empty(),
        entry_lctx.iommu_table_lock_map().dom().is_empty(),
        entry_lctx.iommu_root_table_lock_map().dom().is_empty(),
        entry_lctx.allocator_quota_4k_lock_map().dom().is_empty(),
        entry_lctx.allocator_cache_4k_lock_map().dom().is_empty(),
        entry_lctx.allocator_global_pool_4k_lock_map().dom().is_empty(),
        entry_lctx.allocator_quota_2m_lock_map().dom().is_empty(),
        entry_lctx.allocator_cache_2m_lock_map().dom().is_empty(),
        entry_lctx.allocator_global_pool_2m_lock_map().dom().is_empty(),
        entry_lctx.allocator_quota_1g_lock_map().dom().is_empty(),
        entry_lctx.allocator_cache_1g_lock_map().dom().is_empty(),
        entry_lctx.allocator_global_pool_1g_lock_map().dom().is_empty(),
        entry_lctx.cpu_offline_flag_lock_map().dom().is_empty(),
        entry_lctx.pcid_needflush_lock_map().dom().is_empty(),
        pagetable_tlb_entries_present(old(krnl).cpu_tlb, old(krnl).cpu_arr, old(krnl).pcid_needflush, pagetable_ptr, whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.all_windows_unlocked(),
        !(old(krnl).prc_mp.spec_index(old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.prc_ptr).view().state.view() is TablesEmptied)
            && !(old(krnl).prc_mp.spec_index(old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.prc_ptr).view().state.view() is Zombie)
            ==> old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.no_hidden_user_l4_l3_entries(),
        old(lctx).cpu_id() == entry_lctx.cpu_id(),
        old(krnl).inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { pt_mp: old(krnl).pt_mp, ..old(steps).snapshot_k() }),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, pagetable_ptr),
        old(krnl).pt_mp.lock_id_by_key(pagetable_ptr) == old(steps).snapshot_k().pt_mp.lock_id_by_key(pagetable_ptr),
        forall|other_pagetable: RwLockPageTableRoot|
            #![trigger old(krnl).pt_mp.lock_id_by_key(other_pagetable)]
            other_pagetable != pagetable_ptr && old(steps).snapshot_k().pt_mp.dom().contains(other_pagetable)
                ==> old(krnl).pt_mp.dom().contains(other_pagetable) && old(krnl).pt_mp.lock_id_by_key(other_pagetable) == old(steps).snapshot_k().pt_mp.lock_id_by_key(other_pagetable),
        old(lctx).thread_id() == entry_lctx.thread_id(),
        old(lctx).lock_phase() == entry_lctx.lock_phase(),
        !old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).locked(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).wlocked_by(old(lctx)),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: pagetable_lock_perm.token() }),
        old(krnl).pt_mp.spec_index(pagetable_ptr).inv(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher == old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).view().higher,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view_rodata() == old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).view_rodata(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr),
        old(krnl).pt_mp.spec_index(pagetable_ptr).being_killed() == old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).being_killed(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).killer_info() == old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).killer_info(),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.lock_id() == old(steps).snapshot_k().pt_mp.lock_id_by_key(pagetable_ptr),
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::PageTable(pagetable_ptr), TypedHeldLock { lock_id: old(krnl).pt_mp.lock_id_by_key(pagetable_ptr), mode: TypedLockMode::Write }),
        checked == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr),
        !(spec_v2l4index(va_range.start) < whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end()),
        forall|j: int| #![trigger va_range.view()[j]] 0 <= j < va_range.len ==> {
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
            let idx = spec_va2index(va_range.view()[j]);
            &&& !table.mapping_1g().dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
            &&& !table.mapping_2m().dom().contains(va_range.view()[j])
            &&& forall|l1i: L1Index| #![trigger table.mapping_4k().dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i)))] pei_valid(l1i)
                ==> !table.mapping_4k().dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i)))
        },
        forall|w: WindowVa| #![trigger va_range_2m_windows(va_range.covering_4k_range()).contains(w)] va_range_2m_windows(va_range.covering_4k_range()).contains(w) ==> {
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
            &&& !table.mapping_2m().dom().contains(w.va)
            &&& forall|l1i: L1Index| #![trigger table.mapping_4k().dom().contains(spec_index2va((spec_v2l4index(w.va), spec_v2l3index(w.va), spec_v2l2index(w.va), l1i)))]
                pei_valid(l1i) ==> !table.mapping_4k().dom().contains(spec_index2va((spec_v2l4index(w.va), spec_v2l3index(w.va), spec_v2l2index(w.va), l1i)))
        },
    ensures
        final(lctx).cpu_id() == entry_lctx.cpu_id(),
        final(lctx).thread_id() == entry_lctx.thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        RetValueType::Success == mmap_2m_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range),
        0 < final(steps).view().len(),
        final(steps).view()[1].old_u == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        mmap_2m_syscall_trace(final(steps).view(), cpu_id, va, range, Map2mPhase::Fill),
        mmap_2m_syscall_success_mapped(final(krnl), cpu_id, va, range),
{
    proof { cpu_op_wf_at(old(steps).snapshot_k().cpu_op.view().view(), old(steps).snapshot_k().cpu_arr, cpu_id); mmap_2m_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::Success, Some(checked), None, 0); }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::Mmap2m { range: *va_range, mapped: 0, directory: Map2mDirectory::None, phase: Map2mPhase::Fill, flushed: false })),
        Tracked(&*lctx), Tracked(&thread_lock_perm));
    let ghost entered_k = *krnl;
    proof {
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr);
        process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
    }
    let Tracked(existing_perms) = krnl.lock_pagetable_range_existing_windows::<true>(pagetable_ptr, cover, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx));
    let ghost locked_k = *krnl;
    let ghost locked_lctx = *lctx;
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(mmap_2m_trace_after_enter(steps.view(), cpu_id, *va_range, Map2mPhase::Fill)) by {
            kernel_cpu_thread_pagetable_lock_states_and_progress_changed_implies_u_step(&old(steps).snapshot_k(), &entered_k, &entry_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr);
            kernel_thread_quota_4k_and_progress_changed_implies_u_step(&entered_k, &locked_k, &locked_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr);
            mmap_2m_enter_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, prc_ptr, thrd_ptr);
            mmap_2m_fill_enter_step_from_u(&old(steps).snapshot_k(), kernel_k_to_kernel_u(entered_k), kernel_k_to_kernel_u(locked_k), cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, va,
                range, *va_range, whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, locked_k.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
                locked_k.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), entered_k.pt_mp.spec_index(pagetable_ptr).view().higher.prc_ptr);
            mmap_2m_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(locked_k), cpu_id, *va_range, Map2mPhase::Fill);
        };
        process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
    }
    let ghost entered = steps.view();
    let Tracked(window_perms) = mmap_2m_fill_range_structure(krnl, va_range, cover, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr, cpu_id, pagetable_ptr, Tracked(&mut *lctx),
        Tracked(&mut *steps), Tracked(&thread_lock_perm), Tracked(&pagetable_lock_perm), Tracked(existing_perms));
    proof { krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }
    let ghost filled_k = *krnl;
    let ghost filled_lctx = *lctx;
    let ghost filled_steps = steps.view();
    let Tracked(pagetable_read_perm) = krnl.downgrade_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx), Tracked(pagetable_lock_perm));
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::Mmap2m { range: *va_range, mapped: 0, directory: Map2mDirectory::None, phase: Map2mPhase::Filled, flushed: false })),
        Tracked(&*lctx), Tracked(&thread_lock_perm));
    let ghost downgraded_k = *krnl;
    proof {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
        assert_maps_equal!(downgraded_k.pt_lower.view(), filled_k.pt_lower.view().insert(pagetable_ptr, downgraded_k.pt_lower.view().spec_index(pagetable_ptr)));
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kernel_pagetable_downgraded_and_progress_changed_implies_u_step(&filled_k, &downgraded_k, &filled_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr);
        process_cpu_wf_at(filled_k.prc_mp, filled_k.cpu_arr, cpu_id); process_pagetable_wf_process_at(filled_k.prc_mp, filled_k.pt_mp, prc_ptr);
        mmap_2m_downgrade_step_from_u(&filled_k, kernel_k_to_kernel_u(downgraded_k), cpu_id, prc_ptr, thrd_ptr, pagetable_ptr,
            whole_pagetable(downgraded_k.pt_mp, downgraded_k.pt_lower.view(), pagetable_ptr).lower.pt_window_locks);
        mmap_2m_middle_steps_from_downgrade(&*steps, filled_steps, entered.len() as int, cpu_id);
        process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
        broadcast use spec_va_2m_valid_index_roundtrip;
    }
    mmap_2m_map_leaves_and_finish(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, va_range, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr,
        Ghost(Map2mPhase::Fill), Ghost(entered), Ghost(whole_pagetable(filled_k.pt_mp, filled_k.pt_lower.view(), pagetable_ptr)), Tracked(thread_lock_perm),
        Tracked(pagetable_read_perm), Tracked(cpu_lock_perm), Tracked(window_perms));
}
} // verus!
