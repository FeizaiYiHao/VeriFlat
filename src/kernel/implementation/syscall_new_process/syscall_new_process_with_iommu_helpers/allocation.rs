// Module group: `allocation`, `commit`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::assert_sets_equal;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(all(not(feature = "split-crates"), verus_keep_ghost))]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
use super::super::syscall_new_process_spec::*;
use super::super::syscall_new_process_trace::*;
use super::super::syscall_new_process_with_iommu_publish::publish_staged_process_with_iommu;
use super::*;
use super::super::syscall_new_process_enter::enter_new_process_commit;
use super::super::syscall_new_process_share_finish::share_and_finish_new_process;

// ---- allocation.rs ----
verus! {
pub(super) fn allocate_new_process_with_iommu_pages(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    current_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, Tracked(current_thread_lock_perm): Tracked<&LockPerm>,
) -> (ret: (PagePtr, PagePtr, PagePtr, PagePtr, PagePtr, Tracked<LockPerm>, Tracked<LockPerm>, Tracked<LockPerm>, Tracked<LockPerm>, Tracked<LockPerm>))
    requires
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).inv(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 5,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(lctx).page_lock_map().dom().is_empty(),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        final(krnl).inv(),
        final(steps).snapshot_k() == *final(krnl),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        ret.0 != ret.1 && ret.0 != ret.2 && ret.0 != ret.3 && ret.0 != ret.4 && ret.1 != ret.2 && ret.1 != ret.3 && ret.1 != ret.4 && ret.2 != ret.3 && ret.2 != ret.4 && ret.3 != ret.4,
        page_ptr_valid(ret.0) && page_ptr_valid(ret.1) && page_ptr_valid(ret.2) && page_ptr_valid(ret.3) && page_ptr_valid(ret.4),
        final(lctx).page_lock_map().dom() == set![page_ptr2page_index(ret.0), page_ptr2page_index(ret.1), page_ptr2page_index(ret.2), page_ptr2page_index(ret.3), page_ptr2page_index(ret.4)],
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![ret.0, ret.1, ret.2, ret.3, ret.4],
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.1)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.2)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.3)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.4)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.1)).view().view().owning_ctn == ctn_ptr,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.2)).view().view().owning_ctn == ctn_ptr,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.3)).view().view().owning_ctn == ctn_ptr,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.4)).view().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.0), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.1), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.2), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.3), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.4), TypedLockMode::Write),
        ret.5.view().state() is WriteLock && ret.5.view().thread_id() == final(lctx).thread_id() && ret.5.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().locking_thread()->Write_lock_id,
        ret.6.view().state() is WriteLock && ret.6.view().thread_id() == final(lctx).thread_id() && ret.6.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.1)).view().locking_thread()->Write_lock_id,
        ret.7.view().state() is WriteLock && ret.7.view().thread_id() == final(lctx).thread_id() && ret.7.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.2)).view().locking_thread()->Write_lock_id,
        ret.8.view().state() is WriteLock && ret.8.view().thread_id() == final(lctx).thread_id() && ret.8.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.3)).view().locking_thread()->Write_lock_id,
        ret.9.view().state() is WriteLock && ret.9.view().thread_id() == final(lctx).thread_id() && ret.9.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.4)).view().locking_thread()->Write_lock_id,
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, final(krnl).pcid_allc_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
{
    hide(spec_page_ptr2page_index);
    let (pages, Tracked(mut page_lock_perms)) = allocate_free_4k_pages::<5>(krnl, current_thrd_ptr, ctn_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(current_thread_lock_perm));
    let process_pg_ptr = *pages.get(0);
    let pagetable_pg_ptr = *pages.get(1);
    let l4_pg_ptr = *pages.get(2);
    let iommu_table_pg_ptr = *pages.get(3);
    let iommu_l4_pg_ptr = *pages.get(4);
    proof {
        assert(page_lock_perms.dom().contains(process_pg_ptr)
            && page_lock_perms.dom().contains(pagetable_pg_ptr) && page_lock_perms.dom().contains(l4_pg_ptr) && page_lock_perms.dom().contains(iommu_table_pg_ptr) && page_lock_perms.dom().contains(iommu_l4_pg_ptr)) by {
            pages.view().to_set_ensures();
        };
        assert(krnl.thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr]) by {
            pages.view().to_set_ensures();
            assert_sets_equal!(krnl.thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr]);
        };
    }
    let tracked process_page_lock_perm = page_lock_perms.tracked_remove(process_pg_ptr);
    let tracked pagetable_page_lock_perm = page_lock_perms.tracked_remove(pagetable_pg_ptr);
    let tracked l4_page_lock_perm = page_lock_perms.tracked_remove(l4_pg_ptr);
    let tracked iommu_table_page_lock_perm = page_lock_perms.tracked_remove(iommu_table_pg_ptr);
    let tracked iommu_l4_page_lock_perm = page_lock_perms.tracked_remove(iommu_l4_pg_ptr);
    (process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr, Tracked(process_page_lock_perm), Tracked(pagetable_page_lock_perm), Tracked(l4_page_lock_perm), Tracked(iommu_table_page_lock_perm), Tracked(iommu_l4_page_lock_perm))
}
}

// ---- commit.rs ----
verus! {
pub(in super::super) fn commit_new_process_with_iommu_and_endpoint(
    krnl: &mut KernelK, source_range: &VaRange4k, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr,
    allc_ptr: RwLockPageAllocatorPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, source_pagetable_ptr: RwLockPageTableRoot,
    edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, pcid: Pcid, cpu_lock_perm: Tracked<LockPerm>,
    pcid_allocator_lock_perm: Tracked<LockPerm>, parent_lock_perm: Tracked<LockPerm>, current_thread_lock_perm: Tracked<LockPerm>,
    source_pagetable_lock_perm: Tracked<LockPerm>, endpoint_lock_perm: Tracked<LockPerm>, source_window_perms: Tracked<Map<WindowVa, LockPerm>>,
    initial_regs: &Registers, uses_fp: bool,
) -> (ret: (RwLockProcessPtr, RwLockPageTableRoot, RwLockThreadPtr))
    requires
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp,
            pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, pcid_allc_mp: old(krnl).pcid_allc_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, parent_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, source_pagetable_ptr),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).lock_state_u() == old(steps).snapshot_k().pt_mp.spec_index(source_pagetable_ptr).lock_state_u().with_reader(cpu_id),
        old(krnl).pt_lower.view() =~= old(steps).snapshot_k().pt_lower.view().insert(source_pagetable_ptr, old(krnl).pt_lower.view().spec_index(source_pagetable_ptr)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range, cpu_id),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        old(steps).snapshot_k().prc_mp.spec_index(parent_ptr).locking_thread() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
        old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).locking_thread() is None,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).edp_mp.unchanged_except(&old(steps).snapshot_k().edp_mp, edp_ptr),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        edp_idx_valid(edp_idx),
        source_range.wf(),
        source_range.len > 0,
        source_range.len <= (usize::MAX - 6) / 3,
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &KernelK { pcid_allc_mp: old(steps).snapshot_k().pcid_allc_mp, ..*old(krnl) }),
        old(krnl).pcid_allc_mp.unchanged_except(&old(steps).snapshot_k().pcid_allc_mp, pcid_allc_ptr),
        old(steps).snapshot_k().pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().len() > 0,
        pcid == old(steps).snapshot_k().pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().last(),
        old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view() == old(steps).snapshot_k().pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().drop_last(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr == sched_ptr,
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        old(krnl).pcid_allc_mp.dom().contains(pcid_allc_ptr),
        typed_lock_map_contains_mode(old(lctx).pcid_allocator_lock_map(), pcid_allc_ptr, TypedLockMode::Write),
        pcid_allocator_lock_perm.view().state() is WriteLock,
        pcid_allocator_lock_perm.view().thread_id() == old(lctx).thread_id(),
        pcid_allocator_lock_perm.view().token() == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_ptr),
        old(krnl).prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        !old(krnl).prc_mp.spec_index(parent_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_ptr).view().state.view() is Zombie,
        parent_lock_perm.view().state() is WriteLock,
        parent_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_lock_perm.view().token() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == source_pagetable_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 6 + 3 * source_range.len,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() == Some(pcid),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        current_thread_lock_perm.view().state() is WriteLock,
        current_thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).edp_mp.dom().contains(edp_ptr),
        old(krnl).edp_mp.spec_index(edp_ptr).is_init(),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !old(krnl).edp_mp.spec_index(edp_ptr).being_killed(),
        old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((current_thrd_ptr, edp_idx)),
        endpoint_lock_perm.view().state() is WriteLock,
        endpoint_lock_perm.view().thread_id() == old(lctx).thread_id(),
        endpoint_lock_perm.view().token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.view().state() is ReadLock,
        source_pagetable_lock_perm.view().thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.view().token()),
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).wf(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).is_io
        },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_window_perms.view().dom().contains(w),
        forall|w: WindowVa| #![trigger source_window_perms.view().dom().contains(w)] source_window_perms.view().dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable_ptr, w), TypedLockMode::Write)
            &&& source_window_perms.view().index(w).state() is WriteLock
            &&& source_window_perms.view().index(w).thread_id() == old(lctx).thread_id()
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: source_window_perms.view().index(w).thread_id(), lock_id: source_window_perms.view().index(w).token() })
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).window_leaves_present(w)
            &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.window_stale_cpus.dom().contains((whole_pagetable(old(krnl).pt_mp,
                old(krnl).pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable_ptr && source_window_perms.view().dom().contains(w)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom() =~= set![parent_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom() =~= set![pcid_allc_ptr],
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        new_process_enter_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, *source_range, Some(edp_idx), true),
    ensures
        old(steps).view().len() as int + source_range.len as int + 3 <= final(steps).view().len() as int,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_process_commit_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id,
            *source_range, *initial_regs, uses_fp, Some(edp_idx), true),
        final(steps).view().last().new_u == kernel_k_to_kernel_u(*final(krnl)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(steps).snapshot_k() == *final(krnl),
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(krnl).prc_mp.dom().contains(ret.0),
        final(krnl).prc_mp.spec_index(ret.0).view().it_ptr == Some(ret.1),
        final(krnl).it_mp.dom().contains(ret.1),
        final(krnl).it_mp.spec_index(ret.1).view().is_empty(),
        final(krnl).thrd_mp.dom().contains(ret.2),
        final(krnl).thrd_mp.spec_index(ret.2).view().state is SCHEDULED,
        final(krnl).thrd_mp.spec_index(ret.2).view().owning_prc == ret.0,
        final(krnl).thrd_mp.spec_index(ret.2).view().owning_ctn == ctn_ptr,
        final(krnl).thrd_mp.spec_index(ret.2).view().edp_descriptors.wf(),
        final(krnl).thrd_mp.spec_index(ret.2).view().edp_descriptors.spec_index(0) == Some(edp_ptr),
{
    hide(typed_lock_map_contains_mode);
    let tracked cpu_lock_perm = cpu_lock_perm.get();
    let tracked parent_lock_perm = parent_lock_perm.get();
    let tracked current_thread_lock_perm = current_thread_lock_perm.get();
    let tracked source_pagetable_lock_perm = source_pagetable_lock_perm.get();
    let tracked endpoint_lock_perm = endpoint_lock_perm.get();
    let tracked source_window_perms = source_window_perms.get();
    let ghost entry_u = kernel_k_to_kernel_u(old(steps).snapshot_k());
    enter_new_process_commit(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, parent_ptr, current_thrd_ptr, pcid_allc_ptr, source_pagetable_ptr, Some(edp_ptr), edp_idx,
        source_range, Tracked(&current_thread_lock_perm), pcid_allocator_lock_perm, Ghost(pcid), Ghost(*initial_regs), Ghost(uses_fp), Ghost(true),
    );
    proof { assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
    let (process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr, Tracked(process_page_lock_perm), Tracked(pagetable_page_lock_perm), Tracked(l4_page_lock_perm),
        Tracked(iommu_table_page_lock_perm), Tracked(iommu_l4_page_lock_perm)) = allocate_new_process_with_iommu_pages(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), current_thrd_ptr, ctn_ptr, cpu_id, Tracked(&current_thread_lock_perm),
    );
    proof {
        assert(!krnl.prc_mp.dom().contains(process_pg_ptr)) by { page_ptr_roundtrip(); if krnl.prc_mp.dom().contains(process_pg_ptr) { process_pages_wf_process_at(krnl.prc_mp, krnl.pg_arr, process_pg_ptr); } };
        assert(!krnl.pt_mp.dom().contains(pagetable_pg_ptr)) by { page_ptr_roundtrip(); if krnl.pt_mp.dom().contains(pagetable_pg_ptr) { pagetable_pages_wf_root_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pagetable_pg_ptr); } };
        assert(!krnl.it_mp.dom().contains(iommu_table_pg_ptr)) by { page_ptr_roundtrip(); if krnl.it_mp.dom().contains(iommu_table_pg_ptr) { iommu_table_pages_wf_root_page_at(krnl.it_mp, krnl.pg_arr, iommu_table_pg_ptr); } };
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable_ptr); container_pcid_allocator_wf_container_at(krnl.ctn_mp, krnl.pcid_allc_mp, ctn_ptr);
    }
    let ghost publish_before = steps.view();
    let (child_ptr, target_pagetable_ptr, iommu_table_ptr, Tracked(child_lock_perm), Tracked(target_pagetable_lock_perm), Tracked(iommu_table_lock_perm)) = publish_staged_process_with_iommu(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, parent_ptr, current_thrd_ptr, pcid_allc_ptr,
        source_pagetable_ptr, source_range, pcid, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr,
        Tracked(process_page_lock_perm), Tracked(pagetable_page_lock_perm), Tracked(l4_page_lock_perm), Tracked(iommu_table_page_lock_perm),
        Tracked(iommu_l4_page_lock_perm), Tracked(&cpu_lock_perm),
        Tracked(parent_lock_perm), Tracked(&current_thread_lock_perm), Tracked(&source_pagetable_lock_perm), Ghost(*initial_regs), Ghost(uses_fp), Ghost(Some(edp_idx)),
    );
    proof {
        assert(new_process_trace_after_publish(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), entry_u, cpu_id,
            *source_range, *initial_regs, uses_fp, Some(edp_idx), true)) by {
            new_process_trace_publish_step(&*steps, publish_before, old(steps).view().len() as int, entry_u, cpu_id, *source_range, *initial_regs, uses_fp, Some(edp_idx), true);
        };
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    }
    let ghost share_before = steps.view();
    let new_thrd_ptr = share_and_finish_new_process(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, source_range, ctn_ptr, parent_ptr, child_ptr, current_thrd_ptr, sched_ptr, allc_ptr,
        source_pagetable_ptr, target_pagetable_ptr, Some(iommu_table_ptr), Some(edp_ptr), edp_idx, Tracked(cpu_lock_perm), Tracked(child_lock_perm),
        Tracked(current_thread_lock_perm), Tracked(Some(endpoint_lock_perm)), Tracked(source_pagetable_lock_perm), Tracked(target_pagetable_lock_perm),
        Tracked(Some(iommu_table_lock_perm)), Tracked(source_window_perms), initial_regs, uses_fp, Ghost(*old(krnl)), Ghost(*old(lctx)), Ghost(pcid),
    );
    proof { new_process_commit_trace_from_share_and_exit(steps.view(), share_before, old(steps).view().len() as int, entry_u, cpu_id, *source_range, *initial_regs, uses_fp, Some(edp_idx), true); }
    (child_ptr, iommu_table_ptr, new_thrd_ptr)
}
}
