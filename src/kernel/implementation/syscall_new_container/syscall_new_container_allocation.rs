use vstd::assert_sets_equal;
use vstd::prelude::*;
use crate::*;
use super::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_allocation_eof::allocate_new_container_pages_eof;
use super::syscall_new_container_allocation_2m::allocate_new_container_2m_pages;

verus! {
pub(super) fn allocate_new_container_pages(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, current_thrd_ptr: RwLockThreadPtr,
    parent_ctn_ptr: RwLockContainerPtr, caller_cpu_id: CpuId, Tracked(current_thread_lock_perm): Tracked<&LockPerm>
) -> (ret: (ArrayVec<PagePtr, 9>, PagePtr, PagePtr, Tracked<Map<PagePtr, LockPerm>>, Tracked<LockPerm>, Tracked<LockPerm>))
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, caller_cpu_id),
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
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 9,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_2m >= 2,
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
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        forall|held_page: PageIndex| #![trigger final(lctx).page_lock_map().dom().contains(held_page)] final(lctx).page_lock_map().dom().contains(held_page) ==> final(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        ret.0.wf(),
        ret.0.len() == 9,
        ret.0.view().no_duplicates(),
        page_ptrs_to_indices(ret.0.view()) == set![
            page_ptr2page_index(ret.0.view().spec_index(0)), page_ptr2page_index(ret.0.view().spec_index(1)), page_ptr2page_index(ret.0.view().spec_index(2)),
            page_ptr2page_index(ret.0.view().spec_index(3)), page_ptr2page_index(ret.0.view().spec_index(4)), page_ptr2page_index(ret.0.view().spec_index(5)),
            page_ptr2page_index(ret.0.view().spec_index(6)), page_ptr2page_index(ret.0.view().spec_index(7)), page_ptr2page_index(ret.0.view().spec_index(8)),
        ],
        !final(krnl).thrd_mp.dom().contains(ret.0.view().spec_index(7)),
        ret.3.view().dom() == ret.0.view().to_set(),
        allocated_4k_page_lock_perms_wf(ret.3.view(), final(krnl), final(lctx), current_thrd_ptr, parent_ctn_ptr),
        ret.0.view().to_set().subset_of(final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().owned_pgs.view()),
        ret.1 != ret.2,
        page_ptr2page_index(ret.1) != page_ptr2page_index(ret.2),
        page_ptr_valid(ret.2),
        page_ptr_2m_valid(ret.1),
        page_ptr_2m_valid(ret.2),
        page_index_2m_valid(page_ptr2page_index(ret.1)),
        page_index_2m_valid(page_ptr2page_index(ret.2)),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.1)).view().view().state == (PageState::Owned2m { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.2)).view().view().state == (PageState::Owned2m { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.1)).view().view().owning_ctn == parent_ctn_ptr,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.2)).view().view().owning_ctn == parent_ctn_ptr,
        ret.4.view().state() is WriteLock,
        ret.4.view().thread_id() == final(lctx).thread_id(),
        ret.4.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.1)).view().locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.1), TypedLockMode::Write),
        ret.5.view().state() is WriteLock,
        ret.5.view().thread_id() == final(lctx).thread_id(),
        ret.5.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.2)).view().locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.2), TypedLockMode::Write),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == ret.0.view().to_set(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view() == set![ret.1, ret.2],
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_2m,
        thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(current_thrd_ptr)) == thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(current_thrd_ptr)) - 9,
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(lctx).page_lock_map().dom() == page_ptrs_to_indices(ret.0.view()).union(seq![page_ptr2page_index(ret.1), page_ptr2page_index(ret.2)].to_set()),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![current_thrd_ptr]),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        held_schedulers_unchanged(old(krnl).sched_mp, final(krnl).sched_mp, old(lctx)),
        held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, final(krnl).pcid_allc_mp, old(lctx)),
        held_cpu_sets_unchanged(old(krnl).cpu_set_mp, final(krnl).cpu_set_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
{
    let (pages_4k, Tracked(page_4k_lock_perms)) = allocate_free_4k_pages::<9>(krnl, current_thrd_ptr, parent_ctn_ptr, caller_cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(current_thread_lock_perm));
    let ghost staged_4k_cache = krnl.thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view();
    proof { assert(staged_4k_cache == pages_4k.view().to_set()) by { vstd::set::axiom_set_ext_equal(staged_4k_cache, pages_4k.view().to_set()); }; }
    let (container_page, pcid_allocator_page, Tracked(container_page_lock_perm), Tracked(pcid_allocator_page_lock_perm)) = allocate_new_container_2m_pages(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), current_thrd_ptr, parent_ctn_ptr, caller_cpu_id, Tracked(current_thread_lock_perm), Ghost(page_4k_lock_perms),
    );
    proof {
        allocate_new_container_pages_eof(*krnl, &*lctx, pages_4k.view(), page_4k_lock_perms, container_page, pcid_allocator_page, current_thrd_ptr, parent_ctn_ptr);
        page_ptr_roundtrip();
        assert(krnl.thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view() == set![container_page, pcid_allocator_page]) by {
            assert_sets_equal!(krnl.thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view() == set![container_page, pcid_allocator_page]);
        };
        assert(lctx.page_lock_map().dom() == page_ptrs_to_indices(pages_4k.view()).union(seq![page_ptr2page_index(container_page), page_ptr2page_index(pcid_allocator_page)].to_set())) by {
            seq![page_ptr2page_index(container_page), page_ptr2page_index(pcid_allocator_page)].to_set_ensures();
        };
    }
    (pages_4k, container_page, pcid_allocator_page, Tracked(page_4k_lock_perms), Tracked(container_page_lock_perm), Tracked(pcid_allocator_page_lock_perm))
}
}
