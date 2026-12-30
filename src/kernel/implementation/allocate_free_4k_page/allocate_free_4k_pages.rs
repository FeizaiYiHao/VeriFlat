// Module group: `allocate_free_4k_pages`, `allocate_free_4k_page_pop_impl`, `allocate_free_4k_page_sources`, `allocate_free_4k_page_pool_branch`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::assert_sets_equal;
use crate::*;
use super::allocate_free_4k_impl_base::{allocate_free_4k_page, alloc_4k_scan_all_caches_and_pool};
use super::*;
#[cfg(verus_keep_ghost)]
use super::allocate_free_4k_page_pop_postconditions::pop_stage_4k_page_eof_postconditions;
#[cfg(verus_keep_ghost)]
use super::allocate_free_4k_page_pop_eof::{pop_stage_4k_page_eof_inv, pop_stage_4k_page_eof_transition_framing};
use vstd::simple_pptr::*;
use super::super::allocator_cache_spec::*;
use super::refill_4k_cache_batch::refill_4k_cache_batch;

// ---- allocate_free_4k_pages.rs ----
verus! {
pub open spec fn page_ptrs_to_indices(pages: Seq<PagePtr>) -> Set<PageIndex> {
    pages.map_values(|pg_ptr: PagePtr| page_ptr2page_index(pg_ptr)).to_set()
}

/// Write-lock perms of the new 4K pages: each is a valid page in state Owned4k { thrd_ptr } of container `ctn_ptr`,
/// write-locked by this thread.
pub open spec fn allocated_4k_page_lock_perms_wf(perms: Map<PagePtr, LockPerm>, krnl: &KernelK, lctx: &LocalContext, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr) -> bool {
    forall|pg_ptr: PagePtr|
        #![trigger perms.dom().contains(pg_ptr)]
        perms.dom().contains(pg_ptr) ==> {
            let page = krnl.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_valid(pg_ptr)
            &&& perms.spec_index(pg_ptr).state() is WriteLock
            &&& perms.spec_index(pg_ptr).thread_id() == lctx.thread_id()
            &&& page.state == PageState::Owned4k { thrd_ptr }
            &&& page.owning_ctn == ctn_ptr
            &&& typed_lock_map_contains_mode(lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write)
            &&& perms.spec_index(pg_ptr).token() == krnl.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id
        }
}

pub fn allocate_free_4k_pages<const N: usize>(
    krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
    Tracked(steps): Tracked<&mut KernelSteps>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
) -> (ret: (ArrayVec<PagePtr, N>, Tracked<Map<PagePtr, LockPerm>>))
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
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
        thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) >= N,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view() == if N == 0 { old(steps).view() }
            else { record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))) },
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        ret.0.wf(),
        ret.0.len() == N,
        ret.0.view().no_duplicates(),
        ret.1.view().dom() == ret.0.view().to_set(),
        allocated_4k_page_lock_perms_wf(ret.1.view(), final(krnl), final(lctx), thrd_ptr, ctn_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(ret.0.view().to_set()),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&old(krnl).thrd_mp.spec_index(thrd_ptr).view()),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
        thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) - N,
        thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(ret.0.view())),
        forall|held_page: PageIndex| #![trigger final(lctx).page_lock_map().dom().contains(held_page)] final(lctx).page_lock_map().dom().contains(held_page) ==> final(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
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
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        N > 0 ==> final(steps).snapshot_k() == *final(krnl),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        final(krnl).irt.view().owners() == final(steps).snapshot_k().irt.view().owners(),
        final(krnl).irt.view().iommu_roots() == final(steps).snapshot_k().irt.view().iommu_roots(),
        final(krnl).cpu_tlb.view() == final(steps).snapshot_k().cpu_tlb.view(),
        final(krnl).iommu_tlb.view() == final(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        held_schedulers_unchanged(old(krnl).sched_mp, final(krnl).sched_mp, old(lctx)),
        held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, final(krnl).pcid_allc_mp, old(lctx)),
        held_cpu_sets_unchanged(old(krnl).cpu_set_mp, final(krnl).cpu_set_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
{
    let mut pages = ArrayVec::<PagePtr, N>::new_with_init_value(0);
    let tracked mut page_lock_perms: Map<PagePtr, LockPerm> = Map::tracked_empty();
    let mut i: usize = 0;
    proof {
        held_kernel_objects_unchanged_reflexive(old(krnl), old(lctx));
        broadcast use group_held_objects_unchanged_transitive;
        assert(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(pages.view().to_set())) by {
            vstd::set::axiom_set_ext_equal(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(pages.view().to_set()));
        };
    }
    proof { steps.rebase_snapshot_k_if_unchanged(&*krnl); }
    assert(krnl.ctn_mp.dom().contains(ctn_ptr)) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); };
    while i < N
        invariant
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            i == 0 ==> *krnl == *old(krnl) && steps.view() == old(steps).view() && steps.snapshot_u() == old(steps).snapshot_u(),
            i > 0 ==> steps.view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
            krnl.inv(),
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            pages.wf(),
            pages.len() == i,
            pages.view().no_duplicates(),
            page_lock_perms.dom() == pages.view().to_set(),
            allocated_4k_page_lock_perms_wf(page_lock_perms, &*krnl, &*lctx, thrd_ptr, ctn_ptr),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            krnl.thrd_mp.spec_index(thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(thrd_ptr).view().state,
            krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            krnl.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(pages.view().to_set()),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m,
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            krnl.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&old(krnl).thrd_mp.spec_index(thrd_ptr).view()),
            krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
            thread_effective_quota_4k(krnl.thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) - i,
            thread_effective_quota_4k(krnl.thrd_mp.spec_index(thrd_ptr)) >= N - i,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == lctx.thread_id(),
            thread_lock_perm.token() == krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(pages.view())),
            lctx.cpu_lock_map() == old(lctx).cpu_lock_map(),
            lctx.pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
            lctx.pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
            lctx.cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            lctx.process_lock_map() == old(lctx).process_lock_map(),
            lctx.thread_lock_map() == old(lctx).thread_lock_map(),
            lctx.endpoint_lock_map() == old(lctx).endpoint_lock_map(),
            lctx.scheduler_lock_map() == old(lctx).scheduler_lock_map(),
            lctx.pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
            lctx.cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
            lctx.pagetable_lock_map() == old(lctx).pagetable_lock_map(),
            lctx.pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
            lctx.iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
            lctx.iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
            lctx.allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
            lctx.allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
            lctx.allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
            lctx.lock_phase() is Acquire,
            typed_lock_maps_aligned(krnl, &*lctx),
            held_locks_order_below(krnl, lctx, ALLOCATOR_CACHE_4K_MAJOR),
            held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![thrd_ptr]),
            i > 0 ==> steps.snapshot_k() == *krnl,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp),
            krnl.irt.view().owners() == steps.snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == steps.snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == steps.snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == steps.snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            held_containers_unchanged(old(krnl).ctn_mp, krnl.ctn_mp, old(lctx)),
            krnl.ctn_mp.dom().contains(ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
            held_processes_unchanged(old(krnl).prc_mp, krnl.prc_mp, old(lctx)),
            held_endpoints_unchanged(old(krnl).edp_mp, krnl.edp_mp, old(lctx)),
            held_schedulers_unchanged(old(krnl).sched_mp, krnl.sched_mp, old(lctx)),
            held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, krnl.pcid_allc_mp, old(lctx)),
            held_cpu_sets_unchanged(old(krnl).cpu_set_mp, krnl.cpu_set_mp, old(lctx)),
            held_pagetables_unchanged(old(krnl).pt_mp, krnl.pt_mp, old(lctx)),
            held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view(), old(lctx)),
            held_iommu_tables_unchanged(old(krnl).it_mp, krnl.it_mp, old(lctx)),
            held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx)),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> krnl.cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> krnl.cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
            i <= N,
        decreases N - i,
    {
        let (pg_ptr, Tracked(page_lock_perm)) = allocate_free_4k_page(krnl, thrd_ptr, ctn_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_lock_perm));
        proof { assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); }; }
        proof { assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; }; }
        proof { assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }; }
        proof {
            assert(lctx.page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(pages.view().push(pg_ptr)))) by {
                seq_push_implies_contains::<PagePtr>();
                assert_sets_equal!(lctx.page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(pages.view().push(pg_ptr))), pg_idx => {
                    broadcast use Seq::lemma_push_map_commute;
                    pages.view().map_values(|pg_ptr: PagePtr| page_ptr2page_index(pg_ptr)).to_set_ensures();
                    pages.view().map_values(|pg_ptr: PagePtr| page_ptr2page_index(pg_ptr)).push(page_ptr2page_index(pg_ptr)).to_set_ensures();
                });
            };
            assert(!pages.view().contains(pg_ptr)) by { pages.view().to_set_ensures(); };
            assert(page_lock_perms.insert(pg_ptr, page_lock_perm).dom() == pages.view().push(pg_ptr).to_set()) by {
                assert_sets_equal!(page_lock_perms.insert(pg_ptr, page_lock_perm).dom() == pages.view().push(pg_ptr).to_set(), x => { seq_push_implies_contains::<PagePtr>(); pages.view().to_set_ensures(); pages.view().push(pg_ptr).to_set_ensures(); });
            };
            assert(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(pages.view().push(pg_ptr).to_set())) by {
                assert_sets_equal!(old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(pages.view().to_set()).insert(pg_ptr)
                    == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().union(pages.view().push(pg_ptr).to_set()),
                    x => { seq_push_implies_contains::<PagePtr>(); pages.view().to_set_ensures(); pages.view().push(pg_ptr).to_set_ensures(); });
            };
            assert(allocated_4k_page_lock_perms_wf(page_lock_perms.insert(pg_ptr, page_lock_perm), &*krnl, &*lctx, thrd_ptr, ctn_ptr)) by { page_ptr2page_index_injective(); };
            page_lock_perms.tracked_insert(pg_ptr, page_lock_perm);
        }
        pages.push_unique(pg_ptr);
        i = i + 1;
    }
    (pages, Tracked(page_lock_perms))
}
}

// ---- allocate_free_4k_page_pop_impl.rs ----
verus! {
    /// Pops the head 4k page of the CPU cache (`source` is `Some`) or the global pool (`None`) and stages it on `thrd_ptr`.
    #[inline(always)]
    pub(super) fn pop_stage_4k_page(
        krnl: &mut KernelK, alloc_ptr_4k: RwLockPageAllocatorPtr, source: Option<CpuId>, thrd_ptr: RwLockThreadPtr,
        ctn_ptr: RwLockContainerPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(source_lock_perm): Tracked<&LockPerm>,
        Tracked(thread_lock_perm): Tracked<&LockPerm>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
            source_lock_perm.state() is WriteLock,
            source_lock_perm.thread_id() == old(lctx).thread_id(),
            source matches Some(cpu_id) ==> {
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& source_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu_id), TypedLockMode::Write)
                &&& old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view().len() > 0
            },
            source is None ==> {
                &&& source_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(old(lctx).allocator_global_pool_4k_lock_map(), alloc_ptr_4k, TypedLockMode::Write)
                &&& old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.view().len() > 0
            },
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) >= 1,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == old(lctx).thread_id(),
            thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            page_ptr_valid(ret.0),
            old(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state is Free4k,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(ret.0),
            final(krnl).allc_4k_mp.unchanged_except(&old(krnl).allc_4k_mp, alloc_ptr_4k),
            final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).quota == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).quota,
            *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, thrd_mp: final(krnl).thrd_mp, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
            final(krnl).pg_arr.entries_unchanged_except(&old(krnl).pg_arr, page_ptr2page_index(ret.0)),
            held_pages_unchanged_except(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx), set![page_ptr2page_index(ret.0)]),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            source matches Some(cpu_id) ==> {
                &&& source_lock_perm.token() == final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).lock_id()
                &&& final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.entries_unchanged_except(&old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches, cpu_id)
                &&& final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view().skip(1)
                &&& typed_lock_map_contains_mode(final(lctx).allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu_id), TypedLockMode::Write)
                &&& final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool
            },
            source is None ==> {
                &&& source_lock_perm.token() == final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread()->Write_lock_id
                &&& final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.lock_id()
                &&& final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches
                &&& typed_lock_map_contains_mode(final(lctx).allocator_global_pool_4k_lock_map(), alloc_ptr_4k, TypedLockMode::Write)
            },
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
            held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
            typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
            !old(lctx).page_lock_map().dom().contains(page_ptr2page_index(ret.0)),
            typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.0), TypedLockMode::Write),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().being_killed() == false,
            ret.1.view().state() is WriteLock,
            ret.1.view().thread_id() == final(lctx).thread_id(),
            ret.1.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().locking_thread()->Write_lock_id,
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() =~= old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().insert(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned4k { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
    {
        assert(krnl.allc_4k_mp.perms_wf() && krnl.allc_4k_mp.spec_index(alloc_ptr_4k).wf() && krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.inv()
            && krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.inv() && krnl.thrd_mp.perms_wf() && krnl.pg_arr.inv()
        ) by { allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_at(krnl.allc_4k_mp, alloc_ptr_4k); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); page_array_wf_implies_page_array_inv(krnl.pg_arr); };
        let (node_addr, pg_ptr) = match source {
            Some(cpu_id) => krnl.allc_4k_mp.borrow_cache_typed(alloc_ptr_4k, cpu_id, Ghost(lctx.allocator_cache_4k_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)).linked_list.peek_head(),
            None => krnl.allc_4k_mp.borrow_global_pool_typed(alloc_ptr_4k, Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)).peek_head(),
        };
        assert(page_ptr_valid(pg_ptr)) by {
            if let Some(cpu_id) = source { allocator_free_page_ptrs_wf_cache_at(krnl.allc_4k_mp, alloc_ptr_4k, cpu_id, pg_ptr); } else { allocator_free_page_ptrs_wf_global_at(krnl.allc_4k_mp, alloc_ptr_4k, pg_ptr); }
        };
        let pg_idx = page_ptr2page_index(pg_ptr);
        let ghost free_state = match source { Some(cpu_id) => FreePageAllocatorState::PerCpuCache { cpu_id }, None => FreePageAllocatorState::GlobalList };
        proof {
            if let Some(cpu_id) = source {
                assert({
                    &&& old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view().contains(pg_ptr)
                    &&& krnl.pg_arr.spec_index(pg_idx).view().view().state == PageState::Free4k { allc_ptr: Ghost(alloc_ptr_4k), state: free_state }
                }) by { allocator_4k_free_lists_wf_cache_at(krnl.allc_4k_mp, krnl.pg_arr, alloc_ptr_4k, cpu_id, pg_ptr); };
            } else {
                assert({
                    &&& old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.view().view().contains(pg_ptr)
                    &&& krnl.pg_arr.spec_index(pg_idx).view().view().state == PageState::Free4k { allc_ptr: Ghost(alloc_ptr_4k), state: free_state }
                }) by { allocator_4k_free_lists_wf_global_at(krnl.allc_4k_mp, krnl.pg_arr, alloc_ptr_4k, pg_ptr); };
            }
        }
        let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));

        let (node_addr2, Tracked(node_perm)) = match source {
            Some(cpu_id) => krnl.allc_4k_mp.pop_cache_page_typed(alloc_ptr_4k, cpu_id, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)),
            None => krnl.allc_4k_mp.pop_global_pool_page_typed(alloc_ptr_4k, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)),
        };
        proof {
            if let Some(cpu_id) = source {
                old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, node_addr2);
            } else {
                old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, node_addr2);
            }
        }
        assert(krnl.pg_arr.inv() && krnl.thrd_mp.spec_index(thrd_ptr).is_init()) by { page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); };
        let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
        {
            let mut page = krnl.pg_arr.borrow_mut_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm));
            assert(page.owning_ctn == ctn_ptr && node_addr == page.free_list_node_storage.addr()) by {
                allocator_4k_free_lists_wf_at(old(krnl).allc_4k_mp, old(krnl).pg_arr, pg_idx);
                container_allocator_wf_at(old(krnl).ctn_mp, old(krnl).allc_4k_mp, old(krnl).allc_2m_mp, old(krnl).allc_1g_mp, ctn_ptr);
                if let Some(cpu_id) = source {
                    old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, page.free_list_node_storage.addr());
                } else {
                    old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, page.free_list_node_storage.addr());
                }
            };
            page.state = PageState::Owned4k { thrd_ptr };
            page.free_list_node_storage.put(Tracked(node_perm));
        } {
            let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
            thread_mut.temp_allc_cache_4k = Ghost(thread_mut.temp_allc_cache_4k.view().insert(pg_ptr));
        }
        proof { assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }; }
        proof {
            lctx.enter_kernel_view_release();
            lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx));
            map_insert_twice_implies_eq_last_insert(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: old_page_lock_id, mode: TypedLockMode::Write },
                TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
        }
        assert(old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr) == false) by {
            if old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr) {
                assert(old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == PageState::Owned4k { thrd_ptr }) by { thread_staged_4k_pages_wf_at(old(krnl).thrd_mp, old(krnl).pg_arr, thrd_ptr, pg_ptr); };
            }
        };
        proof {
            assert(pop_stage_4k_page_eof_transition_framing(*old(krnl), *krnl, alloc_ptr_4k, thrd_ptr, ctn_ptr, pg_ptr, node_addr, source)) by { reveal(pop_stage_4k_page_eof_transition_framing); };
            pop_stage_4k_page_eof_inv(*old(krnl), *krnl, alloc_ptr_4k, thrd_ptr, ctn_ptr, pg_ptr, node_addr, source);
            pop_stage_4k_page_eof_postconditions(*old(krnl), *krnl, *old(lctx), alloc_ptr_4k, thrd_ptr, ctn_ptr, pg_ptr, node_addr, source);
        }
        (pg_ptr, Tracked(page_lock_perm))
    }
} // verus!

// ---- allocate_free_4k_page_sources.rs ----
verus! {
    /// Pops the head 4k page of the write-locked CPU cache, releases the cache, and crosses the step boundary.
    pub(super) fn allocate_free_4k_page_from_cache(
        krnl: &mut KernelK, alloc_ptr_4k: RwLockPageAllocatorPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
        Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(cache_lock_perm): Tracked<LockPerm>,
        Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(entry_krnl): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            index_valid(NUM_CPUS, cpu_id),
            entry_krnl.thrd_mp.dom().contains(thrd_ptr),
            entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            entry_krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == entry_lctx.thread_id(),
            thread_lock_perm.token() == entry_krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            entry_lctx.lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &entry_krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, entry_krnl.edp_mp),
            entry_krnl.irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            entry_krnl.irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            entry_krnl.cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            entry_krnl.iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &entry_krnl),
            thread_effective_quota_4k(entry_krnl.thrd_mp.spec_index(thrd_ptr)) >= 1,
            typed_lock_map_contains_mode(entry_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(&entry_krnl, &entry_lctx),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int] is InStep,
            entry_lctx.cpu_lock_map().dom().contains(entry_lctx.cpu_id()),
            entry_lctx.pcid_needflush_lock_map().dom().is_empty(),
            entry_lctx.cpu_offline_flag_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger entry_lctx.cpu_lock_map().dom().contains(held_cpu_id)] entry_lctx.cpu_lock_map().dom().contains(held_cpu_id) ==> !(entry_krnl.cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger entry_lctx.page_lock_map().dom().contains(held_page)] entry_lctx.page_lock_map().dom().contains(held_page) ==> entry_krnl.pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            entry_lctx.holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).cpu_id() == entry_lctx.cpu_id(),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&entry_krnl, old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(entry_krnl.edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&entry_krnl, old(krnl)),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            *old(krnl) == (KernelK { allc_4k_mp: old(krnl).allc_4k_mp, ..entry_krnl }),
            old(lctx).thread_id() == entry_lctx.thread_id(),
            old(lctx).lock_phase() == entry_lctx.lock_phase(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            wlock_ensures(entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view(), old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view(),
                entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cpu_id), old(lctx), cache_lock_perm),
            typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr_4k, cpu_id), TypedHeldLock { lock_id: old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
            old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view().len() > 0,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == entry_lctx.cpu_id(),
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, ..entry_krnl.thrd_mp.spec_index(thrd_ptr).view() }),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().state,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(lctx).thread_id() == entry_lctx.thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            held_threads_unchanged_except(entry_krnl.thrd_mp, final(krnl).thrd_mp, &entry_lctx, set![thrd_ptr]),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(entry_krnl)),
            old(steps).snapshot_k() == entry_krnl ==> final(steps).view() == old(steps).view(),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).pci_bars == old(krnl).pci_bars,
            page_ptr_valid(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().being_killed() == false,
            ret.1.view().state() is WriteLock,
            ret.1.view().thread_id() == final(lctx).thread_id(),
            ret.1.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.0), TypedLockMode::Write),
            !entry_lctx.page_lock_map().dom().contains(page_ptr2page_index(ret.0)),
            final(krnl).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            held_containers_unchanged(entry_krnl.ctn_mp, final(krnl).ctn_mp, &entry_lctx),
            final(krnl).ctn_mp.dom().contains(ctn_ptr),
            final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == entry_krnl.ctn_mp.spec_index(ctn_ptr).view_rodata(),
            held_processes_unchanged(entry_krnl.prc_mp, final(krnl).prc_mp, &entry_lctx),
            held_endpoints_unchanged(entry_krnl.edp_mp, final(krnl).edp_mp, &entry_lctx),
            held_schedulers_unchanged(entry_krnl.sched_mp, final(krnl).sched_mp, &entry_lctx),
            held_pcid_allocators_unchanged(entry_krnl.pcid_allc_mp, final(krnl).pcid_allc_mp, &entry_lctx),
            held_cpu_sets_unchanged(entry_krnl.cpu_set_mp, final(krnl).cpu_set_mp, &entry_lctx),
            held_pagetables_unchanged(entry_krnl.pt_mp, final(krnl).pt_mp, &entry_lctx),
            held_pagetable_windows_unchanged(entry_krnl.pt_mp, entry_krnl.pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), &entry_lctx),
            forall|p: RwLockPageTableRoot| #![trigger entry_lctx.pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(entry_lctx.pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(entry_krnl.pt_mp, entry_krnl.pt_lower.view(), p),
            !thread_is_dangling(entry_krnl.thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.dom().contains(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc),
            !thread_is_dangling(entry_krnl.thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.spec_index(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata() == entry_krnl.prc_mp.spec_index(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata(),
            held_iommu_tables_unchanged(entry_krnl.it_mp, final(krnl).it_mp, &entry_lctx),
            held_pages_unchanged_except(entry_krnl.pg_arr, final(krnl).pg_arr, &entry_lctx, set![page_ptr2page_index(ret.0)]),
            held_cpus_unchanged(entry_krnl.cpu_arr, final(krnl).cpu_arr, &entry_lctx),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view() == entry_krnl.cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_op.view().view()[entry_lctx.cpu_id() as int] == entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int],
            !entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() =~= entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().insert(ret.0),
            thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(entry_krnl.thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned4k { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&entry_krnl.thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        let (pg_ptr, Tracked(page_lock_perm)) = pop_stage_4k_page(krnl, alloc_ptr_4k, Some(cpu_id), thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&cache_lock_perm), Tracked(thread_lock_perm));
        krnl.wunlock_allocator_cache_4k(alloc_ptr_4k, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(entry_krnl)) by {
                broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
                kernel_thread_write_held_section_implies_u_eq(&entry_krnl, &*krnl, &entry_lctx, &*lctx, thrd_ptr);
            };
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(typed_lock_maps_inserted(&entry_lctx, lctx, KernelObjId::Page(page_ptr2page_index(pg_ptr)), TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(page_ptr2page_index(pg_ptr)), mode: TypedLockMode::Write })
                && entry_lctx.page_lock_map().dom().subset_of(lctx.page_lock_map().dom())) by {
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu_id), TypedHeldLock { lock_id: allocator_cache_lock_id(ALLOCATOR_SIZE_4K, cpu_id), mode: TypedLockMode::Write });
            };
        }
        (pg_ptr, Tracked(page_lock_perm))
    }

    /// The CPU cache is empty: allocates from the global pool, or scans every cache and the pool when the pool is empty too.
    pub(super) fn allocate_free_4k_page_from_pool(
        krnl: &mut KernelK, alloc_ptr_4k: RwLockPageAllocatorPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
        Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(cache_lock_perm): Tracked<LockPerm>,
        Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(entry_krnl): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            index_valid(NUM_CPUS, cpu_id),
            entry_krnl.thrd_mp.dom().contains(thrd_ptr),
            entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            entry_krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == entry_lctx.thread_id(),
            thread_lock_perm.token() == entry_krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            entry_lctx.lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &entry_krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, entry_krnl.edp_mp),
            entry_krnl.irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            entry_krnl.irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            entry_krnl.cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            entry_krnl.iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &entry_krnl),
            thread_effective_quota_4k(entry_krnl.thrd_mp.spec_index(thrd_ptr)) >= 1,
            typed_lock_map_contains_mode(entry_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(&entry_krnl, &entry_lctx),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int] is InStep,
            entry_lctx.cpu_lock_map().dom().contains(entry_lctx.cpu_id()),
            held_locks_order_below(&entry_krnl, &entry_lctx, ALLOCATOR_CACHE_4K_MAJOR),
            old(lctx).cpu_id() == entry_lctx.cpu_id(),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&entry_krnl, old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(entry_krnl.edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&entry_krnl, old(krnl)),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            *old(krnl) == (KernelK { allc_4k_mp: old(krnl).allc_4k_mp, ..entry_krnl }),
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            old(lctx).thread_id() == entry_lctx.thread_id(),
            old(lctx).lock_phase() == entry_lctx.lock_phase(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            wlock_ensures(entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view(), old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view(),
                entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cpu_id), old(lctx), cache_lock_perm),
            typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr_4k, cpu_id), TypedHeldLock { lock_id: old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
            old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view().len() == 0,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == entry_lctx.cpu_id(),
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, ..entry_krnl.thrd_mp.spec_index(thrd_ptr).view() }),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().state,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(lctx).thread_id() == entry_lctx.thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            held_threads_unchanged_except(entry_krnl.thrd_mp, final(krnl).thrd_mp, &entry_lctx, set![thrd_ptr]),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(entry_krnl)),
            old(steps).snapshot_k() == entry_krnl ==> final(steps).view() == old(steps).view(),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).pci_bars == old(krnl).pci_bars,
            page_ptr_valid(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().being_killed() == false,
            ret.1.view().state() is WriteLock,
            ret.1.view().thread_id() == final(lctx).thread_id(),
            ret.1.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.0), TypedLockMode::Write),
            !entry_lctx.page_lock_map().dom().contains(page_ptr2page_index(ret.0)),
            final(krnl).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            held_containers_unchanged(entry_krnl.ctn_mp, final(krnl).ctn_mp, &entry_lctx),
            final(krnl).ctn_mp.dom().contains(ctn_ptr),
            final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == entry_krnl.ctn_mp.spec_index(ctn_ptr).view_rodata(),
            held_processes_unchanged(entry_krnl.prc_mp, final(krnl).prc_mp, &entry_lctx),
            held_endpoints_unchanged(entry_krnl.edp_mp, final(krnl).edp_mp, &entry_lctx),
            held_schedulers_unchanged(entry_krnl.sched_mp, final(krnl).sched_mp, &entry_lctx),
            held_pcid_allocators_unchanged(entry_krnl.pcid_allc_mp, final(krnl).pcid_allc_mp, &entry_lctx),
            held_cpu_sets_unchanged(entry_krnl.cpu_set_mp, final(krnl).cpu_set_mp, &entry_lctx),
            held_pagetables_unchanged(entry_krnl.pt_mp, final(krnl).pt_mp, &entry_lctx),
            held_pagetable_windows_unchanged(entry_krnl.pt_mp, entry_krnl.pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), &entry_lctx),
            forall|p: RwLockPageTableRoot| #![trigger entry_lctx.pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(entry_lctx.pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(entry_krnl.pt_mp, entry_krnl.pt_lower.view(), p),
            !thread_is_dangling(entry_krnl.thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.dom().contains(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc),
            !thread_is_dangling(entry_krnl.thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.spec_index(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata() == entry_krnl.prc_mp.spec_index(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata(),
            held_iommu_tables_unchanged(entry_krnl.it_mp, final(krnl).it_mp, &entry_lctx),
            held_pages_unchanged_except(entry_krnl.pg_arr, final(krnl).pg_arr, &entry_lctx, set![page_ptr2page_index(ret.0)]),
            held_cpus_unchanged(entry_krnl.cpu_arr, final(krnl).cpu_arr, &entry_lctx),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view() == entry_krnl.cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_op.view().view()[entry_lctx.cpu_id() as int] == entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int],
            !entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() =~= entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().insert(ret.0),
            thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(entry_krnl.thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned4k { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&entry_krnl.thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        let ghost cache_krnl = *krnl;
        let ghost cache_lctx = *lctx;
        let Tracked(gp_lock_perm) = krnl.wlock_allocator_global_pool_4k(alloc_ptr_4k, Tracked(&mut *lctx));
        let pool_ref = krnl.allc_4k_mp.borrow_global_pool_typed(alloc_ptr_4k, Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(&gp_lock_perm));
        let pool_len = pool_ref.len();

        if pool_len > 0 {
            return allocate_free_4k_page_pool_branch(krnl, alloc_ptr_4k, cpu_id, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cache_lock_perm),
                Tracked(gp_lock_perm), Tracked(thread_lock_perm), Ghost(entry_krnl), Ghost(entry_lctx), Ghost(cache_krnl), Ghost(cache_lctx));
        }

        krnl.wunlock_allocator_global_pool_4k(alloc_ptr_4k, Tracked(&mut *lctx), Tracked(gp_lock_perm));
        krnl.wunlock_allocator_cache_4k(alloc_ptr_4k, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(entry_krnl)) by {
                broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
                kernel_thread_write_held_section_implies_u_eq(&entry_krnl, &*krnl, &entry_lctx, &*lctx, thrd_ptr);
            };
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(typed_lock_maps_unchanged(&entry_lctx, lctx)) by {
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu_id), TypedHeldLock { lock_id: allocator_cache_lock_id(ALLOCATOR_SIZE_4K, cpu_id), mode: TypedLockMode::Write });
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_global_pool_4k_lock_map(), alloc_ptr_4k,
                    TypedHeldLock { lock_id: entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.lock_id(), mode: TypedLockMode::Write });
            };
        }
        let ret = alloc_4k_scan_all_caches_and_pool(krnl, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_lock_perm));
        ret
    }
}

// ---- allocate_free_4k_page_pool_branch.rs ----
verus! {
    /// The global pool is non-empty with both the CPU cache and the pool write-held: refills the cache from the pool, pops its head page,
    /// releases the pool and the cache, and crosses the step boundary.
    pub(super) fn allocate_free_4k_page_pool_branch(
        krnl: &mut KernelK, alloc_ptr_4k: RwLockPageAllocatorPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
        Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(cache_lock_perm): Tracked<LockPerm>, Tracked(gp_lock_perm): Tracked<LockPerm>,
        Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(entry_krnl): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>, Ghost(cache_krnl): Ghost<KernelK>,
        Ghost(cache_lctx): Ghost<LocalContext>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            index_valid(NUM_CPUS, cpu_id),
            entry_krnl.thrd_mp.dom().contains(thrd_ptr),
            entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            entry_krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == entry_lctx.thread_id(),
            thread_lock_perm.token() == entry_krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            entry_lctx.lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &entry_krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, entry_krnl.edp_mp),
            entry_krnl.irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            entry_krnl.irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            entry_krnl.cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            entry_krnl.iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &entry_krnl),
            thread_effective_quota_4k(entry_krnl.thrd_mp.spec_index(thrd_ptr)) >= 1,
            typed_lock_map_contains_mode(entry_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(&entry_krnl, &entry_lctx),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int] is InStep,
            entry_lctx.cpu_lock_map().dom().contains(entry_lctx.cpu_id()),
            held_locks_order_below(&entry_krnl, &entry_lctx, ALLOCATOR_CACHE_4K_MAJOR),
            cache_lctx.cpu_id() == entry_lctx.cpu_id(),
            cache_krnl.inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&entry_krnl, &cache_krnl),
            kernel_endpoint_nonlock_fields_unchanged(entry_krnl.edp_mp, cache_krnl.edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&entry_krnl, &cache_krnl),
            typed_lock_maps_aligned(&cache_krnl, &cache_lctx),
            cache_krnl == (KernelK { allc_4k_mp: cache_krnl.allc_4k_mp, ..entry_krnl }),
            cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            cache_lctx.thread_id() == entry_lctx.thread_id(),
            cache_lctx.lock_phase() == entry_lctx.lock_phase(),
            wlock_ensures(entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view(), cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view(),
                entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cpu_id), &cache_lctx, cache_lock_perm),
            typed_lock_maps_inserted(&entry_lctx, &cache_lctx, KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr_4k, cpu_id), TypedHeldLock { lock_id: cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
            cache_krnl.ctn_mp.dom().contains(ctn_ptr),
            cache_krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
            cache_krnl.allc_4k_mp.dom().contains(alloc_ptr_4k),
            cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().view().len() == 0,
            old(lctx).cpu_id() == cache_lctx.cpu_id(),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&cache_krnl, old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(cache_krnl.edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&cache_krnl, old(krnl)),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            *old(krnl) == (KernelK { allc_4k_mp: old(krnl).allc_4k_mp, ..cache_krnl }),
            old(krnl).allc_4k_mp.unchanged_except(&cache_krnl.allc_4k_mp, alloc_ptr_4k),
            old(krnl).allc_4k_mp.perms_wf(),
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).wf(),
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches == cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches,
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).quota == cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).quota,
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
            old(lctx).thread_id() == cache_lctx.thread_id(),
            old(lctx).lock_phase() == cache_lctx.lock_phase(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            wlock_ensures(cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool, old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool, cache_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.lock_id(), old(lctx), gp_lock_perm),
            typed_lock_maps_inserted(&cache_lctx, old(lctx), KernelObjId::AllocatorGlobalPool(PageSize::SZ4k, alloc_ptr_4k), TypedHeldLock { lock_id: old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.lock_id(), mode: TypedLockMode::Write }),
            old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.view().view().len() > 0,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == entry_lctx.cpu_id(),
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, ..entry_krnl.thrd_mp.spec_index(thrd_ptr).view() }),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().state,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(lctx).thread_id() == entry_lctx.thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            held_threads_unchanged_except(entry_krnl.thrd_mp, final(krnl).thrd_mp, &entry_lctx, set![thrd_ptr]),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(entry_krnl)),
            old(steps).snapshot_k() == entry_krnl ==> final(steps).view() == old(steps).view(),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).pci_bars == old(krnl).pci_bars,
            page_ptr_valid(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().being_killed() == false,
            ret.1.view().state() is WriteLock,
            ret.1.view().thread_id() == final(lctx).thread_id(),
            ret.1.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.0), TypedLockMode::Write),
            !entry_lctx.page_lock_map().dom().contains(page_ptr2page_index(ret.0)),
            final(krnl).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            held_containers_unchanged(entry_krnl.ctn_mp, final(krnl).ctn_mp, &entry_lctx),
            final(krnl).ctn_mp.dom().contains(ctn_ptr),
            final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == entry_krnl.ctn_mp.spec_index(ctn_ptr).view_rodata(),
            held_processes_unchanged(entry_krnl.prc_mp, final(krnl).prc_mp, &entry_lctx),
            held_endpoints_unchanged(entry_krnl.edp_mp, final(krnl).edp_mp, &entry_lctx),
            held_schedulers_unchanged(entry_krnl.sched_mp, final(krnl).sched_mp, &entry_lctx),
            held_pcid_allocators_unchanged(entry_krnl.pcid_allc_mp, final(krnl).pcid_allc_mp, &entry_lctx),
            held_cpu_sets_unchanged(entry_krnl.cpu_set_mp, final(krnl).cpu_set_mp, &entry_lctx),
            held_pagetables_unchanged(entry_krnl.pt_mp, final(krnl).pt_mp, &entry_lctx),
            held_pagetable_windows_unchanged(entry_krnl.pt_mp, entry_krnl.pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), &entry_lctx),
            forall|p: RwLockPageTableRoot| #![trigger entry_lctx.pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(entry_lctx.pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(entry_krnl.pt_mp, entry_krnl.pt_lower.view(), p),
            !thread_is_dangling(entry_krnl.thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.dom().contains(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc),
            !thread_is_dangling(entry_krnl.thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.spec_index(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata() == entry_krnl.prc_mp.spec_index(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata(),
            held_iommu_tables_unchanged(entry_krnl.it_mp, final(krnl).it_mp, &entry_lctx),
            held_pages_unchanged_except(entry_krnl.pg_arr, final(krnl).pg_arr, &entry_lctx, set![page_ptr2page_index(ret.0)]),
            held_cpus_unchanged(entry_krnl.cpu_arr, final(krnl).cpu_arr, &entry_lctx),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view() == entry_krnl.cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_op.view().view()[entry_lctx.cpu_id() as int] == entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int],
            !entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() =~= entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().insert(ret.0),
            thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(entry_krnl.thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned4k { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&entry_krnl.thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(entry_krnl)) by {
                broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
                kernel_thread_write_held_section_implies_u_eq(&entry_krnl, &*krnl, &entry_lctx, &*lctx, thrd_ptr);
            };
            steps.rebase_snapshot_k_if_unchanged(&*krnl);
        }
        refill_4k_cache_batch(krnl, alloc_ptr_4k, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(&cache_lock_perm), Tracked(&gp_lock_perm));
        let ghost refilled_krnl = *krnl;
        let ghost refilled_lctx = *lctx;
        let (pg_ptr, Tracked(page_lock_perm)) = pop_stage_4k_page(krnl, alloc_ptr_4k, Some(cpu_id), thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&cache_lock_perm), Tracked(thread_lock_perm));
        krnl.wunlock_allocator_global_pool_4k(alloc_ptr_4k, Tracked(&mut *lctx), Tracked(gp_lock_perm));
        krnl.wunlock_allocator_cache_4k(alloc_ptr_4k, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(refilled_krnl)) by {
                broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
                kernel_thread_write_held_section_implies_u_eq(&refilled_krnl, &*krnl, &refilled_lctx, &*lctx, thrd_ptr);
            };
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(typed_lock_maps_inserted(&entry_lctx, lctx, KernelObjId::Page(page_ptr2page_index(pg_ptr)), TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(page_ptr2page_index(pg_ptr)), mode: TypedLockMode::Write })
                && entry_lctx.page_lock_map().dom().subset_of(lctx.page_lock_map().dom())) by {
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu_id), TypedHeldLock { lock_id: allocator_cache_lock_id(ALLOCATOR_SIZE_4K, cpu_id), mode: TypedLockMode::Write });
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_global_pool_4k_lock_map(), alloc_ptr_4k,
                    TypedHeldLock { lock_id: entry_krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.lock_id(), mode: TypedLockMode::Write });
            };
        }
        (pg_ptr, Tracked(page_lock_perm))
    }
}
