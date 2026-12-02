use vstd::{assert_maps_equal, assert_seqs_equal, assert_sets_equal};
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
use super::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_staged_4k_page_chain_eof::{allocate_staged_4k_page_chain_eof_owned_pages, set_4k_page_staging_next_eof, set_4k_page_staging_next_eof_transition_framing};

verus! {
pub(super) proof fn page_ptr_sets_disjoint_from_index_disjoint(left: Seq<PagePtr>, right: Seq<PagePtr>)
    requires
        page_ptrs_to_indices(left).disjoint(page_ptrs_to_indices(right)),
    ensures
        left.to_set().disjoint(right.to_set()),
{
    broadcast use Seq::lemma_to_set_map_commutes;
    let left_set = left.to_set();
    let right_set = right.to_set();
    assert(left_set.intersect(right_set) =~= Set::<PagePtr>::empty()) by {
        assert_sets_equal!(
            left_set.intersect(right_set) == Set::<PagePtr>::empty(),
            pg_ptr => {
                if left_set.contains(pg_ptr) && right_set.contains(pg_ptr) {
                    assert(left.to_set().map(|p: PagePtr| page_ptr2page_index(p)).contains(page_ptr2page_index(pg_ptr))) by { left.to_set().lemma_map_contains(|p: PagePtr| page_ptr2page_index(p), page_ptr2page_index(pg_ptr)); };
                    assert(right.to_set().map(|p: PagePtr| page_ptr2page_index(p)).contains(page_ptr2page_index(pg_ptr))) by { right.to_set().lemma_map_contains(|p: PagePtr| page_ptr2page_index(p), page_ptr2page_index(pg_ptr)); };
                }
            }
        );
    };
    vstd::set_lib::lemma_set_disjoint_iff_empty_intersection(left_set, right_set);
}

pub(super) proof fn page_ptrs_to_indices_excludes_distinct_valid_page(pages: Seq<PagePtr>, excluded_page: PagePtr)
    requires
        page_ptr_valid(excluded_page),
        forall|i: int| #![trigger page_ptr_valid(pages.spec_index(i))] 0 <= i < pages.len() ==> page_ptr_valid(pages.spec_index(i)),
        !pages.to_set().contains(excluded_page),
    ensures
        !page_ptrs_to_indices(pages).contains(page_ptr2page_index(excluded_page)),
{ page_ptr_seq_indices_excludes_page(pages, excluded_page); }

pub(super) fn set_4k_page_staging_next(krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, pg_ptr: PagePtr, next: PagePtr, Tracked(page_lock_perm): Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), lctx),
        page_ptr_valid(pg_ptr),
        typed_lock_map_contains_mode(lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state is Owned4k || old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state is Free4k,
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == lctx.thread_id(),
        page_lock_perm.lock_id() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
    ensures
        crate::kernel::other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), lctx),
        kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, final(krnl).ep_mp),
        final(krnl).pg_arr.entries_unchanged_except(&old(krnl).pg_arr, page_ptr2page_index(pg_ptr)),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list == next,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container,
        typed_lock_map_contains_mode(lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
        page_lock_perm.lock_id() == final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, ..*old(krnl) }),
{
    let pg_idx = page_ptr2page_index(pg_ptr);
    proof {
        assert({
            &&& krnl.pg_arr.inv()
            &&& krnl.pg_arr.spec_index(pg_idx).view().is_init()
            &&& krnl.pg_arr.spec_index(pg_idx).view().view().inv()
        }) by { page_ptr_valid_implies_page_index_valid(); page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx); };
    }
    {
        let page = krnl.pg_arr.borrow_mut_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(lctx), Tracked(page_lock_perm));
        set_4k_staging_next(page, next);
    }
    proof {
        assert(set_4k_page_staging_next_eof_transition_framing(*old(krnl), *krnl, pg_ptr, next)) by { reveal(set_4k_page_staging_next_eof_transition_framing); };
        set_4k_page_staging_next_eof(*old(krnl), *krnl, pg_ptr, next);
        assert(kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), krnl)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    }
    proof {
        assert(crate::kernel::other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
            crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), lctx.thread_id());
            reveal(set_4k_page_staging_next_eof_transition_framing);
            reveal(crate::kernel::other_threads_holdings_kept);
        };
    }
}

pub(super) fn cleanup_published_4k_page_chain(
    krnl: &mut KernelK, count: usize, head: PagePtr, Ghost(page_ptrs): Ghost<Seq<PagePtr>>, child_allc_ptr: RwLockPageAllocatorPtr,
    child_ctn_ptr: RwLockContainerPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(page_lock_perms): Tracked<Map<PagePtr, LockPerm>>
)
    requires
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).allc_4k_mp.dom().contains(child_allc_ptr),
        page_ptrs.len() == count,
        page_ptrs.no_duplicates(),
        head == staged_4k_page_chain_head(page_ptrs),
        page_lock_perms.dom() == page_ptrs.to_set(),
        staged_4k_page_chain(old(krnl).pg_arr, page_ptrs),
        forall|pg_ptr: PagePtr|
            #![trigger page_lock_perms.dom().contains(pg_ptr)]
            page_lock_perms.dom().contains(pg_ptr) ==> {
                &&& page_ptr_valid(pg_ptr)
                &&& old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(child_allc_ptr), state: FreePageAllocatorState::GlobalList })
                &&& old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == child_ctn_ptr
                &&& typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write)
                &&& page_lock_perms.spec_index(pg_ptr).state() is WriteLock
                &&& page_lock_perms.spec_index(pg_ptr).thread_id() == old(lctx).thread_id()
                &&& page_lock_perms.spec_index(pg_ptr).lock_id() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id
            },
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().remove_keys(page_ptrs_to_indices(page_ptrs)),
        held_pages_unchanged_except(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx), page_ptrs_to_indices(page_ptrs)),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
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
        final(krnl).allc_4k_mp.dom().contains(child_allc_ptr),
        final(krnl).allc_4k_mp.spec_index(child_allc_ptr) == old(krnl).allc_4k_mp.spec_index(child_allc_ptr),
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, ..*old(krnl) }),
        forall|pg_idx: PageIndex|
            #![trigger final(krnl).pg_arr.spec_index(pg_idx)]
            #![trigger old(krnl).pg_arr.spec_index(pg_idx)]
            index_valid(NUM_PAGES, pg_idx) && !page_ptrs_to_indices(page_ptrs).contains(pg_idx) ==> final(krnl).pg_arr.spec_index(pg_idx) == old(krnl).pg_arr.spec_index(pg_idx),
        forall|pg_ptr: PagePtr|
            #![trigger page_ptrs.to_set().contains(pg_ptr)]
            page_ptrs.to_set().contains(pg_ptr) ==> {
                &&& final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list == 0
                &&& final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(child_allc_ptr), state: FreePageAllocatorState::GlobalList })
                &&& final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == child_ctn_ptr
                &&& !final(lctx).page_lock_map().dom().contains(page_ptr2page_index(pg_ptr))
            },
        kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, final(krnl).ep_mp),
{
    let tracked mut page_lock_perms = page_lock_perms;
    let mut current = head;
    let mut remaining = count;
    proof { assert(page_ptrs.subrange(0, count as int) == page_ptrs) by { assert_seqs_equal!(page_ptrs.subrange(0, count as int), page_ptrs, i => {}); }; }
    proof { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id()); }
    while remaining > 0
        invariant
            other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id()),
            krnl.inv(),
            lctx.kernel_view_locking_state() is Release,
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.cpu_id() == old(lctx).cpu_id(),
            typed_lock_maps_aligned(krnl, lctx),
            page_ptrs.len() == count,
            page_ptrs.no_duplicates(),
            forall|pg_ptr: PagePtr|
                #![trigger page_ptrs.to_set().contains(pg_ptr)]
                page_ptrs.to_set().contains(pg_ptr) ==> {
                    &&& page_ptr_valid(pg_ptr)
                    &&& old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state is Free4k
                },
            0 <= remaining <= count,
            current == if remaining == 0 { STAGED_4K_PAGE_CHAIN_END } else { page_ptrs.spec_index(remaining - 1) },
            page_lock_perms.dom() == page_ptrs.subrange(0, remaining as int).to_set(),
            lctx.page_lock_map().remove_keys(page_ptrs_to_indices(page_ptrs)) == old(lctx).page_lock_map().remove_keys(page_ptrs_to_indices(page_ptrs)),
            lctx.cpu_lock_map() == old(lctx).cpu_lock_map(),
            lctx.pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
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
            *krnl == (KernelK { pg_arr: krnl.pg_arr, ..*old(krnl) }),
            forall|pg_idx: PageIndex|
                #![trigger krnl.pg_arr.spec_index(pg_idx)]
                #![trigger old(krnl).pg_arr.spec_index(pg_idx)]
                index_valid(NUM_PAGES, pg_idx) && !page_ptrs_to_indices(page_ptrs).contains(pg_idx) ==> krnl.pg_arr.spec_index(pg_idx) == old(krnl).pg_arr.spec_index(pg_idx),
            forall|i: int|
                #![trigger krnl.pg_arr.spec_index(page_ptr2page_index(page_ptrs.spec_index(i))).view().view().free_list]
                0 <= i < remaining ==> {
                    &&& krnl.pg_arr.spec_index(page_ptr2page_index(page_ptrs.spec_index(i))).view().view().free_list == if i == 0 { STAGED_4K_PAGE_CHAIN_END } else { page_ptrs.spec_index(i - 1) }
                },
            forall|i: int|
                #![trigger page_ptrs.spec_index(i)]
                remaining <= i < count ==> {
                    &&& krnl.pg_arr.spec_index(page_ptr2page_index(page_ptrs.spec_index(i))).view().view().free_list == 0
                    &&& !lctx.page_lock_map().dom().contains(page_ptr2page_index(page_ptrs.spec_index(i)))
                },
            forall|pg_ptr: PagePtr|
                #![trigger page_ptrs.to_set().contains(pg_ptr)]
                page_ptrs.to_set().contains(pg_ptr) ==> {
                    &&& page_ptr_valid(pg_ptr)
                    &&& krnl.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(child_allc_ptr), state: FreePageAllocatorState::GlobalList })
                    &&& krnl.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == child_ctn_ptr
                },
            forall|pg_ptr: PagePtr|
                #![trigger page_lock_perms.dom().contains(pg_ptr)]
                page_lock_perms.dom().contains(pg_ptr) ==> {
                    &&& page_ptr_valid(pg_ptr)
                    &&& typed_lock_map_contains_mode(lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write)
                    &&& page_lock_perms.spec_index(pg_ptr).state() is WriteLock
                    &&& page_lock_perms.spec_index(pg_ptr).thread_id() == lctx.thread_id()
                    &&& page_lock_perms.spec_index(pg_ptr).lock_id() == krnl.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id
                },
        decreases remaining,
    {
        let pg_ptr = current;
        let old_remaining = remaining;
        proof { broadcast use page_ptr_sequence_index_in_equal_set; page_ptr_valid_implies_page_index_valid(); vstd::seq::lemma_seq_subrange_index(page_ptrs, 0, remaining as int, remaining - 1); }
        let pg_idx = page_ptr2page_index(pg_ptr);
        proof { page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx); }
        let next = {
            let page = krnl.pg_arr.borrow_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(page_lock_perms.tracked_borrow(pg_ptr)));
            page.free_list
        };
        set_4k_page_staging_next(krnl, Tracked(&*lctx), pg_ptr, 0, Tracked(page_lock_perms.tracked_borrow(pg_ptr)));
        let tracked page_lock_perm = page_lock_perms.tracked_remove(pg_ptr);
        krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        current = next;
        remaining = remaining - 1;
        proof {
            page_ptr_sequence_index_in_mapped_set(page_ptrs, old_remaining - 1);
            assert(page_lock_perms.dom() == page_ptrs.subrange(0, remaining as int).to_set()) by {
                assert_sets_equal!(
                    page_lock_perms.dom() == page_ptrs.subrange(0, remaining as int).to_set(),
                    candidate => { page_ptrs.subrange(0, remaining as int).to_set_ensures(); page_ptrs.subrange(0, (remaining + 1) as int).to_set_ensures(); }
                );
            };
            broadcast use page_ptr_sequence_index_in_equal_set; page_ptr2page_index_injective();
        }
    }
    proof {
        assert(held_pages_unchanged_except(old(krnl).pg_arr, krnl.pg_arr, old(lctx), page_ptrs_to_indices(page_ptrs))) by { held_pages_unchanged_except_for_changed_set(old(krnl).pg_arr, krnl.pg_arr, old(lctx), page_ptrs_to_indices(page_ptrs)); };
        let mapped = page_ptrs.map_values(|p: PagePtr| page_ptr2page_index(p));
        assert(lctx.page_lock_map().dom().disjoint(page_ptrs_to_indices(page_ptrs))) by {
            let held_indices = lctx.page_lock_map().dom();
            let staged_indices = mapped.to_set();
            assert(held_indices.intersect(staged_indices) =~= Set::<PageIndex>::empty()) by {
                assert_sets_equal!(
                    held_indices.intersect(staged_indices) == Set::<PageIndex>::empty(),
                    pg_idx => {
                        if held_indices.contains(pg_idx) && staged_indices.contains(pg_idx) {
                            mapped.to_set_ensures(); mapped.index_of_first_ensures(pg_idx);
                            assert(krnl.pg_arr.spec_index(pg_idx).view().view().free_list == 0) by { page_ptrs.to_set_ensures(); };
                        }
                    }
                );
            };
            vstd::set_lib::lemma_set_disjoint_iff_empty_intersection(held_indices, staged_indices);
        };
        assert(kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), krnl)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    }
}

pub(super) fn allocate_staged_4k_page_chain(
    krnl: &mut KernelK, count: usize, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(thread_lock_perm): Tracked<&LockPerm>
) -> (ret: (PagePtr, Ghost<Seq<PagePtr>>, Tracked<Map<PagePtr, LockPerm>>))
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
        old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) >= count,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
    ensures
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        count == 0 ==> final(steps).view() == old(steps).view() && *final(krnl) == *old(krnl),
        count > 0 ==> final(steps).view() == record_user_view_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
        count == 0 ==> final(steps).snapshot_k() == old(steps).snapshot_k(),
        count > 0 ==> *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, ..final(steps).snapshot_k() }),
        old(steps).snapshot_k() == *old(krnl) ==> final(steps).view() == old(steps).view(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        final(krnl).inv(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        ret.1.view().len() == count,
        ret.1.view().no_duplicates(),
        ret.0 == staged_4k_page_chain_head(ret.1.view()),
        staged_4k_page_chain(final(krnl).pg_arr, ret.1.view()),
        ret.2.view().dom() == ret.1.view().to_set(),
        allocated_4k_page_lock_perms_wf(ret.2.view(), final(krnl), final(lctx), thrd_ptr, ctn_ptr),
        ret.1.view().to_set().subset_of(final(krnl).ctn_mp.spec_index(ctn_ptr).view().owned_pages.view(),),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(ret.1.view().to_set()),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_2m,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_1g,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&old(krnl).thrd_mp.spec_index(thrd_ptr).view()),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().proc_pagetable_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().proc_pagetable_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
        thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) - count,
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.lock_id() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(lctx).page_lock_map().remove_keys(page_ptrs_to_indices(ret.1.view())) == old(lctx).page_lock_map(),
        final(lctx).page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(ret.1.view())),
        page_ptrs_to_indices(ret.1.view()).disjoint(old(lctx).page_lock_map().dom()),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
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
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        forall|held_page: PageIndex| #![trigger final(lctx).page_lock_map().dom().contains(held_page)] final(lctx).page_lock_map().dom().contains(held_page) ==> final(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_endpoints_unchanged(old(krnl).ep_mp, final(krnl).ep_mp, old(lctx)),
        held_schedulers_unchanged(old(krnl).sched_mp, final(krnl).sched_mp, old(lctx)),
        held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, final(krnl).pcid_allc_mp, old(lctx)),
        held_cpu_sets_unchanged(old(krnl).cpu_set_mp, final(krnl).cpu_set_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().ep_mp, final(krnl).ep_mp),
        final(krnl).irt.view().owners() == final(steps).snapshot_k().irt.view().owners(),
        final(krnl).irt.view().iommu_roots() == final(steps).snapshot_k().irt.view().iommu_roots(),
        final(krnl).cpu_tlb.view() == final(steps).snapshot_k().cpu_tlb.view(),
        final(krnl).iommu_tlb.view() == final(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
{
    proof { use_type_invariant(&*steps); }
    let mut head = STAGED_4K_PAGE_CHAIN_END;
    let ghost mut page_ptrs = Seq::<PagePtr>::empty();
    let tracked mut page_lock_perms: Map<PagePtr, LockPerm> = Map::tracked_empty();
    let mut i = 0usize;
    proof {
        broadcast use group_held_objects_unchanged_transitive;
        assert({
            &&& held_pages_unchanged(old(krnl).pg_arr, krnl.pg_arr, old(lctx))
            &&& held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![thrd_ptr])
            &&& held_containers_unchanged(old(krnl).ctn_mp, krnl.ctn_mp, old(lctx))
            &&& held_processes_unchanged(old(krnl).prc_mp, krnl.prc_mp, old(lctx))
            &&& held_endpoints_unchanged(old(krnl).ep_mp, krnl.ep_mp, old(lctx))
            &&& held_schedulers_unchanged(old(krnl).sched_mp, krnl.sched_mp, old(lctx))
            &&& held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, krnl.pcid_allc_mp, old(lctx))
            &&& held_cpu_sets_unchanged(old(krnl).cpu_set_mp, krnl.cpu_set_mp, old(lctx))
            &&& held_pagetables_unchanged(old(krnl).pt_mp, krnl.pt_mp, old(lctx))
            &&& held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view(), old(lctx))
            &&& held_iommu_tables_unchanged(old(krnl).it_mp, krnl.it_mp, old(lctx))
            &&& held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx))
        }) by { held_kernel_objects_unchanged_reflexive(old(krnl), old(lctx)); };
        assert(krnl.ctn_mp.dom().contains(ctn_ptr)) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); };
        assert(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(page_ptrs.to_set())) by {
            vstd::set::axiom_set_ext_equal(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(page_ptrs.to_set()));
        };
    }
    while i < count
        invariant
            other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id()),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            i == 0 ==> steps.view() == old(steps).view() && *krnl == *old(krnl) && steps.snapshot_u() == old(steps).snapshot_u(),
            i > 0 ==> steps.view() == record_user_view_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
            i == 0 ==> steps.snapshot_k() == old(steps).snapshot_k(),
            i > 0 ==> *krnl == (KernelK { pg_arr: krnl.pg_arr, ..steps.snapshot_k() }),
            old(steps).snapshots_consistent(),
            old(steps).snapshot_k() == *old(krnl) ==> steps.view() == old(steps).view(),
            forall|pt: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(pt)] old(lctx).pagetable_lock_map().dom().contains(pt) ==> old(krnl).pt_mp.dom().contains(pt),
            krnl.inv(),
            krnl.ctn_mp.dom().contains(ctn_ptr),
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            !krnl.thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
            krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc,
            krnl.thrd_mp.spec_index(thrd_ptr).view().proc_pagetable_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().proc_pagetable_ptr,
            krnl.thrd_mp.spec_index(thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(thrd_ptr).view().state,
            krnl.thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
            krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == lctx.thread_id(),
            thread_lock_perm.lock_id() == krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            lctx.kernel_view_locking_state() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp),
            krnl.irt.view().owners() == steps.snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == steps.snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == steps.snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == steps.snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            page_ptrs.len() == i,
            page_ptrs.no_duplicates(),
            head == staged_4k_page_chain_head(page_ptrs),
            staged_4k_page_chain(krnl.pg_arr, page_ptrs),
            page_lock_perms.dom() == page_ptrs.to_set(),
            allocated_4k_page_lock_perms_wf(page_lock_perms, krnl, lctx, thrd_ptr, ctn_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(page_ptrs.to_set()),
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_2m,
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_1g,
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            krnl.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&old(krnl).thrd_mp.spec_index(thrd_ptr).view()),
            thread_effective_quota_4k(krnl.thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(thrd_ptr)) - i,
            thread_effective_quota_4k(krnl.thrd_mp.spec_index(thrd_ptr)) >= count - i,
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.cpu_id() == old(lctx).cpu_id(),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> krnl.cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> krnl.cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
            lctx.page_lock_map().remove_keys(page_ptrs_to_indices(page_ptrs)) == old(lctx).page_lock_map(),
            lctx.page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(page_ptrs)),
            page_ptrs_to_indices(page_ptrs).disjoint(old(lctx).page_lock_map().dom()),
            lctx.cpu_lock_map() == old(lctx).cpu_lock_map(),
            lctx.pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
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
            typed_lock_maps_aligned(krnl, lctx),
            held_locks_order_below(krnl, lctx, ALLOCATOR_CACHE_4K_MAJOR),
            held_pages_unchanged(old(krnl).pg_arr, krnl.pg_arr, old(lctx)),
            held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![thrd_ptr]),
            held_containers_unchanged(old(krnl).ctn_mp, krnl.ctn_mp, old(lctx)),
            held_processes_unchanged(old(krnl).prc_mp, krnl.prc_mp, old(lctx)),
            held_endpoints_unchanged(old(krnl).ep_mp, krnl.ep_mp, old(lctx)),
            held_schedulers_unchanged(old(krnl).sched_mp, krnl.sched_mp, old(lctx)),
            held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, krnl.pcid_allc_mp, old(lctx)),
            held_cpu_sets_unchanged(old(krnl).cpu_set_mp, krnl.cpu_set_mp, old(lctx)),
            held_pagetables_unchanged(old(krnl).pt_mp, krnl.pt_mp, old(lctx)),
            held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view(), old(lctx)),
            held_iommu_tables_unchanged(old(krnl).it_mp, krnl.it_mp, old(lctx)),
            held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx)),
            0 <= i <= count,
        decreases count - i,
    {
        proof {
            if i > 0 { kernel_snapshot_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&*steps, &*krnl); }
        }
        let (pg_ptr, Tracked(page_lock_perm)) = allocate_free_4k_page(krnl, thrd_ptr, ctn_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_lock_perm));
        proof {
            assert(lctx.page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(page_ptrs.push(pg_ptr)))) by {
                seq_push_implies_contains::<PagePtr>();
                assert_sets_equal!(
                    lctx.page_lock_map().dom() == old(lctx).page_lock_map().dom().union(page_ptrs_to_indices(page_ptrs.push(pg_ptr),),),
                    pg_idx => {
                        broadcast use Seq::lemma_push_map_commute; page_ptrs.map_values(|p: PagePtr| page_ptr2page_index(p)).to_set_ensures();
                        page_ptrs.map_values(|p: PagePtr| page_ptr2page_index(p)).push(page_ptr2page_index(pg_ptr)).to_set_ensures();
                    }
                );
            };
            assert(page_ptrs_to_indices(page_ptrs.push(pg_ptr)).disjoint(old(lctx).page_lock_map().dom())) by {
                seq_push_implies_contains::<PagePtr>();
                assert_sets_equal!(
                    page_ptrs.push(pg_ptr).map_values(|p: PagePtr| page_ptr2page_index(p)).to_set() == page_ptrs.map_values(|p: PagePtr| page_ptr2page_index(p)).to_set().insert(page_ptr2page_index(pg_ptr)),
                    pg_idx => {
                        broadcast use Seq::lemma_push_map_commute; page_ptrs.map_values(|p: PagePtr| page_ptr2page_index(p)).to_set_ensures();
                        page_ptrs.map_values(|p: PagePtr| page_ptr2page_index(p)).push(page_ptr2page_index(pg_ptr)).to_set_ensures();
                    }
                );
            };
        }
        set_4k_page_staging_next(krnl, Tracked(&*lctx), pg_ptr, head, Tracked(&page_lock_perm));
        proof {
            assert(staged_4k_page_chain(krnl.pg_arr, page_ptrs.push(pg_ptr))) by {
                broadcast use page_ptr_sequence_index_in_equal_set; vstd::seq::lemma_seq_push_len(page_ptrs, pg_ptr);
                vstd::seq::lemma_seq_push_index_same(page_ptrs, pg_ptr, page_ptrs.len() as int);
                if page_ptrs.len() > 0 { vstd::seq::lemma_seq_push_index_different(page_ptrs, pg_ptr, page_ptrs.len() - 1); }
                page_ptrs.to_set_ensures(); page_ptr2page_index_injective();
            };
            assert(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(page_ptrs.push(pg_ptr).to_set())) by {
                assert_sets_equal!(
                    old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(page_ptrs.to_set()).insert(pg_ptr) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k.view().union(page_ptrs.push(pg_ptr).to_set()),
                    x => { seq_push_implies_contains::<PagePtr>(); page_ptrs.to_set_ensures(); page_ptrs.push(pg_ptr).to_set_ensures(); }
                );
            };
            assert(page_lock_perms.insert(pg_ptr, page_lock_perm).dom() == page_ptrs.push(pg_ptr).to_set()) by {
                assert_sets_equal!(page_lock_perms.insert(pg_ptr, page_lock_perm).dom() == page_ptrs.push(pg_ptr).to_set(), x => { seq_push_implies_contains::<PagePtr>(); page_ptrs.to_set_ensures(); page_ptrs.push(pg_ptr).to_set_ensures(); });
            };
            page_lock_perms.tracked_insert(pg_ptr, page_lock_perm);
            page_ptrs = page_ptrs.push(pg_ptr);
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            kernel_snapshot_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&*steps, &*krnl);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, old(lctx).thread_id());
        }
        head = pg_ptr;
        i = i + 1;
    }
    proof { allocate_staged_4k_page_chain_eof_owned_pages(*krnl, &*lctx, page_ptrs, page_lock_perms, thrd_ptr, ctn_ptr); }
    (head, Ghost(page_ptrs), Tracked(page_lock_perms))
}
}
