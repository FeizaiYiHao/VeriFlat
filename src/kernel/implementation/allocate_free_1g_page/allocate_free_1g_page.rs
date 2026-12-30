// Module group: `allocate_free_1g_page`, `allocate_free_1g_page_lemmas`, `allocate_free_1g_page_pop`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::allocate_free_1g_page_pop_eof::{pop_stage_1g_page_eof_transition_framing, pop_stage_1g_page_eof};
#[cfg(verus_keep_ghost)]
use super::allocate_free_1g_page_pop_postconditions::pop_stage_1g_page_eof_postconditions;

// ---- allocate_free_1g_page.rs ----
verus! {
    /// Allocate a single 1G page from the global pool of the container's 1G allocator (1G pages never enter a CPU cache). Caller holds the allocating thread's write-lock.
    pub fn allocate_free_1g_page(
        krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, Tracked(lctx): Tracked<&mut LocalContext>,
        Tracked(steps): Tracked<&mut KernelSteps>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            old(krnl).inv(),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == old(lctx).thread_id(),
            thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            old(lctx).lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            thread_effective_quota_1g(old(krnl).thrd_mp.spec_index(thrd_ptr)) >= 1,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
            old(steps).snapshot_k() == *old(krnl) ==> final(steps).view() == old(steps).view(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(thrd_ptr).view().state,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_1g: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
            final(steps).snapshot_k() == *final(krnl),
            page_ptr_valid(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().being_killed() == false,
            ret.1.view().state() is WriteLock,
            ret.1.view().thread_id() == final(lctx).thread_id(),
            ret.1.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(ret.0), TypedLockMode::Write),
            !old(lctx).page_lock_map().dom().contains(page_ptr2page_index(ret.0)),
            final(krnl).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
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
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), p),
            !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)) ==> final(krnl).prc_mp.dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc),
            !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr))
                ==> final(krnl).prc_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata() == old(krnl).prc_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc).view_rodata(),
            held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
            held_pages_unchanged_except(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx), set![page_ptr2page_index(ret.0)]),
            held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view() =~= old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().insert(ret.0),
            thread_effective_quota_1g(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_1g(old(krnl).thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned1g { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&old(krnl).thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        assert({
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& krnl.ctn_mp.view().spec_index(ctn_ptr).is_init()
            &&& krnl.ctn_mp.view().spec_index(ctn_ptr).addr() == ctn_ptr
            &&& krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr)
        }) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); container_objects_wf_at(krnl.ctn_mp, ctn_ptr); };
        let alloc_ptr_1g = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_1g;
        assert(krnl.allc_1g_mp.dom().contains(alloc_ptr_1g) && krnl.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.view().len() > 0) by {
            container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
            thread_effective_quota_1g_positive_implies_global_pool_1g_nonempty(&*krnl, ctn_ptr, alloc_ptr_1g, thrd_ptr);
        };
        let Tracked(pool_lock_perm) = krnl.wlock_allocator_global_pool_1g_ordered(alloc_ptr_1g, Tracked(&mut *lctx));
        let (pg_ptr, Tracked(page_lock_perm)) = pop_stage_1g_page(krnl, alloc_ptr_1g, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&pool_lock_perm), Tracked(thread_lock_perm));
        krnl.wunlock_allocator_global_pool_1g(alloc_ptr_1g, Tracked(&mut *lctx), Tracked(pool_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(*old(krnl))) by {
                broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
                kernel_thread_write_held_section_implies_u_eq(old(krnl), &*krnl, old(lctx), &*lctx, thrd_ptr);
            };
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(typed_lock_maps_inserted(old(lctx), lctx, KernelObjId::Page(page_ptr2page_index(pg_ptr)), TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(page_ptr2page_index(pg_ptr)), mode: TypedLockMode::Write })
                && old(lctx).page_lock_map().dom().subset_of(lctx.page_lock_map().dom())) by {
                absent_key_implies_map_insert_remove_eq_map(old(lctx).allocator_global_pool_1g_lock_map(), alloc_ptr_1g,
                    TypedHeldLock { lock_id: old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id(), mode: TypedLockMode::Write });
            };
        }
        (pg_ptr, Tracked(page_lock_perm))
    }
} // verus!

// ---- allocate_free_1g_page_lemmas.rs ----
verus! {
/// A thread of container `ctn_ptr` with 1G quota left proves the global pool of the container's 1G allocator non-empty:
/// the allocator's free pages are its pool pages (its CPU caches are empty) and cover every member of the 1G quota conservation sum.
pub(crate) proof fn thread_effective_quota_1g_positive_implies_global_pool_1g_nonempty(k: &KernelK, ctn_ptr: RwLockContainerPtr, alloc_ptr_1g: RwLockPageAllocatorPtr, thrd_ptr: RwLockThreadPtr)
    requires
        k.inv(),
        k.ctn_mp.dom().contains(ctn_ptr),
        k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g == alloc_ptr_1g,
        k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr),
        thread_effective_quota_1g(k.thrd_mp.spec_index(thrd_ptr)) >= 1,
    ensures
        k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.view().len() > 0,
{
    let owned_processes = k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
    let owned_threads = k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view();
    assert(k.allc_1g_mp.dom().contains(alloc_ptr_1g)) by { container_allocator_wf_at(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp, ctn_ptr); };
    assert(k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.view().len() > 0) by {
        allocator_objects_wf_implies_map_perms_wf(k.allc_1g_mp); allocator_objects_wf_at(k.allc_1g_mp, alloc_ptr_1g);
        reveal(allocator_1g_cpu_caches_empty_wf); k.allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches.view_index_eq_element_value();
        empty_caches_implies_cache_len_fold_zero(k.allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches.view());
        reveal(container_thread_wf); reveal(container_allocator_quota_sum_1g_wf); reveal(thread_objects_wf);
        process_effective_quota_1g_nonneg_implies_fold_nonneg(owned_processes, k.prc_mp);
        thread_effective_quota_1g_nonneg_implies_fold_ge_member(owned_threads, k.thrd_mp, thrd_ptr);
        thread_direct_pending_1g_nat_implies_fold_nonneg(owned_threads, k.thrd_mp);
        thread_indirect_pending_1g_nat_implies_fold_nonneg_at_depth(k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view(), k.thrd_mp, k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth as int);
    };
}

/// A free 1G page `pg_idx` on the global list sits, under its free-list node address, in the global pool its state names.
pub(crate) proof fn allocator_1g_free_lists_wf_at(allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, pg_arr: PageLockedArray, pg_idx: PageIndex)
    requires
        allocator_1g_free_lists_wf(allc_1g_mp, pg_arr),
        index_valid(NUM_PAGES, pg_idx),
    ensures
        ({
            let page = pg_arr.spec_index(pg_idx).view().view();
            let allc_ptr = page.state->Free1g_allc_ptr.view();
            (page.state matches PageState::Free1g { allc_ptr: _, state: FreePageAllocatorState::GlobalList }) ==> {
                &&& allc_1g_mp.dom().contains(allc_ptr)
                &&& allc_1g_mp.spec_index(allc_ptr).owning_ctn == page.owning_ctn
                &&& allc_1g_mp.spec_index(allc_ptr).global_pool.view().view().contains(page_index2page_ptr(pg_idx))
                &&& allc_1g_mp.spec_index(allc_ptr).global_pool.view().map().dom().contains(page.free_list_node_storage.addr())
                &&& allc_1g_mp.spec_index(allc_ptr).global_pool.view().map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(pg_idx)
            }
        }),
{ reveal(allocator_1g_free_lists_wf); reveal(allocator_global_pool_1g_pages_wf); page_index_roundtrip(); }

/// A page staged in thread `thrd_ptr`'s 1G cache is a valid page owned by that thread.
pub(crate) proof fn thread_staged_1g_pages_wf_at(thrd_mp: ThreadLockedMap, pg_arr: PageLockedArray, thrd_ptr: RwLockThreadPtr, pg_ptr: PagePtr)
    requires
        thread_staged_1g_pages_wf(thrd_mp, pg_arr),
        thrd_mp.dom().contains(thrd_ptr),
    ensures
        thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().contains(pg_ptr)
            ==> page_ptr_valid(pg_ptr) && pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned1g { thrd_ptr }),
{ reveal(thread_staged_1g_pages_wf); }

/// The 1G allocator of a live container exists, its quota is at most its free page count, and that count is bounded.
pub proof fn kernel_inv_implies_container_allocator_1g_quota_bounded(krnl: &KernelK, owner: RwLockContainerPtr)
    requires
        krnl.inv(),
        krnl.ctn_mp.dom().contains(owner),
    ensures
        krnl.allc_1g_mp.dom().contains(krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g),
        krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g).quota.view().value
            <= krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g).total_free_pgs.view(),
        krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g).total_free_pgs.view() < usize::MAX,
        krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g).total_free_pgs.view() <= NUM_PAGES * 4096 + NUM_CPUS * ALLOCATOR_MAX_WATERMARK,
{
    let allc_ptr = krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g;
    let allocator = krnl.allc_1g_mp.spec_index(allc_ptr);
    let threads = krnl.ctn_mp.spec_index(owner).view_ghost().owned_thrds.view();
    reveal(container_allocator_wf);
    assert(allocator.quota.view().value <= allocator.total_free_pgs.view()) by {
        reveal(container_allocator_quota_sum_1g_wf); reveal(container_thread_wf); reveal(thread_objects_wf);
        process_effective_quota_1g_nonneg_implies_fold_nonneg(krnl.ctn_mp.spec_index(owner).view_ghost().owned_prcs.view(), krnl.prc_mp);
        let effective = |t: RwLockThreadPtr| thread_effective_quota_1g(krnl.thrd_mp.spec_index(t));
        assert((|sum: int, t: RwLockThreadPtr| sum + effective(t)) =~= (|sum: int, t: RwLockThreadPtr| sum + thread_effective_quota_1g(krnl.thrd_mp.spec_index(t)))
            && threads.fold(0int, |sum: int, t: RwLockThreadPtr| sum + effective(t)) >= 0) by { nonneg_values_implies_set_fold_int_sum_nonneg(threads, effective); };
        thread_direct_pending_1g_nat_implies_fold_nonneg(threads, krnl.thrd_mp);
        thread_indirect_pending_1g_nat_implies_fold_nonneg_at_depth(krnl.ctn_mp.spec_index(owner).view_ghost().owned_indirect_thrds.view(), krnl.thrd_mp, krnl.ctn_mp.spec_index(owner).view_rodata().view().depth as int);
    };
    assert(allocator.total_free_pgs.view() <= NUM_PAGES * 4096 + NUM_CPUS * ALLOCATOR_MAX_WATERMARK) by {
        allocator_objects_wf_at(krnl.allc_1g_mp, allc_ptr);
        reveal(allocator_free_page_ptrs_wf);
        assert(allocator.global_pool.view().len() <= NUM_PAGES * 4096) by {
            allocator.global_pool.view().linked_list.wf_implies_view_len_eq_len();
            seq_unique_bounded_usize_len(allocator.global_pool.view().view(), (NUM_PAGES * 4096) as usize);
        };
        assert(allocator.cpu_caches.view().fold_left(0int, |sum: int, cache: LockCell<AllocatorCache<ALLOCATOR_SIZE_1G>, (), (), NO_KILL_STATE>| sum + cache.view().linked_list.len()) <= NUM_CPUS * ALLOCATOR_MAX_WATERMARK) by {
            cache_inv_implies_cache_len_fold_bounded(allocator.cpu_caches);
        };
    };
}
}

// ---- allocate_free_1g_page_pop.rs ----
verus! {
    /// Pops the head 1G page of the write-held global pool of `alloc_ptr_1g` and stages it on `thrd_ptr`.
    pub(super) fn pop_stage_1g_page(
        krnl: &mut KernelK, alloc_ptr_1g: RwLockPageAllocatorPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, Tracked(lctx): Tracked<&mut LocalContext>,
        Tracked(pool_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g == alloc_ptr_1g,
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            old(krnl).allc_1g_mp.dom().contains(alloc_ptr_1g),
            pool_lock_perm.state() is WriteLock,
            pool_lock_perm.thread_id() == old(lctx).thread_id(),
            pool_lock_perm.token() == old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).allocator_global_pool_1g_lock_map(), alloc_ptr_1g, TypedLockMode::Write),
            old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.view().len() > 0,
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_effective_quota_1g(old(krnl).thrd_mp.spec_index(thrd_ptr)) >= 1,
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == old(lctx).thread_id(),
            thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page)
                ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            page_ptr_valid(ret.0),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().contains(ret.0),
            final(krnl).allc_1g_mp.unchanged_except(&old(krnl).allc_1g_mp, alloc_ptr_1g),
            final(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).quota == old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).quota,
            *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, thrd_mp: final(krnl).thrd_mp, allc_1g_mp: final(krnl).allc_1g_mp, ..*old(krnl) }),
            final(krnl).pg_arr.entries_unchanged_except(&old(krnl).pg_arr, page_ptr2page_index(ret.0)),
            held_pages_unchanged_except(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx), set![page_ptr2page_index(ret.0)]),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            pool_lock_perm.token() == final(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.locking_thread()->Write_lock_id,
            final(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id() == old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id(),
            typed_lock_map_contains_mode(final(lctx).allocator_global_pool_1g_lock_map(), alloc_ptr_1g, TypedLockMode::Write),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_1g: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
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
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view() =~= old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().insert(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned1g { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
    {
        assert(krnl.allc_1g_mp.perms_wf() && krnl.allc_1g_mp.spec_index(alloc_ptr_1g).wf() && krnl.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.inv() && krnl.thrd_mp.perms_wf() && krnl.pg_arr.inv())
            by { allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp); allocator_objects_wf_at(krnl.allc_1g_mp, alloc_ptr_1g); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); page_array_wf_implies_page_array_inv(krnl.pg_arr); };
        let (node_addr, pg_ptr) = krnl.allc_1g_mp.borrow_global_pool_typed(alloc_ptr_1g, Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(&*lctx), Tracked(pool_lock_perm)).peek_head();
        assert(page_ptr_valid(pg_ptr)) by { allocator_free_page_ptrs_wf_global_at(krnl.allc_1g_mp, alloc_ptr_1g, pg_ptr); };
        let pg_idx = page_ptr2page_index(pg_ptr);
        assert(krnl.pg_arr.spec_index(pg_idx).view().view().state == PageState::Free1g { allc_ptr: Ghost(alloc_ptr_1g), state: FreePageAllocatorState::GlobalList }) by {
            allocator_1g_free_lists_wf_global_at(krnl.allc_1g_mp, krnl.pg_arr, alloc_ptr_1g, pg_ptr);
        };
        let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
        let (node_addr2, Tracked(node_perm)) = krnl.allc_1g_mp.pop_global_pool_page_typed(alloc_ptr_1g, Ghost(lctx.allocator_quota_1g_lock_map()), Ghost(lctx.allocator_cache_1g_lock_map()),
            Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(&*lctx), Tracked(pool_lock_perm));
        proof { old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, node_addr2); }
        assert(krnl.pg_arr.inv() && krnl.thrd_mp.spec_index(thrd_ptr).is_init()) by {
            assert(krnl.pg_arr.inv()) by { page_array_wf_implies_page_array_inv(krnl.pg_arr); };
            thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        };
        let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
        {
            let mut page = krnl.pg_arr.borrow_mut_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm));
            assert(page.owning_ctn == ctn_ptr && node_addr == page.free_list_node_storage.addr()) by {
                allocator_1g_free_lists_wf_at(old(krnl).allc_1g_mp, old(krnl).pg_arr, pg_idx);
                container_allocator_wf_at(old(krnl).ctn_mp, old(krnl).allc_4k_mp, old(krnl).allc_2m_mp, old(krnl).allc_1g_mp, ctn_ptr);
                old(krnl).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, page.free_list_node_storage.addr());
            };
            page.state = PageState::Owned1g { thrd_ptr };
            page.free_list_node_storage.put(Tracked(node_perm));
        } {
            let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
            thread_mut.temp_allc_cache_1g = Ghost(thread_mut.temp_allc_cache_1g.view().insert(pg_ptr));
        }
        proof { assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }; }
        proof {
            lctx.enter_kernel_view_release();
            lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx));
            map_insert_twice_implies_eq_last_insert(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: old_page_lock_id, mode: TypedLockMode::Write },
                TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
        }
        assert(old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().contains(pg_ptr) == false) by {
            if old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().contains(pg_ptr) { thread_staged_1g_pages_wf_at(old(krnl).thrd_mp, old(krnl).pg_arr, thrd_ptr, pg_ptr); }
        };
        proof {
            assert(pop_stage_1g_page_eof_transition_framing(*old(krnl), *krnl, alloc_ptr_1g, thrd_ptr, ctn_ptr, pg_ptr, node_addr)) by { reveal(pop_stage_1g_page_eof_transition_framing); };
            pop_stage_1g_page_eof(*old(krnl), *krnl, alloc_ptr_1g, thrd_ptr, ctn_ptr, pg_ptr, node_addr);
            pop_stage_1g_page_eof_postconditions(*old(krnl), *krnl, *old(lctx), alloc_ptr_1g, thrd_ptr, ctn_ptr, pg_ptr, node_addr);
        }
        (pg_ptr, Tracked(page_lock_perm))
    }
} // verus!
