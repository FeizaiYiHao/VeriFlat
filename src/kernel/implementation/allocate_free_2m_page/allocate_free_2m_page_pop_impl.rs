// Module group: `allocate_free_2m_page_pop_impl`, `allocate_free_2m_page_sources`, `allocate_free_2m_page_pool_branch`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
#[cfg(verus_keep_ghost)]
use super::allocate_free_2m_page_pop_eof::{pop_stage_2m_page_eof_transition_framing, pop_stage_2m_page_eof};
#[cfg(verus_keep_ghost)]
use super::allocate_free_2m_page_pop_postconditions::pop_stage_2m_page_eof_postconditions;
use super::*;
use vstd::prelude::*;
use vstd::simple_pptr::*;
use crate::*;
use super::super::allocator_cache_spec::*;
use super::allocate_free_2m_impl_base::alloc_2m_scan_all_caches_and_pool;

// ---- allocate_free_2m_page_pop_impl.rs ----
verus! {
    /// Pops the head 2m page of the CPU cache (`source` is `Some`) or the global pool (`None`) and stages it on `thrd_ptr`.
    pub(super) fn pop_stage_2m_page(
        krnl: &mut KernelK, alloc_ptr_2m: RwLockPageAllocatorPtr, source: Option<CpuId>, thrd_ptr: RwLockThreadPtr,
        ctn_ptr: RwLockContainerPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(source_lock_perm): Tracked<&LockPerm>,
        Tracked(thread_lock_perm): Tracked<&LockPerm>,
    ) -> (ret: (PagePtr, Tracked<LockPerm>))
        requires
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            old(krnl).allc_2m_mp.dom().contains(alloc_ptr_2m),
            source_lock_perm.state() is WriteLock,
            source_lock_perm.thread_id() == old(lctx).thread_id(),
            source matches Some(cpu_id) ==> {
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& source_lock_perm.token() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_2m_lock_map(), (alloc_ptr_2m, cpu_id), TypedLockMode::Write)
                &&& old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().view().len() > 0
            },
            source is None ==> {
                &&& source_lock_perm.token() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(old(lctx).allocator_global_pool_2m_lock_map(), alloc_ptr_2m, TypedLockMode::Write)
                &&& old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.view().len() > 0
            },
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            thread_effective_quota_2m(old(krnl).thrd_mp.spec_index(thrd_ptr)) >= 1,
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
            old(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state is Free2m,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().contains(ret.0),
            final(krnl).allc_2m_mp.unchanged_except(&old(krnl).allc_2m_mp, alloc_ptr_2m),
            final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).quota == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).quota,
            *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, thrd_mp: final(krnl).thrd_mp, allc_2m_mp: final(krnl).allc_2m_mp, ..*old(krnl) }),
            final(krnl).pg_arr.entries_unchanged_except(&old(krnl).pg_arr, page_ptr2page_index(ret.0)),
            held_pages_unchanged_except(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx), set![page_ptr2page_index(ret.0)]),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            source matches Some(cpu_id) ==> {
                &&& source_lock_perm.token() == final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).lock_id()
                &&& final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.entries_unchanged_except(&old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches, cpu_id)
                &&& final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().view() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().view().skip(1)
                &&& typed_lock_map_contains_mode(final(lctx).allocator_cache_2m_lock_map(), (alloc_ptr_2m, cpu_id), TypedLockMode::Write)
                &&& final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool
            },
            source is None ==> {
                &&& source_lock_perm.token() == final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread()->Write_lock_id
                &&& final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.lock_id()
                &&& final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches
                &&& typed_lock_map_contains_mode(final(lctx).allocator_global_pool_2m_lock_map(), alloc_ptr_2m, TypedLockMode::Write)
            },
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_2m: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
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
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view() =~= old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().insert(ret.0),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned2m { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
    {
        assert(krnl.allc_2m_mp.perms_wf() && krnl.allc_2m_mp.spec_index(alloc_ptr_2m).wf() && krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.inv()
            && krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.inv() && krnl.thrd_mp.perms_wf() && krnl.pg_arr.inv()
        ) by { allocator_objects_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_objects_wf_at(krnl.allc_2m_mp, alloc_ptr_2m); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); page_array_wf_implies_page_array_inv(krnl.pg_arr); };
        let (node_addr, pg_ptr) = match source {
            Some(cpu_id) => krnl.allc_2m_mp.borrow_cache_typed(alloc_ptr_2m, cpu_id, Ghost(lctx.allocator_cache_2m_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)).linked_list.peek_head(),
            None => krnl.allc_2m_mp.borrow_global_pool_typed(alloc_ptr_2m, Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)).peek_head(),
        };
        assert(page_ptr_valid(pg_ptr)) by {
            if let Some(cpu_id) = source { allocator_free_page_ptrs_wf_cache_at(krnl.allc_2m_mp, alloc_ptr_2m, cpu_id, pg_ptr); } else { allocator_free_page_ptrs_wf_global_at(krnl.allc_2m_mp, alloc_ptr_2m, pg_ptr); }
        };
        let pg_idx = page_ptr2page_index(pg_ptr);
        let ghost free_state = match source { Some(cpu_id) => FreePageAllocatorState::PerCpuCache { cpu_id }, None => FreePageAllocatorState::GlobalList };
        proof {
            if let Some(cpu_id) = source {
                assert(krnl.pg_arr.spec_index(pg_idx).view().view().state == PageState::Free2m { allc_ptr: Ghost(alloc_ptr_2m), state: free_state }) by { allocator_2m_free_lists_wf_cache_at(krnl.allc_2m_mp, krnl.pg_arr, alloc_ptr_2m, cpu_id, pg_ptr); };
            } else {
                assert(krnl.pg_arr.spec_index(pg_idx).view().view().state == PageState::Free2m { allc_ptr: Ghost(alloc_ptr_2m), state: free_state }) by { allocator_2m_free_lists_wf_global_at(krnl.allc_2m_mp, krnl.pg_arr, alloc_ptr_2m, pg_ptr); };
            }
        }
        let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));

        let (node_addr2, Tracked(node_perm)) = match source {
            Some(cpu_id) => krnl.allc_2m_mp.pop_cache_page_typed(alloc_ptr_2m, cpu_id, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()), Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)),
            None => krnl.allc_2m_mp.pop_global_pool_page_typed(alloc_ptr_2m, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()), Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(source_lock_perm)),
        };
        proof {
            if let Some(cpu_id) = source {
                old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, node_addr2);
            } else {
                old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, node_addr2);
            }
        }
        assert(krnl.pg_arr.inv() && krnl.thrd_mp.spec_index(thrd_ptr).is_init()) by {
            assert(krnl.pg_arr.inv()) by { page_array_wf_implies_page_array_inv(krnl.pg_arr); };
            thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        };
        let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
        {
            let mut page = krnl.pg_arr.borrow_mut_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm));
            assert(page.owning_ctn == ctn_ptr && node_addr == page.free_list_node_storage.addr()) by {
                allocator_2m_free_lists_wf_at(old(krnl).allc_2m_mp, old(krnl).pg_arr, pg_idx);
                container_allocator_wf_at(old(krnl).ctn_mp, old(krnl).allc_4k_mp, old(krnl).allc_2m_mp, old(krnl).allc_1g_mp, ctn_ptr);
                if let Some(cpu_id) = source {
                    old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, page.free_list_node_storage.addr());
                } else {
                    old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.view().linked_list.wf_and_equal_values_implies_equal_addrs(node_addr, page.free_list_node_storage.addr());
                }
            };
            page.state = PageState::Owned2m { thrd_ptr };
            page.free_list_node_storage.put(Tracked(node_perm));
        } {
            let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
            thread_mut.temp_allc_cache_2m = Ghost(thread_mut.temp_allc_cache_2m.view().insert(pg_ptr));
        }
        proof { assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }; }
        proof {
            lctx.enter_kernel_view_release();
            lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx));
            map_insert_twice_implies_eq_last_insert(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: old_page_lock_id, mode: TypedLockMode::Write },
                TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
        }
        assert(old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().contains(pg_ptr) == false) by {
            if old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().contains(pg_ptr) {
                assert(old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == PageState::Owned2m { thrd_ptr }) by { thread_staged_2m_pages_wf_at(old(krnl).thrd_mp, old(krnl).pg_arr, thrd_ptr, pg_ptr); };
            }
        };
        proof {
            assert(pop_stage_2m_page_eof_transition_framing(*old(krnl), *krnl, alloc_ptr_2m, thrd_ptr, ctn_ptr, pg_ptr, node_addr, source)) by { reveal(pop_stage_2m_page_eof_transition_framing); };
            pop_stage_2m_page_eof(*old(krnl), *krnl, alloc_ptr_2m, thrd_ptr, ctn_ptr, pg_ptr, node_addr, source);
            pop_stage_2m_page_eof_postconditions(*old(krnl), *krnl, *old(lctx), alloc_ptr_2m, thrd_ptr, ctn_ptr, pg_ptr, node_addr, source);
        }
        (pg_ptr, Tracked(page_lock_perm))
    }
} // verus!

// ---- allocate_free_2m_page_sources.rs ----
verus! {
    /// Pops the head 2m page of the write-locked CPU cache, releases the cache, and crosses the step boundary.
    pub(super) fn allocate_free_2m_page_from_cache(
        krnl: &mut KernelK, alloc_ptr_2m: RwLockPageAllocatorPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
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
            thread_effective_quota_2m(entry_krnl.thrd_mp.spec_index(thrd_ptr)) >= 1,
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
            *old(krnl) == (KernelK { allc_2m_mp: old(krnl).allc_2m_mp, ..entry_krnl }),
            old(lctx).thread_id() == entry_lctx.thread_id(),
            old(lctx).lock_phase() == entry_lctx.lock_phase(),
            wlock_ensures(entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view(), old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view(),
                entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.lock_id_by_index(cpu_id), old(lctx), cache_lock_perm),
            typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::AllocatorCache(PageSize::SZ2m, alloc_ptr_2m, cpu_id), TypedHeldLock { lock_id: old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
            old(krnl).allc_2m_mp.dom().contains(alloc_ptr_2m),
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().view().len() > 0,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(entry_krnl)),
            old(steps).snapshot_k() == entry_krnl ==> final(steps).view() == old(steps).view(),
            final(lctx).cpu_id() == entry_lctx.cpu_id(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view() == entry_krnl.cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_op.view().view()[entry_lctx.cpu_id() as int] == entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int],
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().state,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().exited,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(lctx).thread_id() == entry_lctx.thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            held_threads_unchanged_except(entry_krnl.thrd_mp, final(krnl).thrd_mp, &entry_lctx, set![thrd_ptr]),
            final(steps).snapshot_k() == *final(krnl),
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
            !entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view() =~= entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().insert(ret.0),
            thread_effective_quota_2m(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_2m(entry_krnl.thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned2m { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&entry_krnl.thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        let (pg_ptr, Tracked(page_lock_perm)) = pop_stage_2m_page(krnl, alloc_ptr_2m, Some(cpu_id), thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&cache_lock_perm), Tracked(thread_lock_perm));
        krnl.wunlock_allocator_cache_2m(alloc_ptr_2m, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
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
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_cache_2m_lock_map(), (alloc_ptr_2m, cpu_id), TypedHeldLock { lock_id: allocator_cache_lock_id(ALLOCATOR_SIZE_2M, cpu_id), mode: TypedLockMode::Write });
            };
        }
        (pg_ptr, Tracked(page_lock_perm))
    }

    /// The CPU cache is empty: allocates from the global pool, or scans every cache and the pool when the pool is empty too.
    pub(super) fn allocate_free_2m_page_from_pool(
        krnl: &mut KernelK, alloc_ptr_2m: RwLockPageAllocatorPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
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
            thread_effective_quota_2m(entry_krnl.thrd_mp.spec_index(thrd_ptr)) >= 1,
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
            *old(krnl) == (KernelK { allc_2m_mp: old(krnl).allc_2m_mp, ..entry_krnl }),
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool == entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool,
            old(lctx).thread_id() == entry_lctx.thread_id(),
            old(lctx).lock_phase() == entry_lctx.lock_phase(),
            wlock_ensures(entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view(), old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view(),
                entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.lock_id_by_index(cpu_id), old(lctx), cache_lock_perm),
            typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::AllocatorCache(PageSize::SZ2m, alloc_ptr_2m, cpu_id), TypedHeldLock { lock_id: old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
            old(krnl).allc_2m_mp.dom().contains(alloc_ptr_2m),
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().view().len() == 0,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(entry_krnl)),
            old(steps).snapshot_k() == entry_krnl ==> final(steps).view() == old(steps).view(),
            final(lctx).cpu_id() == entry_lctx.cpu_id(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view() == entry_krnl.cpu_hw_cr3_pcid[entry_lctx.cpu_id() as int].view(),
            index_valid(NUM_CPUS, entry_lctx.cpu_id()) ==> final(krnl).cpu_op.view().view()[entry_lctx.cpu_id() as int] == entry_krnl.cpu_op.view().view()[entry_lctx.cpu_id() as int],
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().state,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().exited,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr,
            thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(lctx).thread_id() == entry_lctx.thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Page(page_ptr2page_index(ret.0)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(ret.0)), mode: TypedLockMode::Write }),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            held_threads_unchanged_except(entry_krnl.thrd_mp, final(krnl).thrd_mp, &entry_lctx, set![thrd_ptr]),
            final(steps).snapshot_k() == *final(krnl),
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
            !entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view() =~= entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().insert(ret.0),
            thread_effective_quota_2m(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_2m(entry_krnl.thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned2m { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&entry_krnl.thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        let ghost cache_krnl = *krnl;
        let ghost cache_lctx = *lctx;
        let Tracked(gp_lock_perm) = krnl.wlock_allocator_global_pool_2m(alloc_ptr_2m, Tracked(&mut *lctx));
        let pool_ref = krnl.allc_2m_mp.borrow_global_pool_typed(alloc_ptr_2m, Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(&gp_lock_perm));
        let pool_len = pool_ref.len();

        if pool_len > 0 {
            return allocate_free_2m_page_pool_branch(krnl, alloc_ptr_2m, cpu_id, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cache_lock_perm),
                Tracked(gp_lock_perm), Tracked(thread_lock_perm), Ghost(entry_krnl), Ghost(entry_lctx), Ghost(cache_krnl), Ghost(cache_lctx));
        }

        krnl.wunlock_allocator_global_pool_2m(alloc_ptr_2m, Tracked(&mut *lctx), Tracked(gp_lock_perm));
        krnl.wunlock_allocator_cache_2m(alloc_ptr_2m, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(entry_krnl)) by {
                broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
                kernel_thread_write_held_section_implies_u_eq(&entry_krnl, &*krnl, &entry_lctx, &*lctx, thrd_ptr);
            };
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(typed_lock_maps_unchanged(&entry_lctx, lctx)) by {
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_cache_2m_lock_map(), (alloc_ptr_2m, cpu_id), TypedHeldLock { lock_id: allocator_cache_lock_id(ALLOCATOR_SIZE_2M, cpu_id), mode: TypedLockMode::Write });
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_global_pool_2m_lock_map(), alloc_ptr_2m,
                    TypedHeldLock { lock_id: entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.lock_id(), mode: TypedLockMode::Write });
            };
        }
        let ret = alloc_2m_scan_all_caches_and_pool(krnl, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_lock_perm));
        ret
    }
}

// ---- allocate_free_2m_page_pool_branch.rs ----
verus! {
    /// The global pool is non-empty with both the CPU cache and the pool write-held: pops the head page of the pool, releases the pool
    /// and the cache, and crosses the step boundary.
    pub(super) fn allocate_free_2m_page_pool_branch(
        krnl: &mut KernelK, alloc_ptr_2m: RwLockPageAllocatorPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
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
            thread_effective_quota_2m(entry_krnl.thrd_mp.spec_index(thrd_ptr)) >= 1,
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
            cache_krnl == (KernelK { allc_2m_mp: cache_krnl.allc_2m_mp, ..entry_krnl }),
            cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool == entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool,
            cache_lctx.thread_id() == entry_lctx.thread_id(),
            cache_lctx.lock_phase() == entry_lctx.lock_phase(),
            wlock_ensures(entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view(), cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view(),
                entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.lock_id_by_index(cpu_id), &cache_lctx, cache_lock_perm),
            typed_lock_maps_inserted(&entry_lctx, &cache_lctx, KernelObjId::AllocatorCache(PageSize::SZ2m, alloc_ptr_2m, cpu_id), TypedHeldLock { lock_id: cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
            cache_krnl.ctn_mp.dom().contains(ctn_ptr),
            cache_krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
            cache_krnl.allc_2m_mp.dom().contains(alloc_ptr_2m),
            cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().view().len() == 0,
            old(lctx).cpu_id() == cache_lctx.cpu_id(),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&cache_krnl, old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(cache_krnl.edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&cache_krnl, old(krnl)),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            *old(krnl) == (KernelK { allc_2m_mp: old(krnl).allc_2m_mp, ..cache_krnl }),
            old(krnl).allc_2m_mp.unchanged_except(&cache_krnl.allc_2m_mp, alloc_ptr_2m),
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches == cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches,
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).quota == cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).quota,
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn == cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn,
            old(lctx).thread_id() == cache_lctx.thread_id(),
            old(lctx).lock_phase() == cache_lctx.lock_phase(),
            wlock_ensures(cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool, old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool, cache_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.lock_id(), old(lctx), gp_lock_perm),
            typed_lock_maps_inserted(&cache_lctx, old(lctx), KernelObjId::AllocatorGlobalPool(PageSize::SZ2m, alloc_ptr_2m), TypedHeldLock { lock_id: old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.lock_id(), mode: TypedLockMode::Write }),
            old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.view().len() > 0,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == entry_lctx.cpu_id(),
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { temp_allc_cache_2m: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m, ..entry_krnl.thrd_mp.spec_index(thrd_ptr).view() }),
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
            !entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().contains(ret.0),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view() =~= entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().insert(ret.0),
            thread_effective_quota_2m(final(krnl).thrd_mp.spec_index(thrd_ptr)) == thread_effective_quota_2m(entry_krnl.thrd_mp.spec_index(thrd_ptr)) - 1,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().state == (PageState::Owned2m { thrd_ptr }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(ret.0)).view().view().owning_ctn == ctn_ptr,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_fields_unchanged(&entry_krnl.thrd_mp.spec_index(thrd_ptr).view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors == entry_krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors,
    {
        let (pg_ptr, Tracked(page_lock_perm)) = pop_stage_2m_page(krnl, alloc_ptr_2m, None, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&gp_lock_perm), Tracked(thread_lock_perm));
        krnl.wunlock_allocator_global_pool_2m(alloc_ptr_2m, Tracked(&mut *lctx), Tracked(gp_lock_perm));
        krnl.wunlock_allocator_cache_2m(alloc_ptr_2m, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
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
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_cache_2m_lock_map(), (alloc_ptr_2m, cpu_id), TypedHeldLock { lock_id: allocator_cache_lock_id(ALLOCATOR_SIZE_2M, cpu_id), mode: TypedLockMode::Write });
                absent_key_implies_map_insert_remove_eq_map(entry_lctx.allocator_global_pool_2m_lock_map(), alloc_ptr_2m,
                    TypedHeldLock { lock_id: entry_krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.lock_id(), mode: TypedLockMode::Write });
            };
        }
        (pg_ptr, Tracked(page_lock_perm))
    }
}
