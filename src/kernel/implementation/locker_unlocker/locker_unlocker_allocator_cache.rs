#[cfg(verus_keep_ghost)]
use super::locker_unlocker_allocator_eof::allocator_4k_lock_op_eof;
use vstd::prelude::*;
use crate::*;

verus! {
impl KernelK {
    pub fn wlock_allocator_cache_4k(&mut self, alloc_ptr_4k: RwLockPageAllocatorPtr, cache_cpu: CpuId, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_4k_mp.dom().contains(alloc_ptr_4k),
            index_valid(NUM_CPUS, cache_cpu),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(self).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
            old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
            forall|held_cache: (RwLockPageAllocatorPtr, CpuId)| #![trigger old(lctx).allocator_cache_4k_lock_map().dom().contains(held_cache)] old(lctx).allocator_cache_4k_lock_map().dom().contains(held_cache) ==> held_cache.1 < cache_cpu,
            old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_4k_mp: final(self).allc_4k_mp, ..*old(self) }),
            final(self).allc_4k_mp.unchanged_except(&old(self).allc_4k_mp, alloc_ptr_4k),
            final(self).allc_4k_mp.perms_wf(),
            forall|source: usize| #![trigger final(self).allc_4k_mp.spec_index(alloc_ptr_4k).merge_2m_source_list(source)] source <= NUM_CPUS ==>
                final(self).allc_4k_mp.spec_index(alloc_ptr_4k).merge_2m_source_list(source) == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).merge_2m_source_list(source),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).wf(),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.unchanged_except(&old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches, cache_cpu),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view(), final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view(),
                old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cache_cpu), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr_4k, cache_cpu), TypedHeldLock { lock_id: final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cache_cpu), mode: TypedLockMode::Write }),
    {
        proof {
            assert(old(self).allc_4k_mp.perms_wf() && old(self).allc_4k_mp.spec_index(alloc_ptr_4k).inv()) by { allocator_objects_wf_implies_map_perms_wf(old(self).allc_4k_mp); allocator_objects_wf_at(old(self).allc_4k_mp, alloc_ptr_4k); };
            assert(old(lctx).lock_id_acyclic(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cache_cpu))) by {
                let lock_id = LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: ALLOCATOR_CACHE_4K_MAJOR, minor: old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cache_cpu).minor };
                assert(typed_lock_map_ids_lt(old(lctx).page_lock_map(), lock_id) && typed_lock_map_ids_lt(old(lctx).cpu_lock_map(), lock_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
                assert(typed_lock_map_ids_lt(old(lctx).container_lock_map(), lock_id) && typed_lock_map_ids_lt(old(lctx).process_lock_map(), lock_id)
                    && typed_lock_map_ids_lt(old(lctx).thread_lock_map(), lock_id) && typed_lock_map_ids_lt(old(lctx).endpoint_lock_map(), lock_id) && typed_lock_map_ids_lt(old(lctx).cpu_set_lock_map(), lock_id)
                    && typed_lock_map_ids_lt(old(lctx).pagetable_lock_map(), lock_id) && typed_lock_map_ids_lt(old(lctx).iommu_table_lock_map(), lock_id)) by { reveal(LockedMap::typed_lock_map_aligned); };
                assert(typed_lock_map_2d_ids_lt(old(lctx).cpu_offline_flag_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
                assert(typed_lock_map_2d_ids_lt(old(lctx).scheduler_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_shard_lock_map_aligned); };
                assert(typed_lock_map_2d_ids_lt(old(lctx).pagetable_window_lock_map(), lock_id)) by { reveal(pagetable_window_typed_lock_map_aligned); };
                assert(typed_lock_map_ids_lt(old(lctx).iommu_root_table_lock_map(), lock_id)) by { reveal(iommu_root_table_typed_lock_map_aligned); };
                assert(typed_lock_map_2d_ids_lt(old(lctx).allocator_cache_4k_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
                reveal(LocalContext::lock_id_acyclic);
            };
            assert(!self.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view().locked_by_thread(lctx.thread_id())
                && wlock_requires(self.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view(), &*lctx)) by {
                reveal(UnLockedMap::typed_cache_lock_map_aligned); assert(!lctx.allocator_cache_4k_lock_map().dom().contains((alloc_ptr_4k, cache_cpu)));
            };
        }
        let ret = self.allc_4k_mp.wlock_cache(alloc_ptr_4k, cache_cpu, Tracked(&mut *lctx), Ghost(PageSize::SZ4k));
        proof {
            assert(self.allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp)) by { allocator_cache_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp, alloc_ptr_4k, cache_cpu); };
            allocator_4k_lock_op_eof(*old(self), *self, alloc_ptr_4k);
        }
        ret
    }

    pub fn wunlock_allocator_cache_4k(&mut self, alloc_ptr_4k: RwLockPageAllocatorPtr, cache_cpu: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_4k_mp.dom().contains(alloc_ptr_4k),
            index_valid(NUM_CPUS, cache_cpu),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (alloc_ptr_4k, cache_cpu), TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_4k_mp: final(self).allc_4k_mp, ..*old(self) }),
            final(self).allc_4k_mp.unchanged_except(&old(self).allc_4k_mp, alloc_ptr_4k),
            final(self).allc_4k_mp.perms_wf(),
            forall|source: usize| #![trigger final(self).allc_4k_mp.spec_index(alloc_ptr_4k).merge_2m_source_list(source)] source <= NUM_CPUS ==>
                final(self).allc_4k_mp.spec_index(alloc_ptr_4k).merge_2m_source_list(source) == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).merge_2m_source_list(source),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).wf(),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.unchanged_except(&old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches, cache_cpu),
            wunlock_ensures(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view(), final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view()),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr_4k, cache_cpu), old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).lock_id()),
    {
        proof {
            assert(old(self).allc_4k_mp.perms_wf() && old(self).allc_4k_mp.spec_index(alloc_ptr_4k).inv()) by { allocator_objects_wf_implies_map_perms_wf(old(self).allc_4k_mp); allocator_objects_wf_at(old(self).allc_4k_mp, alloc_ptr_4k); };
            assert(old(lctx).lock_entry_contains(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.lock_id_by_index(cache_cpu), KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr_4k, cache_cpu))) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
        }
        assert(self.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cache_cpu).view().wlocked_by(&*lctx)) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
        self.allc_4k_mp.wunlock_cache(alloc_ptr_4k, cache_cpu, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ4k));
        proof {
            assert(allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp)) by { allocator_cache_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp, alloc_ptr_4k, cache_cpu); };
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            allocator_4k_lock_op_eof(*old(self), *self, alloc_ptr_4k);
        }
    }
}
}
