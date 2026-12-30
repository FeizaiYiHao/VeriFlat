// Module group: `locker_unlocker_allocator_global_pool_1g`, `locker_unlocker_quota_ordered`, `locker_unlocker_page`, `locker_unlocker_page_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
#[cfg(verus_keep_ghost)]
use super::locker_unlocker_allocator_eof::{allocator_acquire_conditions_implies_lock_id_acyclic, allocator_1g_lock_op_eof, allocator_4k_lock_op_eof, allocator_2m_lock_op_eof};
use vstd::prelude::*;
use crate::*;

// ---- locker_unlocker_allocator_global_pool_1g.rs ----
verus! {
/// What `KernelK::wlock_allocator_global_pool_1g_ordered` needs before it takes the lock, in its own query: the allocator map
/// is well formed, the pool's lock id is acyclic for this thread, and the thread does not hold the pool yet.
proof fn wlock_allocator_global_pool_1g_ordered_requires_implies_lock_acquirable(k: KernelK, lctx: LocalContext, alloc_ptr_1g: RwLockPageAllocatorPtr)
    requires
        k.inv(),
        k.allc_1g_mp.dom().contains(alloc_ptr_1g),
        lctx.lock_phase() is Acquire,
        lctx.pcid_counter_lock_map().dom().is_empty(),
        lctx.pcid_allocator_lock_map().dom().is_empty(),
        lctx.pcid_needflush_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger lctx.cpu_lock_map().dom().contains(held_cpu_id)] lctx.cpu_lock_map().dom().contains(held_cpu_id) ==> !(k.cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger lctx.page_lock_map().dom().contains(held_page)] lctx.page_lock_map().dom().contains(held_page) ==> k.pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        forall|held_thread: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(held_thread)] lctx.thread_lock_map().dom().contains(held_thread) ==> !(k.thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        lctx.allocator_quota_4k_lock_map().dom().is_empty(),
        lctx.allocator_quota_2m_lock_map().dom().is_empty(),
        lctx.allocator_quota_1g_lock_map().dom().is_empty(),
        forall|held: RwLockPageAllocatorPtr| #![trigger lctx.allocator_global_pool_1g_lock_map().dom().contains(held)] lctx.allocator_global_pool_1g_lock_map().dom().contains(held)
            ==> k.allc_1g_mp.spec_index(held).owning_ctn < k.allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn,
        typed_lock_maps_aligned(&k, &lctx),
    ensures
        k.allc_1g_mp.perms_wf(),
        k.allc_1g_mp.spec_index(alloc_ptr_1g).inv(),
        lctx.lock_id_acyclic(k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id()),
        !k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.locked_by_thread(lctx.thread_id()),
        wlock_requires(k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool, &lctx),
{
    assert(k.allc_1g_mp.perms_wf() && k.allc_1g_mp.spec_index(alloc_ptr_1g).inv()) by { allocator_objects_wf_implies_map_perms_wf(k.allc_1g_mp); allocator_objects_wf_at(k.allc_1g_mp, alloc_ptr_1g); };
    assert(lctx.lock_id_acyclic(k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id())) by {
        held_global_pools_owned_below_implies_global_pool_lock_ids_lt(k.allc_1g_mp, lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id(), alloc_ptr_1g);
        allocator_acquire_conditions_implies_lock_id_acyclic(k, lctx, k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id());
    };
    assert(!k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.locked_by_thread(lctx.thread_id()) && wlock_requires(k.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool, &lctx)) by {
        reveal(UnLockedMap::typed_global_pool_lock_map_aligned); assert(!lctx.allocator_global_pool_1g_lock_map().dom().contains(alloc_ptr_1g));
    };
}

impl KernelK {
    /// Write-hold the global pool of the 1G allocator `alloc_ptr_1g` while 4K and 2M global pools may be held; 1G global pools are ordered by their
    /// owning container (the pool minor).
    pub fn wlock_allocator_global_pool_1g_ordered(&mut self, alloc_ptr_1g: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_1g_mp.dom().contains(alloc_ptr_1g),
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
            forall|held: RwLockPageAllocatorPtr| #![trigger old(lctx).allocator_global_pool_1g_lock_map().dom().contains(held)] old(lctx).allocator_global_pool_1g_lock_map().dom().contains(held)
                ==> old(self).allc_1g_mp.spec_index(held).owning_ctn < old(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_1g_mp: final(self).allc_1g_mp, ..*old(self) }),
            final(self).allc_1g_mp.unchanged_except(&old(self).allc_1g_mp, alloc_ptr_1g),
            final(self).allc_1g_mp.perms_wf(),
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).wf(),
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).total_free_pgs == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).total_free_pgs,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool, final(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool, old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, alloc_ptr_1g), TypedHeldLock { lock_id: final(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id(), mode: TypedLockMode::Write }),
    {
        proof { wlock_allocator_global_pool_1g_ordered_requires_implies_lock_acquirable(*old(self), *old(lctx), alloc_ptr_1g); }
        let ret = self.allc_1g_mp.wlock_global_pool(alloc_ptr_1g, Tracked(&mut *lctx), Ghost(PageSize::SZ1g));
        proof {
            assert(self.allc_1g_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_1g_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_1g_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_1g_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_1g_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(allocator_invariant_fields_unchanged(old(self).allc_1g_mp, self.allc_1g_mp)) by { allocator_global_pool_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_1g_mp, self.allc_1g_mp, alloc_ptr_1g); };
            allocator_1g_lock_op_eof(*old(self), *self, alloc_ptr_1g);
        }
        ret
    }

    /// Release the write hold on the global pool of the 1G allocator `alloc_ptr_1g`.
    pub fn wunlock_allocator_global_pool_1g(&mut self, alloc_ptr_1g: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_1g_mp.dom().contains(alloc_ptr_1g),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).allocator_global_pool_1g_lock_map(), alloc_ptr_1g, TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_1g_mp: final(self).allc_1g_mp, ..*old(self) }),
            final(self).allc_1g_mp.unchanged_except(&old(self).allc_1g_mp, alloc_ptr_1g),
            final(self).allc_1g_mp.perms_wf(),
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).wf(),
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).total_free_pgs == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).total_free_pgs,
            wunlock_ensures(old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool, final(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, alloc_ptr_1g), old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id()),
    {
        proof {
            assert(old(self).allc_1g_mp.perms_wf() && old(self).allc_1g_mp.spec_index(alloc_ptr_1g).inv()) by { allocator_objects_wf_implies_map_perms_wf(old(self).allc_1g_mp); allocator_objects_wf_at(old(self).allc_1g_mp, alloc_ptr_1g); };
            assert(old(lctx).lock_entry_contains(old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.lock_id(), KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, alloc_ptr_1g))) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
        }
        assert(self.allc_1g_mp.spec_index(alloc_ptr_1g).global_pool.wlocked_by(&*lctx)) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
        self.allc_1g_mp.wunlock_global_pool(alloc_ptr_1g, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ1g));
        proof {
            assert(allocator_invariant_fields_unchanged(old(self).allc_1g_mp, self.allc_1g_mp)) by { allocator_global_pool_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_1g_mp, self.allc_1g_mp, alloc_ptr_1g); };
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            allocator_1g_lock_op_eof(*old(self), *self, alloc_ptr_1g);
        }
    }
}
} // verus!

// ---- locker_unlocker_quota_ordered.rs ----
verus! {
impl KernelK {
    /// Like `wlock_allocator_quota_4k`, but other 4K quotas may be held: same-size quotas are ordered by their owning container (the quota minor).
    pub fn wlock_allocator_quota_4k_ordered(&mut self, alloc_ptr_4k: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_4k_mp.dom().contains(alloc_ptr_4k),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            forall|held: RwLockPageAllocatorPtr| #![trigger old(lctx).allocator_quota_4k_lock_map().dom().contains(held)] old(lctx).allocator_quota_4k_lock_map().dom().contains(held)
                ==> old(self).allc_4k_mp.spec_index(held).owning_ctn < old(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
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
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).wf(),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota, final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota, old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ4k, alloc_ptr_4k), TypedHeldLock { lock_id: final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id(), mode: TypedLockMode::Write }),
    {
        proof {
            allocator_objects_wf_implies_map_perms_wf(old(self).allc_4k_mp);
            allocator_objects_wf_at(old(self).allc_4k_mp, alloc_ptr_4k);
            assert(old(lctx).lock_id_acyclic(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id())) by {
                held_quotas_owned_below_implies_quota_lock_ids_lt(old(self).allc_4k_mp, old(lctx).allocator_quota_4k_lock_map(), old(lctx).thread_id(), alloc_ptr_4k);
                allocator_acquire_conditions_implies_lock_id_acyclic(*old(self), *old(lctx), old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id());
            };
        }
        assert(!self.allc_4k_mp.spec_index(alloc_ptr_4k).quota.locked_by_thread(lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        let ret = self.allc_4k_mp.wlock_quota(alloc_ptr_4k, Tracked(&mut *lctx), Ghost(PageSize::SZ4k));
        proof {
            assert(self.allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            wlock_allocator_quota_4k_ordered_eof(*old(self), *self, alloc_ptr_4k);
        }
        ret
    }

    /// Like `wlock_allocator_quota_2m`, but other 2M quotas may be held: same-size quotas are ordered by their owning container (the quota minor).
    pub fn wlock_allocator_quota_2m_ordered(&mut self, alloc_ptr_2m: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_2m_mp.dom().contains(alloc_ptr_2m),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            forall|held: RwLockPageAllocatorPtr| #![trigger old(lctx).allocator_quota_2m_lock_map().dom().contains(held)] old(lctx).allocator_quota_2m_lock_map().dom().contains(held)
                ==> old(self).allc_2m_mp.spec_index(held).owning_ctn < old(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn,
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_2m_mp: final(self).allc_2m_mp, ..*old(self) }),
            final(self).allc_2m_mp.unchanged_except(&old(self).allc_2m_mp, alloc_ptr_2m),
            final(self).allc_2m_mp.perms_wf(),
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).wf(),
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).total_free_pgs == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).total_free_pgs,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota, final(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota, old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ2m, alloc_ptr_2m), TypedHeldLock { lock_id: final(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id(), mode: TypedLockMode::Write }),
    {
        proof {
            allocator_objects_wf_implies_map_perms_wf(old(self).allc_2m_mp);
            allocator_objects_wf_at(old(self).allc_2m_mp, alloc_ptr_2m);
            assert(old(lctx).lock_id_acyclic(old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id())) by {
                held_quotas_owned_below_implies_quota_lock_ids_lt(old(self).allc_2m_mp, old(lctx).allocator_quota_2m_lock_map(), old(lctx).thread_id(), alloc_ptr_2m);
                allocator_acquire_conditions_implies_lock_id_acyclic(*old(self), *old(lctx), old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id());
            };
        }
        assert(!self.allc_2m_mp.spec_index(alloc_ptr_2m).quota.locked_by_thread(lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        let ret = self.allc_2m_mp.wlock_quota(alloc_ptr_2m, Tracked(&mut *lctx), Ghost(PageSize::SZ2m));
        proof {
            assert(self.allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(allocator_invariant_fields_unchanged(old(self).allc_2m_mp, self.allc_2m_mp)) by { allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_2m_mp, self.allc_2m_mp, alloc_ptr_2m); };
            allocator_2m_lock_op_eof(*old(self), *self, alloc_ptr_2m);
        }
        ret
    }

    /// Like `wlock_allocator_quota_1g`, but other 1G quotas may be held: same-size quotas are ordered by their owning container (the quota minor).
    pub fn wlock_allocator_quota_1g_ordered(&mut self, alloc_ptr_1g: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_1g_mp.dom().contains(alloc_ptr_1g),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            forall|held: RwLockPageAllocatorPtr| #![trigger old(lctx).allocator_quota_1g_lock_map().dom().contains(held)] old(lctx).allocator_quota_1g_lock_map().dom().contains(held)
                ==> old(self).allc_1g_mp.spec_index(held).owning_ctn < old(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_1g_mp: final(self).allc_1g_mp, ..*old(self) }),
            final(self).allc_1g_mp.unchanged_except(&old(self).allc_1g_mp, alloc_ptr_1g),
            final(self).allc_1g_mp.perms_wf(),
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).wf(),
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).cpu_caches,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).global_pool,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).owning_ctn,
            final(self).allc_1g_mp.spec_index(alloc_ptr_1g).total_free_pgs == old(self).allc_1g_mp.spec_index(alloc_ptr_1g).total_free_pgs,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota, final(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota, old(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ1g, alloc_ptr_1g), TypedHeldLock { lock_id: final(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota.lock_id(), mode: TypedLockMode::Write }),
    {
        proof {
            allocator_objects_wf_implies_map_perms_wf(old(self).allc_1g_mp);
            allocator_objects_wf_at(old(self).allc_1g_mp, alloc_ptr_1g);
            assert(old(lctx).lock_id_acyclic(old(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota.lock_id())) by {
                held_quotas_owned_below_implies_quota_lock_ids_lt(old(self).allc_1g_mp, old(lctx).allocator_quota_1g_lock_map(), old(lctx).thread_id(), alloc_ptr_1g);
                allocator_acquire_conditions_implies_lock_id_acyclic(*old(self), *old(lctx), old(self).allc_1g_mp.spec_index(alloc_ptr_1g).quota.lock_id());
            };
        }
        assert(!self.allc_1g_mp.spec_index(alloc_ptr_1g).quota.locked_by_thread(lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        let ret = self.allc_1g_mp.wlock_quota(alloc_ptr_1g, Tracked(&mut *lctx), Ghost(PageSize::SZ1g));
        proof {
            assert(self.allc_1g_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_1g_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_1g_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_1g_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_1g_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(allocator_invariant_fields_unchanged(old(self).allc_1g_mp, self.allc_1g_mp)) by { allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_1g_mp, self.allc_1g_mp, alloc_ptr_1g); };
            allocator_1g_lock_op_eof(*old(self), *self, alloc_ptr_1g);
        }
        ret
    }
}

/// Closes `inv()` and the unchanged-field facts after the 4K quota lock of `wlock_allocator_quota_4k_ordered`, apart from
/// the function's lock-map goals, so that the two groups do not share one query.
proof fn wlock_allocator_quota_4k_ordered_eof(pre: KernelK, post: KernelK, alloc_ptr_4k: RwLockPageAllocatorPtr)
    requires
        pre.inv(),
        post == (KernelK { allc_4k_mp: post.allc_4k_mp, ..pre }),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.dom() =~= pre.allc_4k_mp.dom(),
        post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, alloc_ptr_4k),
        post.allc_4k_mp.spec_index(alloc_ptr_4k).inv(),
        post.allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == pre.allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
        post.allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == pre.allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
        post.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches == pre.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches,
        post.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == pre.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
        post.allc_4k_mp.spec_index(alloc_ptr_4k).quota.view() == pre.allc_4k_mp.spec_index(alloc_ptr_4k).quota.view(),
    ensures
        post.inv(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post),
{
    assert(kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(pre.allc_4k_mp, post.allc_4k_mp, alloc_ptr_4k);
    allocator_4k_lock_op_eof(pre, post, alloc_ptr_4k);
}
} // verus!

// ---- locker_unlocker_page.rs ----
verus! {
impl KernelK {
    pub fn wlock_page(&mut self, pg_idx: PageIndex, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_PAGES, pg_idx),
            old(lctx).lock_phase() is Acquire,
            {
                let major = old(self).pg_arr.lock_id_by_index(pg_idx).major;
                &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
                &&& forall|held_flag: (RwLockCpuOfflineFlagsPtr, CpuId)| #![trigger old(lctx).cpu_offline_flag_lock_map().dom().contains(held_flag)]
                    old(lctx).cpu_offline_flag_lock_map().dom().contains(held_flag) ==> {
                        let flag_container = old(self).cpu_offline_mp.spec_index(held_flag.0).owning_ctn.view();
                        &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), flag_container, TypedLockMode::Write)
                        &&& old(self).ctn_mp.spec_index(flag_container).being_killed()
                    }
                &&& forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                &&& forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page)
                    ==> old(self).pg_arr.lock_id_by_index(held_page).major < major || (old(self).pg_arr.lock_id_by_index(held_page).major == major && held_page < pg_idx)
                &&& major < FREE_PAGE_LOCK_MAJOR ==> {
                    ||| {
                        &&& old(lctx).scheduler_lock_map().dom().is_empty()
                        &&& old(lctx).cpu_set_lock_map().dom().is_empty()
                        &&& old(lctx).holds_no_allocator_locks(PageSize::SZ4k)
                        &&& old(lctx).holds_no_allocator_locks(PageSize::SZ2m)
                        &&& old(lctx).holds_no_allocator_locks(PageSize::SZ1g)
                    }
                    // A killer retiring a marked container may hold that container's marked cpu set, whose killed lock id is
                    // below every page.
                    ||| {
                        &&& old(lctx).scheduler_lock_map().dom().is_empty()
                        &&& forall|held_cpu_set: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(held_cpu_set)]
                            old(lctx).cpu_set_lock_map().dom().contains(held_cpu_set) ==> old(self).cpu_set_mp.spec_index(held_cpu_set).being_killed()
                        &&& old(lctx).holds_no_allocator_locks(PageSize::SZ4k)
                        &&& old(lctx).holds_no_allocator_locks(PageSize::SZ2m)
                        &&& old(lctx).holds_no_allocator_locks(PageSize::SZ1g)
                    }
                }
                &&& major < ENDPOINT_PAGE_MAJOR ==> old(lctx).endpoint_lock_map().dom().is_empty()
                &&& major < PCID_ALLOCATOR_LOCK_MAJOR ==> old(lctx).pcid_allocator_lock_map().dom().is_empty()
                &&& major <= PCID_COUNTER_LOCK_MAJOR ==> old(lctx).pcid_counter_lock_map().dom().is_empty()
                &&& major < PAGETABLE_PAGE_MAJOR ==> {
                    &&& old(lctx).pagetable_lock_map().dom().is_empty()
                    &&& old(lctx).iommu_table_lock_map().dom().is_empty()
                    &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
                    &&& forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread) ==> {
                        let state = old(self).thrd_mp.spec_index(held_thread).view().state;
                        !(state.is_endpoint_waiting() || (state.is_reply_waiting() && major <= THREAD_DANGLING_LOCK_MAJOR) || state is IPC_TRANSIT || state is ZOMBIE)
                    }
                }
                &&& major < THREAD_SCHEDULED_LOCK_MAJOR ==> forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
                    ==> old(self).thrd_mp.spec_index(held_thread).being_killed() || !(old(self).thrd_mp.spec_index(held_thread).view().state is SCHEDULED)
            },
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            !old(lctx).page_lock_map().dom().contains(pg_idx),
            final(lctx).page_lock_map().dom().contains(pg_idx),
            // ---- Kernel-wide invariant re-established ----
            final(self).inv(),
            final(self).pg_arr.inv(),
            final(self).pg_arr.spec_index(pg_idx).view().inv(),
            final(self).pg_arr.spec_index(pg_idx).view().is_init(),
            final(self).pg_arr.spec_index(pg_idx).view().view().inv(),
            final(self).pg_arr.spec_index(pg_idx).view().view().addr == page_index2page_ptr(pg_idx),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            // ---- Every held lock still matches lctx (page slot now locked) ----
            typed_lock_maps_aligned(final(self), final(lctx)),
            // ---- Field framing: only page_array's slot lock state moves ----
            *final(self) == (KernelK { pg_arr: final(self).pg_arr, ..*old(self) }),
            // ---- page_array: only the targeted slot's lock state changed ----
            final(self).pg_arr.unchanged_except(&old(self).pg_arr, pg_idx),
            held_pages_unchanged(old(self).pg_arr, final(self).pg_arr, old(lctx)),
            // ---- The lock perm + lock ensures (forwarded from LockedArray::wlock) ----
            wlock_ensures(old(self).pg_arr.spec_index(pg_idx).view(), final(self).pg_arr.spec_index(pg_idx).view(), old(self).pg_arr.lock_id_by_index(pg_idx), final(lctx), ret.view()),
            lock_ensures(old(lctx), final(lctx), old(self).pg_arr.lock_id_by_index(pg_idx), KernelObjId::Page(pg_idx)),
    {
        proof {
            page_array_wf_implies_page_array_inv(old(self).pg_arr);
            page_array_wf_at(old(self).pg_arr, pg_idx);
            assert(typed_lock_map_2d_ids_lt(old(lctx).pcid_counter_lock_map(), old(self).pg_arr.lock_id_by_index(pg_idx))) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); };
            assert(old(lctx).lock_id_acyclic(old(self).pg_arr.lock_id_by_index(pg_idx))) by {
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned); reveal(UnLockedMap::typed_shard_lock_map_aligned);
                reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
            };
            assert(!lctx.page_lock_map().dom().contains(pg_idx));
            assert(wlock_requires(self.pg_arr.spec_index(pg_idx).view(), &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
        }
        let ret = self.pg_arr.wlock(pg_idx, Tracked(&mut *lctx), Ghost(KernelObjId::Page(pg_idx)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
            assert(held_pages_unchanged(old(self).pg_arr, self.pg_arr, old(lctx))) by { reveal(LockedArray::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            page_lock_op_eof(*old(self), *self, pg_idx);
            assert(self.pg_arr.inv() && self.pg_arr.spec_index(pg_idx).view().view().addr == page_index2page_ptr(pg_idx)) by { page_array_wf_implies_page_array_inv(self.pg_arr); page_array_wf_at(self.pg_arr, pg_idx); };
        }
        ret
    }

    pub fn wunlock_page(&mut self, pg_idx: PageIndex, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_PAGES, pg_idx),
            typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            // ---- Kernel-wide invariant re-established ----
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            // ---- Every held lock still matches lctx (page slot now released) ----
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pg_arr: final(self).pg_arr, ..*old(self) }),
            // ---- page_array: only the targeted slot's lock state changed (now unlocked) ----
            final(self).pg_arr.unchanged_except(&old(self).pg_arr, pg_idx),
            final(self).pg_arr.lock_id_by_index(pg_idx) == old(self).pg_arr.lock_id_by_index(pg_idx),
            // ---- wunlock ensures (forwarded from LockedArray::wunlock) ----
            wunlock_ensures(old(self).pg_arr.spec_index(pg_idx).view(), final(self).pg_arr.spec_index(pg_idx).view()),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::Page(pg_idx), old(self).pg_arr.lock_id_by_index(pg_idx)),
    {
        assert(self.pg_arr.inv() && self.pg_arr.spec_index(pg_idx).view().inv()) by { page_array_wf_implies_page_array_inv(self.pg_arr); page_array_wf_at(self.pg_arr, pg_idx); };
        assert({
            &&& lctx.lock_entry_contains(self.pg_arr.lock_id_by_index(pg_idx), KernelObjId::Page(pg_idx))
            &&& self.pg_arr.spec_index(pg_idx).view().wlocked_by(&*lctx)
        }) by { reveal(LockedArray::typed_lock_map_aligned); };
        self.pg_arr.wunlock(pg_idx, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Page(pg_idx)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            page_lock_op_eof(*old(self), *self, pg_idx);
        }
    }
}
} // verus!

// ---- locker_unlocker_page_eof.rs ----
verus! {
/// Closes `inv()` after a page write lock or unlock: only the target slot's lock state moved.
pub(super) proof fn page_lock_op_eof(pre: KernelK, post: KernelK, pg_idx: PageIndex)
    requires
        pre.inv(),
        index_valid(NUM_PAGES, pg_idx),
        post == (KernelK { pg_arr: post.pg_arr, ..pre }),
        post.pg_arr.inv(),
        post.pg_arr.unchanged_except(&pre.pg_arr, pg_idx),
        post.pg_arr.spec_index(pg_idx).view().inv(),
    ensures
        post.inv(),
{
    assert(page_array_wf(post.pg_arr)) by { lock_op_implies_page_array_wf_preserved_forall(); };
    assert(page_invariant_fields_unchanged(pre.pg_arr, post.pg_arr)) by { page_lock_op_implies_page_invariant_fields_unchanged(pre.pg_arr, post.pg_arr, pg_idx); };
    assert(post.memory_management_inv()) by { page_invariant_fields_unchanged_implies_memory_management_inv_preserved_forall(); };
}
} // verus!
