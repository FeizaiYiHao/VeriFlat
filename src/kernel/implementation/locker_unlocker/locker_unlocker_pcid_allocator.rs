#[cfg(verus_keep_ghost)]
use super::locker_unlocker_pcid_eof::{pcid_allocator_lock_op_eof};
use vstd::prelude::*;
use crate::*;

verus! {
impl KernelK {
    pub fn wlock_pcid_allocator(&mut self, allc_ptr: RwLockPcidAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_allc_mp.dom().contains(allc_ptr),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.lock_id_by_index(held_page).major < PCID_ALLOCATOR_LOCK_MAJOR,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_allc_mp: final(self).pcid_allc_mp, ..*old(self) }),
            final(self).pcid_allc_mp.unchanged_except(&old(self).pcid_allc_mp, allc_ptr),
            final(self).pcid_allc_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).pcid_allc_mp.spec_index(allc_ptr), final(self).pcid_allc_mp.spec_index(allc_ptr), old(self).pcid_allc_mp.lock_id_by_key(allc_ptr), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::PcidAllocator(allc_ptr), TypedHeldLock { lock_id: final(self).pcid_allc_mp.lock_id_by_key(allc_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            pcid_allocator_objects_wf_implies_map_perms_wf(old(self).pcid_allc_mp);
            pcid_allocator_objects_wf_at(old(self).pcid_allc_mp, allc_ptr);
            assert(typed_lock_map_2d_ids_lt(old(lctx).pcid_counter_lock_map(), old(self).pcid_allc_mp.lock_id_by_key(allc_ptr))) by {
                reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); old(self).pcid_allc_mp.perms_wf_implies_lock_id_by_key_at(allc_ptr);
            };
            assert(old(lctx).lock_id_acyclic(old(self).pcid_allc_mp.lock_id_by_key(allc_ptr))) by {
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned);
                reveal(UnLockedMap::typed_shard_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
                old(self).pcid_allc_mp.perms_wf_implies_lock_id_by_key_at(allc_ptr);
            };
            assert(!old(self).pcid_allc_mp.spec_index(allc_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).pcid_allc_mp.spec_index(allc_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).pcid_allocator_lock_map().dom().contains(allc_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        let ret = self.pcid_allc_mp.wlock(allc_ptr, Tracked(&mut *lctx), Ghost(KernelObjId::PcidAllocator(allc_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            pcid_allocator_lock_op_eof(*old(self), *self, allc_ptr);
        }
        ret
    }

    pub fn wunlock_pcid_allocator(&mut self, allc_ptr: RwLockPcidAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_allc_mp.dom().contains(allc_ptr),
            typed_lock_map_contains_mode(old(lctx).pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_allc_mp: final(self).pcid_allc_mp, ..*old(self) }),
            final(self).pcid_allc_mp.unchanged_except(&old(self).pcid_allc_mp, allc_ptr),
            final(self).pcid_allc_mp.perms_wf(),
            final(self).pcid_allc_mp.lock_id_by_key(allc_ptr) == old(self).pcid_allc_mp.lock_id_by_key(allc_ptr),
            wunlock_ensures(old(self).pcid_allc_mp.spec_index(allc_ptr), final(self).pcid_allc_mp.spec_index(allc_ptr)),
            final(lctx).lock_phase() is Release,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidAllocator(allc_ptr), old(self).pcid_allc_mp.lock_id_by_key(allc_ptr)),
    {
        proof {
            assert(old(self).pcid_allc_mp.perms_wf() && old(self).pcid_allc_mp.spec_index(allc_ptr).inv()) by {
                pcid_allocator_objects_wf_implies_map_perms_wf(old(self).pcid_allc_mp); pcid_allocator_objects_wf_at(old(self).pcid_allc_mp, allc_ptr);
            };
            assert(old(lctx).lock_entry_contains(old(self).pcid_allc_mp.lock_id_by_key(allc_ptr), KernelObjId::PcidAllocator(allc_ptr))) by {
                old(self).pcid_allc_mp.typed_lock_map_aligned_write_at(old(lctx).pcid_allocator_lock_map(), old(lctx).thread_id(), allc_ptr);
            };
        }
        assert(self.pcid_allc_mp.spec_index(allc_ptr).wlocked_by(&*lctx)) by { old(self).pcid_allc_mp.typed_lock_map_aligned_write_at(old(lctx).pcid_allocator_lock_map(), old(lctx).thread_id(), allc_ptr); };
        self.pcid_allc_mp.wunlock(allc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::PcidAllocator(allc_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            pcid_allocator_lock_op_eof(*old(self), *self, allc_ptr);
        }
    }
}
} // verus!
