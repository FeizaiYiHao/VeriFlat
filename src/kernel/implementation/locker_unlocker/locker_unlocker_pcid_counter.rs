use crate::*;
#[cfg(verus_keep_ghost)]
use super::locker_unlocker_pcid_counter_eof::pcid_counter_lock_op_eof;
use vstd::prelude::*;

verus! {
impl KernelK {
    pub fn wlock_pcid_counter(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(self), old(lctx)),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            !old(lctx).pcid_counter_lock_map().dom().contains((pcid_counters_table_ptr, pcid)),
            typed_lock_map_2d_ids_lt(old(lctx).pcid_counter_lock_map(), pcid_counter_lock_id(pcid)),
            forall|cpu: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(cpu)]
                old(lctx).cpu_lock_map().dom().contains(cpu) ==> !(old(self).cpu_arr.spec_index(cpu).view().view().view().state is Off),
            forall|p: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(p)]
                old(lctx).page_lock_map().dom().contains(p) ==> old(self).pg_arr.lock_id_by_index(p).major < PCID_COUNTER_LOCK_MAJOR,
        ensures
            final(self).inv(),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count <= NUM_PAGES,
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_counters_mp: final(self).pcid_counters_mp, ..*old(self) }),
            final(self).pcid_counters_mp.dom() == old(self).pcid_counters_mp.dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).pcid_counters_mp.spec_index(other)]
                final(self).pcid_counters_mp.dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).pcid_counters_mp.spec_index(other) == old(self).pcid_counters_mp.spec_index(other),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr() == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr(),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator(),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth,
            forall|other: Pcid| #![trigger final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            wlock_ensures(old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(), final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(),
                pcid_counter_lock_id(pcid), final(lctx), ret.view()),
            lock_ensures(old(lctx), final(lctx), pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid)),
    {
        proof {
            assert(lctx.lock_id_acyclic(pcid_counter_lock_id(pcid))) by {
                reveal(LocalContext::lock_id_acyclic);
                reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(pagetable_window_typed_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned);
                reveal(UnLockedMap::typed_shard_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
            };
            assert(wlock_requires(self.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(), &*lctx)) by {
                pcid_counters_objects_wf_at(self.pcid_counters_mp, pcid_counters_table_ptr);
                reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned);
            };
        }
        let ret = self.pcid_counters_mp.wlock_counter(pcid_counters_table_ptr, pcid, Tracked(&mut *lctx));
        proof { assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); }; pcid_counter_lock_op_eof(*old(self), *self, pcid_counters_table_ptr, pcid); }
        ret
    }

    pub fn wunlock_pcid_counter(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            typed_lock_maps_aligned(old(self), old(lctx)),
            typed_lock_map_contains_mode(old(lctx).pcid_counter_lock_map(), (pcid_counters_table_ptr, pcid), TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread()->Write_lock_id,
        ensures
            final(self).inv(),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count <= NUM_PAGES,
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_counters_mp: final(self).pcid_counters_mp, ..*old(self) }),
            final(self).pcid_counters_mp.dom() == old(self).pcid_counters_mp.dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).pcid_counters_mp.spec_index(other)]
                final(self).pcid_counters_mp.dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).pcid_counters_mp.spec_index(other) == old(self).pcid_counters_mp.spec_index(other),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr() == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr(),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator(),
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth,
            forall|other: Pcid| #![trigger final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            wunlock_ensures(old(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(), final(self).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view()),
            final(lctx).lock_phase() is Release,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid), pcid_counter_lock_id(pcid)),
    {
        proof {
            assert(self.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().wlocked_by(lctx)
                && lctx.lock_entry_contains(pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid))) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); };
        }
        self.pcid_counters_mp.wunlock_counter(pcid_counters_table_ptr, pcid, Tracked(&mut *lctx), lock_perm);
        proof { assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); }; pcid_counter_lock_op_eof(*old(self), *self, pcid_counters_table_ptr, pcid); }
    }
}
}
