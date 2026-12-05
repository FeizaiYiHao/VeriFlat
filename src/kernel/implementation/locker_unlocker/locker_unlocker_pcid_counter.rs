use crate::*;
use vstd::prelude::*;

verus! {

impl KernelK {
    pub fn wlock_pcid_counter(&mut self, table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_cnt_mp.dom().contains(table_ptr),
            pcid_valid(pcid),
            old(lctx).kernel_view_locking_state() is Acquire,
            typed_lock_maps_aligned(old(self), old(lctx)),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            !old(lctx).pcid_counter_lock_map().dom().contains((table_ptr, pcid)),
            typed_lock_map_2d_ids_lt(old(lctx).pcid_counter_lock_map(), pcid_counter_lock_id(pcid)),
            forall|cpu: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(cpu)]
                old(lctx).cpu_lock_map().dom().contains(cpu) ==> !(old(self).cpu_arr.spec_index(cpu).view().view().view().state is Off),
            forall|p: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(p)]
                old(lctx).page_lock_map().dom().contains(p) ==> old(self).pg_arr.lock_id_by_index(p).major < PCID_COUNTER_LOCK_MAJOR,
        ensures
            final(self).inv(),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_cnt_mp: final(self).pcid_cnt_mp, ..*old(self) }),
            final(self).pcid_cnt_mp.dom() == old(self).pcid_cnt_mp.dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).pcid_cnt_mp.spec_index(other)]
                final(self).pcid_cnt_mp.dom().contains(other) && other != table_ptr ==> final(self).pcid_cnt_mp.spec_index(other) == old(self).pcid_cnt_mp.spec_index(other),
            final(self).pcid_cnt_mp.spec_index(table_ptr).addr() == old(self).pcid_cnt_mp.spec_index(table_ptr).addr(),
            final(self).pcid_cnt_mp.spec_index(table_ptr).backing_allocator() == old(self).pcid_cnt_mp.spec_index(table_ptr).backing_allocator(),
            final(self).pcid_cnt_mp.spec_index(table_ptr).owning_container == old(self).pcid_cnt_mp.spec_index(table_ptr).owning_container,
            final(self).pcid_cnt_mp.spec_index(table_ptr).container_depth == old(self).pcid_cnt_mp.spec_index(table_ptr).container_depth,
            forall|other: Pcid| #![trigger final(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(other) == old(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(other),
            wlock_ensures(old(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view(), final(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view(),
                pcid_counter_lock_id(pcid), final(lctx), ret.view()),
            lock_ensures(old(lctx), final(lctx), pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(table_ptr, pcid)),
    {
        proof {
            assert(lctx.lock_id_acyclic(pcid_counter_lock_id(pcid))) by {
                reveal(LocalContext::lock_id_acyclic);
                reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(pagetable_window_typed_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned);
                reveal(UnLockedMap::typed_shard_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
            };
            assert(wlock_requires(self.pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view(), &*lctx)) by {
                pcid_counters_perms_wf_at(self.pcid_cnt_mp, table_ptr);
                reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned);
            };
        }
        let ret = self.pcid_cnt_mp.wlock_counter(table_ptr, pcid, Tracked(&mut *lctx));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); };
            pcid_counter_lock_op_eof(*old(self), *self, table_ptr);
        }
        ret
    }

    pub fn wunlock_pcid_counter(&mut self, table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_cnt_mp.dom().contains(table_ptr),
            pcid_valid(pcid),
            typed_lock_maps_aligned(old(self), old(lctx)),
            typed_lock_map_contains_mode(old(lctx).pcid_counter_lock_map(), (table_ptr, pcid), TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().lock_id() == old(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view().locking_thread()->Write_lock_id,
        ensures
            final(self).inv(),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_cnt_mp: final(self).pcid_cnt_mp, ..*old(self) }),
            final(self).pcid_cnt_mp.dom() == old(self).pcid_cnt_mp.dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).pcid_cnt_mp.spec_index(other)]
                final(self).pcid_cnt_mp.dom().contains(other) && other != table_ptr ==> final(self).pcid_cnt_mp.spec_index(other) == old(self).pcid_cnt_mp.spec_index(other),
            final(self).pcid_cnt_mp.spec_index(table_ptr).addr() == old(self).pcid_cnt_mp.spec_index(table_ptr).addr(),
            final(self).pcid_cnt_mp.spec_index(table_ptr).backing_allocator() == old(self).pcid_cnt_mp.spec_index(table_ptr).backing_allocator(),
            final(self).pcid_cnt_mp.spec_index(table_ptr).owning_container == old(self).pcid_cnt_mp.spec_index(table_ptr).owning_container,
            final(self).pcid_cnt_mp.spec_index(table_ptr).container_depth == old(self).pcid_cnt_mp.spec_index(table_ptr).container_depth,
            forall|other: Pcid| #![trigger final(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(other) == old(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(other),
            wunlock_ensures(old(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view(), final(self).pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view()),
            final(lctx).kernel_view_locking_state() is Release,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidCounter(table_ptr, pcid), pcid_counter_lock_id(pcid)),
    {
        proof {
            assert(self.pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view().wlocked_by(lctx)
                && lctx.lock_entry_contains(pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(table_ptr, pcid))) by {
                reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned);
            };
        }
        self.pcid_cnt_mp.wunlock_counter(table_ptr, pcid, Tracked(&mut *lctx), lock_perm);
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); };
            pcid_counter_lock_op_eof(*old(self), *self, table_ptr);
        }
    }
}

proof fn pcid_counter_lock_op_eof(pre: KernelK, post: KernelK, table_ptr: RwLockPcidCountersPtr)
    requires
        pre.inv(),
        post == (KernelK { pcid_cnt_mp: post.pcid_cnt_mp, ..pre }),
        pcid_counters_perms_wf(post.pcid_cnt_mp),
        post.pcid_cnt_mp.dom() == pre.pcid_cnt_mp.dom(),
        post.pcid_cnt_mp.dom().contains(table_ptr),
        post.pcid_cnt_mp.spec_index(table_ptr).addr() == pre.pcid_cnt_mp.spec_index(table_ptr).addr(),
        post.pcid_cnt_mp.spec_index(table_ptr).backing_allocator() == pre.pcid_cnt_mp.spec_index(table_ptr).backing_allocator(),
        post.pcid_cnt_mp.spec_index(table_ptr).owning_container == pre.pcid_cnt_mp.spec_index(table_ptr).owning_container,
        post.pcid_cnt_mp.spec_index(table_ptr).container_depth == pre.pcid_cnt_mp.spec_index(table_ptr).container_depth,
        forall|other: RwLockPcidCountersPtr| #![trigger post.pcid_cnt_mp.spec_index(other)]
            post.pcid_cnt_mp.dom().contains(other) && other != table_ptr ==> post.pcid_cnt_mp.spec_index(other) == pre.pcid_cnt_mp.spec_index(other),
        forall|pcid: Pcid| #![trigger post.pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid)]
            pcid_valid(pcid) ==> post.pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view().view()
                == pre.pcid_cnt_mp.spec_index(table_ptr).cells.spec_index(pcid).view().view(),
    ensures post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_cnt_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_allocator_pcid_counters_partition_wf(post.pcid_allc_mp, post.pcid_cnt_mp)) by {
        reveal(pcid_allocator_pcid_counters_partition_wf);
        assert forall|allocator: RwLockPcidAllocatorPtr, pcid: Pcid|
            post.pcid_allc_mp.dom().contains(allocator) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            implies #[trigger] pcid_allocator_counter_partition_entry(post.pcid_allc_mp, post.pcid_cnt_mp, allocator, pcid) by {
            pcid_allocator_pcid_counters_partition_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, allocator, pcid);
        }
    };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_cnt_mp))
        by { reveal(thread_pcid_counter_reservation_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_cnt_mp)) by { reveal(process_pcid_counter_wf); };
}

}
