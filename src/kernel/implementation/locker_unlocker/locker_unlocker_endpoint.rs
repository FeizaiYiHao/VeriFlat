// Module group: `locker_unlocker_scheduler_eof`, `locker_unlocker_pcid_allocator`, `locker_unlocker_pcid_counter`, `locker_unlocker_pcid_eof`, `locker_unlocker_endpoint`, `locker_unlocker_endpoint_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::locker_unlocker_pcid_counter_eof::pcid_counter_lock_op_eof;

// ---- locker_unlocker_scheduler_eof.rs ----
verus! {
/// Closes `inv()` after a scheduler-shard write lock or unlock: only the shard's lock state moved.
pub(super) proof fn scheduler_shard_lock_op_eof(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId)
    requires
        pre.inv(),
        pre.sched_mp.dom().contains(sched_ptr),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { sched_mp: post.sched_mp, ..pre }),
        post.sched_mp.perms_wf(),
        post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr),
        post.sched_mp.spec_index(sched_ptr).inv(),
        post.sched_mp.spec_index(sched_ptr).owning_ctn == pre.sched_mp.spec_index(sched_ptr).owning_ctn,
        post.sched_mp.spec_index(sched_ptr).shards.unchanged_except(&pre.sched_mp.spec_index(sched_ptr).shards, cpu_id),
        post.sched_mp.spec_index(sched_ptr).shards.lock_id_by_index(cpu_id) == pre.sched_mp.spec_index(sched_ptr).shards.lock_id_by_index(cpu_id),
        post.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().inv(),
        post.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view() == pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view(),
        post.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().being_killed() == pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().being_killed(),
        scheduler_shards_of(post.sched_mp.spec_index(sched_ptr)) == scheduler_shards_of(pre.sched_mp.spec_index(sched_ptr)),
    ensures
        post.inv(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    assert(scheduler_objects_wf(post.sched_mp)) by { reveal(scheduler_objects_wf); };
    assert(scheduler_invariant_fields_unchanged(pre.sched_mp, post.sched_mp)) by { scheduler_lock_op_implies_scheduler_invariant_fields_unchanged(pre.sched_mp, post.sched_mp, sched_ptr, cpu_id); };
    cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view());
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
    assert(post.memory_management_inv()) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(post.process_management_inv()) by { reveal(container_thread_wf); reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_scheduler_wf); };
}
} // verus!

// ---- locker_unlocker_pcid_allocator.rs ----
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
            assert(typed_lock_map_2d_ids_lt(old(lctx).pcid_counter_lock_map(), old(self).pcid_allc_mp.lock_id_by_key(allc_ptr))) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); old(self).pcid_allc_mp.perms_wf_implies_lock_id_by_key_at(allc_ptr); };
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

// ---- locker_unlocker_pcid_counter.rs ----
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

// ---- locker_unlocker_pcid_eof.rs ----
verus! {
/// A PCID-allocator lock or unlock keeps every allocator's reservations.
proof fn pcid_allocator_lock_op_eof_reservations_kept(pre: KernelK, post: KernelK, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, allc_ptr),
        post.pcid_allc_mp.spec_index(allc_ptr).view_ghost() == pre.pcid_allc_mp.spec_index(allc_ptr).view_ghost(),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa)
                ==> post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p) == pre.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p),
{
}

/// Closes `inv()` after a PCID-allocator write lock or unlock: only the target entry's lock state moved.
pub(super) proof fn pcid_allocator_lock_op_eof(pre: KernelK, post: KernelK, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pre.inv(),
        pre.pcid_allc_mp.dom().contains(allc_ptr),
        post == (KernelK { pcid_allc_mp: post.pcid_allc_mp, ..pre }),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, allc_ptr),
        post.pcid_allc_mp.spec_index(allc_ptr).inv(),
        post.pcid_allc_mp.spec_index(allc_ptr).view() == pre.pcid_allc_mp.spec_index(allc_ptr).view(),
        post.pcid_allc_mp.spec_index(allc_ptr).view_rodata() == pre.pcid_allc_mp.spec_index(allc_ptr).view_rodata(),
        post.pcid_allc_mp.spec_index(allc_ptr).view_ghost() == pre.pcid_allc_mp.spec_index(allc_ptr).view_ghost(),
        post.pcid_allc_mp.spec_index(allc_ptr).being_killed() == pre.pcid_allc_mp.spec_index(allc_ptr).being_killed(),
        forall|pa: RwLockPcidAllocatorPtr, pcid: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid)]
            post.pcid_allc_mp.dom().contains(pa) ==> post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid) == pre.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid),
    ensures
        post.inv(),
{
    assert(pcid_allocator_objects_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_objects_wf); };
    assert(pcid_allocator_reservations_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_reservations_wf); };
    assert(post.memory_management_inv()) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
        pcid_allocator_lock_op_eof_reservations_kept(pre, post, allc_ptr); reveal(thread_pcid_counter_reservation_wf);
    };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
}

/// Closes `inv()` after `wlock_pcid_needflush`: the entry is write-held and names its holder cpu; every view is unchanged.
pub(super) proof fn wlock_pcid_needflush_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, holder: CpuId)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        index_valid(NUM_CPUS, holder),
        post == (KernelK { pcid_needflush: post.pcid_needflush, ..pre }),
        post.pcid_needflush.inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view().index() == (cpu_id, pcid),
        !pre.pcid_needflush.spec_index(cpu_id, pcid).locked(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == Some(holder),
        post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread() is Write,
        post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_thrd_id == holder,
        forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] #![trigger pre.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> {
            &&& post.pcid_needflush.spec_index(c, p).view() == pre.pcid_needflush.spec_index(c, p).view()
            &&& ((c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
        },
    ensures
        post.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
{
    assert(post.subsystems_inv()) by { reveal(pcid_needflush_wf); reveal(cpu_hw_cr3_pcid_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
    assert(post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id) by { reveal(cpu_hw_cr3_pcid_wf); };
}

/// Closes `inv()` after `wunlock_pcid_needflush`: the released entry names no holder, and a released active PCID is
/// stored in the hardware cr3/pcid word with the cpu's current CR3.
pub(super) proof fn wunlock_pcid_needflush_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid || pre.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pcid),
        post == (KernelK { pcid_needflush: post.pcid_needflush, ..pre }),
        post.pcid_needflush.inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).inv(),
        !post.pcid_needflush.spec_index(cpu_id, pcid).locked(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() is None,
        forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] #![trigger pre.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> {
            &&& post.pcid_needflush.spec_index(c, p).view() == pre.pcid_needflush.spec_index(c, p).view()
            &&& ((c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
        },
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(pcid_needflush_wf); reveal(cpu_hw_cr3_pcid_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
}

/// Closes `inv()` after `mark_pcid_needflush`: the write-held entry's flush flag is set; its lock state and holder are
/// unchanged.
pub(super) proof fn mark_pcid_needflush_eof(pre: KernelK, post: KernelK, lctx: LocalContext, cpu_id: CpuId, pcid: Pcid)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        typed_lock_maps_aligned(&pre, &lctx),
        typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
        post == (KernelK { pcid_needflush: post.pcid_needflush, ..pre }),
        post.pcid_needflush.inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view() == (PcidNeedFlush { needflush: true, ..pre.pcid_needflush.spec_index(cpu_id, pcid).view() }),
        post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == pre.pcid_needflush.spec_index(cpu_id, pcid).locking_thread(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_ghost(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_rodata() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_rodata(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view().index() == pre.pcid_needflush.spec_index(cpu_id, pcid).view().index(),
        post.pcid_needflush.spec_index(cpu_id, pcid).is_init(),
        post.pcid_needflush.spec_index(cpu_id, pcid).being_killed() == pre.pcid_needflush.spec_index(cpu_id, pcid).being_killed(),
        post.pcid_needflush.entries_unchanged_except(&pre.pcid_needflush, cpu_id, pcid),
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(pcid_needflush_wf); reveal(cpu_hw_cr3_pcid_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
}
} // verus!

// ---- locker_unlocker_endpoint.rs ----
verus! {
impl KernelK {
    pub fn wlock_endpoint(&mut self, edp_ptr: RwLockEndpointPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).edp_mp.dom().contains(edp_ptr),
            !old(lctx).endpoint_lock_map().dom().contains(edp_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let processes = old(lctx).process_lock_map().dom();
                &&& !cpus.is_empty()
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    })
                &&& processes.len() <= 1
                &&& forall|cpu_id: CpuId|
                    #![trigger old(lctx).cpu_lock_map().dom().contains(cpu_id)]
                    cpus.contains(cpu_id) ==> {
                        let cpu = old(self).cpu_arr.spec_index(cpu_id).view().view();
                        let current_thrd_ptr = cpu.current_thread()->Some_0;
                        let threads = old(lctx).thread_lock_map().dom();
                        &&& cpu.current_thread() is Some
                        &&& old(self).thrd_mp.dom().contains(current_thrd_ptr)
                        &&& old(self).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
                        &&& {
                            ||| {
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom().is_empty()
                                &&& old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr]
                                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                                &&& old(lctx).scheduler_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_set_lock_map().dom().is_empty()
                                &&& old(lctx).pagetable_lock_map().dom().is_empty()
                                &&& old(lctx).iommu_table_lock_map().dom().is_empty()
                                &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_1g_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_1g_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
                            }
                            ||| {
                                &&& cpu.current_process() is Some
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom() =~= set![cpu.owning_container()]
                                &&& old(lctx).process_lock_map().dom() =~= set![cpu.current_process()->Some_0]
                                &&& old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr]
                                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                                &&& old(lctx).scheduler_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_set_lock_map().dom().is_empty()
                                &&& old(lctx).pagetable_lock_map().dom().is_empty()
                                &&& old(lctx).iommu_table_lock_map().dom().is_empty()
                                &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_1g_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_1g_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
                            }
                            ||| {
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom().is_empty()
                                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                                &&& old(lctx).scheduler_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_set_lock_map().dom().is_empty()
                                &&& old(lctx).pagetable_lock_map().dom().is_empty()
                                &&& old(lctx).iommu_table_lock_map().dom().is_empty()
                                &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_quota_1g_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_cache_1g_lock_map().dom().is_empty()
                                &&& old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
                                &&& threads.contains(current_thrd_ptr)
                                &&& threads.len() == 2
                                &&& forall|peer_thrd_ptr: RwLockThreadPtr|
                                    #![trigger old(lctx).thread_lock_map().dom().contains(peer_thrd_ptr)]
                                    threads.contains(peer_thrd_ptr) && peer_thrd_ptr != current_thrd_ptr ==> old(self).thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT
                            }
                        }
                    }
            } || {
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                killer_held_context(*old(self), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
            } || killed_thread_reclaim_lock_context(*old(self), *old(lctx)) || held_waiting_victim_free_lock_context(*old(self), *old(lctx))),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { edp_mp: final(self).edp_mp, ..*old(self) }),
            final(self).edp_mp.unchanged_except(&old(self).edp_mp, edp_ptr),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).edp_mp.spec_index(edp_ptr), final(self).edp_mp.spec_index(edp_ptr), old(self).edp_mp.lock_id_by_key(edp_ptr), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr), TypedHeldLock { lock_id: final(self).edp_mp.lock_id_by_key(edp_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            endpoint_objects_wf_implies_map_perms_wf(old(self).edp_mp);
            endpoint_objects_wf_at(old(self).edp_mp, edp_ptr);
            assert(old(lctx).lock_id_acyclic(old(self).edp_mp.lock_id_by_key(edp_ptr))) by {
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                old(self).edp_mp.perms_wf_implies_lock_id_by_key_at(edp_ptr);
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                if killer_held_context(*old(self), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
                    || killed_thread_reclaim_lock_context(*old(self), *old(lctx)) || held_waiting_victim_free_lock_context(*old(self), *old(lctx)) {
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, old(lctx).cpu_id());
                }
            };
            assert(!old(self).edp_mp.spec_index(edp_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).edp_mp.spec_index(edp_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).endpoint_lock_map().dom().contains(edp_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        assert(wlock_requires(self.edp_mp.spec_index(edp_ptr), &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
        let ret = self.edp_mp.wlock(edp_ptr, Tracked(&mut *lctx), Ghost(KernelObjId::Endpoint(edp_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            endpoint_lock_op_eof(*old(self), *self, edp_ptr);
        }
        ret
    }

    pub fn wunlock_endpoint(&mut self, edp_ptr: RwLockEndpointPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { edp_mp: final(self).edp_mp, ..*old(self) }),
            final(self).edp_mp.unchanged_except(&old(self).edp_mp, edp_ptr),
            final(self).edp_mp.lock_id_by_key(edp_ptr) == old(self).edp_mp.lock_id_by_key(edp_ptr),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            wunlock_ensures(old(self).edp_mp.spec_index(edp_ptr), final(self).edp_mp.spec_index(edp_ptr)),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr)),
    {
        proof {
            assert(old(self).edp_mp.perms_wf() && old(self).edp_mp.spec_index(edp_ptr).inv()) by { endpoint_objects_wf_implies_map_perms_wf(old(self).edp_mp); endpoint_objects_wf_at(old(self).edp_mp, edp_ptr); };
            assert(old(lctx).lock_entry_contains(old(self).edp_mp.lock_id_by_key(edp_ptr), KernelObjId::Endpoint(edp_ptr))) by {
                old(self).edp_mp.typed_lock_map_aligned_write_at(old(lctx).endpoint_lock_map(), old(lctx).thread_id(), edp_ptr);
            };
        }
        assert(self.edp_mp.spec_index(edp_ptr).wlocked_by(&*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
        self.edp_mp.wunlock(edp_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Endpoint(edp_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            endpoint_lock_op_eof(*old(self), *self, edp_ptr);
        }
    }
}
} // verus!

// ---- locker_unlocker_endpoint_eof.rs ----
verus! {
/// Closes `inv()` after an endpoint write lock or unlock: only the target entry's lock state moved.
pub(super) proof fn endpoint_lock_op_eof(pre: KernelK, post: KernelK, edp_ptr: RwLockEndpointPtr)
    requires
        pre.inv(),
        pre.edp_mp.dom().contains(edp_ptr),
        post == (KernelK { edp_mp: post.edp_mp, ..pre }),
        post.edp_mp.perms_wf(),
        post.edp_mp.unchanged_except(&pre.edp_mp, edp_ptr),
        post.edp_mp.spec_index(edp_ptr).inv(),
        post.edp_mp.spec_index(edp_ptr).view() == pre.edp_mp.spec_index(edp_ptr).view(),
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { lock_op_implies_endpoint_objects_wf_preserved_forall(); };
    assert(post.memory_management_inv()) by { endpoint_invariant_fields_unchanged_implies_endpoint_pages_wf_preserved_forall(); };
    assert(post.process_management_inv()) by {
        endpoint_invariant_fields_unchanged_implies_container_endpoint_wf_preserved_forall();
        thread_endpoint_descriptors_wf_preserved_for_endpoint_fields();
        endpoint_invariant_fields_unchanged_implies_thread_endpoint_queue_wf_preserved_forall();
        container_thread_endpoint_wf_preserved_for_endpoint_fields();
    };
}
} // verus!
