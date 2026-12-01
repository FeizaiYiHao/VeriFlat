#[cfg(verus_keep_ghost)]
use super::locker_unlocker_page_eof::{page_lock_op_eof};
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;

verus! {
impl KernelK {
    pub fn wlock_page(&mut self, pg_idx: PageIndex, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_PAGES, pg_idx),
            old(lctx).kernel_view_locking_state() is Acquire,
            {
                let major = old(self).pg_arr.lock_id_by_index(pg_idx).major;
                &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
                &&& forall|held_flag: (RwLockCpuOfflineFlagsPtr, CpuId)| #![trigger old(lctx).cpu_offline_flag_lock_map().dom().contains(held_flag)]
                    old(lctx).cpu_offline_flag_lock_map().dom().contains(held_flag) ==> {
                        let flag_container = old(self).cpu_offline_mp.spec_index(held_flag.0).owning_container.view();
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
                &&& major < PAGETABLE_PAGE_MAJOR ==> {
                    &&& old(lctx).pagetable_lock_map().dom().is_empty()
                    &&& old(lctx).iommu_table_lock_map().dom().is_empty()
                    &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
                    &&& forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread) ==> {
                        let state = old(self).thrd_mp.spec_index(held_thread).view().state;
                        !(state.is_endpoint_waiting() || state.is_reply_waiting() || state is IPC_TRANSIT || state is ZOMBIE)
                    }
                }
                &&& major < THREAD_SCHEDULED_LOCK_MAJOR ==> forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
                    ==> old(self).thrd_mp.spec_index(held_thread).being_killed() || !(old(self).thrd_mp.spec_index(held_thread).view().state is SCHEDULED)
            },
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id()),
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
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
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
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            page_lock_op_eof(*old(self), *self, pg_idx);
            assert(self.pg_arr.inv() && self.pg_arr.spec_index(pg_idx).view().view().addr == page_index2page_ptr(pg_idx)) by { page_array_wf_implies_page_array_inv(self.pg_arr); page_array_wf_at(self.pg_arr, pg_idx); };
        }
        proof {
            assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
                kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
                reveal(other_threads_holdings_kept);
            };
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
            lock_perm.view().lock_id() == old(self).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            old(self).pg_arr.spec_index(pg_idx).view().wlocked_by_thread(old(lctx).thread_id()),
            other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id()),
            // ---- Kernel-wide invariant re-established ----
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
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
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            page_lock_op_eof(*old(self), *self, pg_idx);
        }
        proof {
            assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
                kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
                reveal(other_threads_holdings_kept);
            };
        }
    }
}
} // verus!
