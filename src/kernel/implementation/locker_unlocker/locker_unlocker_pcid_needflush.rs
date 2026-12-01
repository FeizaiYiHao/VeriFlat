#[cfg(verus_keep_ghost)]
use super::locker_unlocker_pcid_eof::{wlock_pcid_needflush_eof, wunlock_pcid_needflush_eof, mark_pcid_needflush_eof};
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;

verus! {
impl KernelK {
    pub fn wlock_pcid_needflush(&mut self, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            index_valid(NUM_CPUS, old(lctx).cpu_id()),
            old(lctx).kernel_view_locking_state() is Acquire,
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id()),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            lock_ensures(old(lctx), final(lctx), old(self).pcid_needflush.lock_id_by_index(cpu_id, pcid), KernelObjId::PcidNeedFlush(cpu_id, pcid)),
            final(self).pcid_needflush.inv(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).wlocked_by(final(lctx)),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).inv(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view().index() == (cpu_id, pcid),
            final(self).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == Some(final(lctx).cpu_id()),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == (RwLockState::Write { thread_id: final(lctx).thread_id(), lock_id: ret.view().lock_id() }),
            ret.view().state() is WriteLock,
            ret.view().thread_id() == final(lctx).thread_id(),
            ret.view().ordering_lock_id() == final(self).pcid_needflush.lock_id_by_index(cpu_id, pcid),
            forall|c: CpuId, p: Pcid| #![trigger final(self).pcid_needflush.spec_index(c, p)] #![trigger old(self).pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> {
                &&& final(self).pcid_needflush.spec_index(c, p).view() == old(self).pcid_needflush.spec_index(c, p).view()
                &&& ((c != cpu_id || p != pcid) ==> final(self).pcid_needflush.spec_index(c, p) == old(self).pcid_needflush.spec_index(c, p))
            },
            *final(self) == (KernelK { pcid_needflush: final(self).pcid_needflush, ..*old(self) }),
    {
        assert({
            &&& self.pcid_needflush.inv()
            &&& self.pcid_needflush.spec_index(cpu_id, pcid).inv()
            &&& self.pcid_needflush.spec_index(cpu_id, pcid).view().index() == (cpu_id, pcid)
            &&& !self.pcid_needflush.spec_index(cpu_id, pcid).locked_by_thread(lctx.thread_id())
            &&& wlock_requires(self.pcid_needflush.spec_index(cpu_id, pcid), &*lctx)
        }) by { pcid_needflush_wf_implies_array_inv(self.pcid_needflush); pcid_needflush_wf_at(self.pcid_needflush, cpu_id, pcid); reveal(LockedArray2D::typed_lock_map_aligned); };
        assert(old(lctx).lock_id_acyclic(old(self).pcid_needflush.lock_id_by_index(cpu_id, pcid))) by {
            reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned); reveal(UnLockedMap::typed_shard_lock_map_aligned);
            reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
        };
        let ret = self.pcid_needflush.wlock(cpu_id, pcid, Tracked(&mut *lctx), Ghost(KernelObjId::PcidNeedFlush(cpu_id, pcid)));
        assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
            reveal(other_threads_holdings_kept);
        };
        self.pcid_needflush.set_ghost(cpu_id, pcid, Ghost(Some(lctx.cpu_id())), Tracked(&*lctx), Tracked(ret.borrow()));
        assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
            reveal(other_threads_holdings_kept);
        };
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            wlock_pcid_needflush_eof(*old(self), *self, cpu_id, pcid, lctx.cpu_id());
        }
        ret
    }

    pub fn wunlock_pcid_needflush(&mut self, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            typed_lock_maps_aligned(old(self), old(lctx)),
            typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
            lp.view().state() is WriteLock,
            lp.view().thread_id() == old(lctx).thread_id(),
            lp.view().lock_id() == old(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
            old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
                || old(self).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pcid),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id()),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidNeedFlush(cpu_id, pcid), old(self).pcid_needflush.lock_id_by_index(cpu_id, pcid)),
            !final(self).pcid_needflush.spec_index(cpu_id, pcid).locked(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost() is None,
            forall|c: CpuId, p: Pcid| #![trigger final(self).pcid_needflush.spec_index(c, p)] #![trigger old(self).pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> {
                &&& final(self).pcid_needflush.spec_index(c, p).view() == old(self).pcid_needflush.spec_index(c, p).view()
                &&& ((c != cpu_id || p != pcid) ==> final(self).pcid_needflush.spec_index(c, p) == old(self).pcid_needflush.spec_index(c, p))
            },
            *final(self) == (KernelK { pcid_needflush: final(self).pcid_needflush, ..*old(self) }),
    {
        assert(self.pcid_needflush.inv() && self.pcid_needflush.spec_index(cpu_id, pcid).inv()) by { pcid_needflush_wf_implies_array_inv(self.pcid_needflush); pcid_needflush_wf_at(self.pcid_needflush, cpu_id, pcid); };
        assert(self.pcid_needflush.spec_index(cpu_id, pcid).wlocked_by(&*lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
        assert(lctx.lock_entry_contains(self.pcid_needflush.lock_id_by_index(cpu_id, pcid), KernelObjId::PcidNeedFlush(cpu_id, pcid))) by { reveal(LockedArray2D::typed_lock_map_aligned); };
        self.pcid_needflush.set_ghost(cpu_id, pcid, Ghost(None), Tracked(&*lctx), Tracked(lp.borrow()));
        assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
            reveal(other_threads_holdings_kept);
        };
        self.pcid_needflush.wunlock(cpu_id, pcid, Tracked(&mut *lctx), lp, Ghost(KernelObjId::PcidNeedFlush(cpu_id, pcid)));
        assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
            reveal(other_threads_holdings_kept);
        };
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            wunlock_pcid_needflush_eof(*old(self), *self, cpu_id, pcid);
        }
    }

    /// Reads the needflush bit of an entry this thread write-holds.
    pub fn read_pcid_needflush(&self, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>) -> (ret: bool)
        requires
            self.inv(),
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            typed_lock_maps_aligned(self, lctx),
            typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
            lp.view().state() is WriteLock,
            lp.view().thread_id() == lctx.thread_id(),
            lp.view().lock_id() == self.pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
        ensures ret == self.pcid_needflush.spec_index(cpu_id, pcid).view().needflush,
    {
        assert(self.pcid_needflush.inv() && self.pcid_needflush.spec_index(cpu_id, pcid).is_init()) by { pcid_needflush_wf_implies_array_inv(self.pcid_needflush); pcid_needflush_wf_at(self.pcid_needflush, cpu_id, pcid); };
        self.pcid_needflush.borrow_typed(cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(lctx), lp).needflush
    }

    /// Mark an entry conservatively while retaining its write lock. Marking
    /// permits stale translations only when this PCID is inactive.
    pub fn mark_pcid_needflush(&mut self, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            typed_lock_maps_aligned(old(self), lctx),
            typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
            lp.view().state() is WriteLock,
            lp.view().thread_id() == lctx.thread_id(),
            lp.view().lock_id() == old(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
        ensures
            other_threads_holdings_kept(*old(self), *final(self), lctx.thread_id()),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), lctx),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view() == (PcidNeedFlush { needflush: true, ..old(self).pcid_needflush.spec_index(cpu_id, pcid).view() }),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == old(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == old(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_rodata() == old(self).pcid_needflush.spec_index(cpu_id, pcid).view_rodata(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).is_init(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).being_killed() == old(self).pcid_needflush.spec_index(cpu_id, pcid).being_killed(),
            forall|c: CpuId, p: Pcid| #![trigger final(self).pcid_needflush.spec_index(c, p)] #![trigger old(self).pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
                ==> final(self).pcid_needflush.spec_index(c, p) == old(self).pcid_needflush.spec_index(c, p),
            *final(self) == (KernelK { pcid_needflush: final(self).pcid_needflush, ..*old(self) }),
    {
        assert(self.pcid_needflush.inv() && self.pcid_needflush.spec_index(cpu_id, pcid).is_init()) by { pcid_needflush_wf_implies_array_inv(self.pcid_needflush); pcid_needflush_wf_at(self.pcid_needflush, cpu_id, pcid); };
        let entry = self.pcid_needflush.borrow_mut_typed(cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(lctx), lp);
        entry.set(true);
        assert(other_threads_holdings_kept(*old(self), *self, lctx.thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), lctx.thread_id());
            reveal(other_threads_holdings_kept);
        };
        proof {
            assert(typed_lock_maps_aligned(self, lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            mark_pcid_needflush_eof(*old(self), *self, *lctx, cpu_id, pcid);
        }
    }
}
}
