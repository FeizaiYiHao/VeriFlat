// Module group: `locker_unlocker_cpu_set_eof`, `locker_unlocker_pcid_needflush`, `locker_unlocker_cpu_offline_flag`, `locker_unlocker_cpu_offline_flag_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::locker_unlocker_pcid_eof::{wlock_pcid_needflush_eof, wunlock_pcid_needflush_eof, mark_pcid_needflush_eof};
use vstd::assert_seqs_equal;

// ---- locker_unlocker_cpu_set_eof.rs ----
verus! {
/// Closes `inv()` after a cpu-set write lock or unlock: only the target entry's lock state moved.
pub(super) proof fn cpu_set_lock_op_eof(pre: KernelK, post: KernelK, cpu_set_ptr: RwLockCpuSetPtr)
    requires
        pre.inv(),
        pre.cpu_set_mp.dom().contains(cpu_set_ptr),
        post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..pre }),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.unchanged_except(&pre.cpu_set_mp, cpu_set_ptr),
        post.cpu_set_mp.spec_index(cpu_set_ptr).inv(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view() == pre.cpu_set_mp.spec_index(cpu_set_ptr).view(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view_rodata() == pre.cpu_set_mp.spec_index(cpu_set_ptr).view_rodata(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view_ghost() == pre.cpu_set_mp.spec_index(cpu_set_ptr).view_ghost(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() == pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
        !pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() || post.cpu_set_mp.spec_index(cpu_set_ptr) == pre.cpu_set_mp.spec_index(cpu_set_ptr),
    ensures
        post.inv(),
        forall|c: RwLockContainerPtr| #![trigger post.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set)]
            pre.ctn_mp.dom().contains(c) && pre.ctn_mp.spec_index(c).view_rodata().view().cpu_set != cpu_set_ptr
                ==> post.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set) == pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().cpu_set),
{
    assert(cpu_set_objects_wf(post.cpu_set_mp)) by { reveal(cpu_set_objects_wf); };
    assert(post.memory_management_inv()) by { cpu_set_pages_wf_preserved_for_page_state_eq(pre.cpu_set_mp, post.cpu_set_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_invariant_fields_unchanged(pre.cpu_set_mp, post.cpu_set_mp)) by { cpu_set_lock_op_implies_cpu_set_invariant_fields_unchanged(pre.cpu_set_mp, post.cpu_set_mp, cpu_set_ptr); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(post.process_management_inv()) by { reveal(container_cpu_wf); reveal(container_cpu_set_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); };
    reveal(container_cpu_set_wf);
}

/// Closes `inv()` after `wlock_cpu_set_and_mark_kill`: the cpu set of the marked container `ctn_ptr`, which owns no
/// process or thread, is write-locked by the thread that write-holds the killer's process and marked for that killer.
pub(super) proof fn mark_kill_cpu_set_eof(pre: KernelK, post: KernelK, pre_lctx: LocalContext, ctn_ptr: RwLockContainerPtr, cpu_set_ptr: RwLockCpuSetPtr, killer_info: KillerInfo)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set == cpu_set_ptr,
        pre.ctn_mp.spec_index(ctn_ptr).killer_info() == Some(killer_info),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().is_empty(),
        typed_lock_map_contains_mode(pre_lctx.process_lock_map(), killer_info.prc_ptr, TypedLockMode::Write),
        typed_lock_maps_aligned(&pre, &pre_lctx),
        post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..pre }),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.unchanged_except(&pre.cpu_set_mp, cpu_set_ptr),
        post.cpu_set_mp.spec_index(cpu_set_ptr).inv(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view() == pre.cpu_set_mp.spec_index(cpu_set_ptr).view(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view_rodata() == pre.cpu_set_mp.spec_index(cpu_set_ptr).view_rodata(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).view_ghost() == pre.cpu_set_mp.spec_index(cpu_set_ptr).view_ghost(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).killer_info() == Some(killer_info),
        post.cpu_set_mp.spec_index(cpu_set_ptr).wlocked_by_thread(pre_lctx.thread_id()),
    ensures
        post.inv(),
{
    assert(cpu_set_objects_wf(post.cpu_set_mp)) by { reveal(cpu_set_objects_wf); };
    assert(post.memory_management_inv()) by { cpu_set_pages_wf_preserved_for_page_state_eq(pre.cpu_set_mp, post.cpu_set_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_invariant_fields_unchanged(pre.cpu_set_mp, post.cpu_set_mp)) by { cpu_set_lock_op_implies_cpu_set_invariant_fields_unchanged(pre.cpu_set_mp, post.cpu_set_mp, cpu_set_ptr); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by {
        container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr); pre.prc_mp.typed_lock_map_aligned_write_at(pre_lctx.process_lock_map(), pre_lctx.thread_id(), killer_info.prc_ptr);
        reveal(cpu_set_kill_mark_wf);
    };
    assert(post.process_management_inv()) by { reveal(container_cpu_wf); reveal(container_cpu_set_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); };
}

/// Relocking one cpu set back to its original lock mode keeps every container field, quota, and cpu-set lock mode.
pub proof fn container_nonlock_fields_and_quotas_unchanged_for_cpu_set_relock(pre: &KernelK, post: &KernelK, cpu_set_ptr: RwLockCpuSetPtr)
    requires
        container_cpu_set_wf(pre.ctn_mp, pre.cpu_set_mp),
        *post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..*pre }),
        post.cpu_set_mp.unchanged_except(&pre.cpu_set_mp, cpu_set_ptr),
        post.cpu_set_mp.spec_index(cpu_set_ptr).lock_state_u() == pre.cpu_set_mp.spec_index(cpu_set_ptr).lock_state_u(),
        post.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() == pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
    ensures kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
{ reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_cpu_set_wf); }
} // verus!

// ---- locker_unlocker_pcid_needflush.rs ----
verus! {
impl KernelK {
    pub fn wlock_pcid_needflush(&mut self, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            index_valid(NUM_CPUS, old(lctx).cpu_id()),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            lock_ensures(old(lctx), final(lctx), old(self).pcid_needflush.lock_id_by_index(cpu_id, pcid), KernelObjId::PcidNeedFlush(cpu_id, pcid)),
            final(self).pcid_needflush.inv(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).wlocked_by(final(lctx)),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).inv(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view().index() == (cpu_id, pcid),
            final(self).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == Some(final(lctx).cpu_id()),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret.view().token() }),
            ret.view().state() is WriteLock,
            ret.view().thread_id() == final(lctx).thread_id(),
            ret.view().lock_id() == final(self).pcid_needflush.lock_id_by_index(cpu_id, pcid),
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
        }) by {
            pcid_needflush_wf_implies_array_inv(self.pcid_needflush);
            pcid_needflush_wf_at(self.pcid_needflush, cpu_id, pcid);
            if self.pcid_needflush.spec_index(cpu_id, pcid).locked_by_thread(lctx.thread_id()) {
                assert(lctx.pcid_needflush_lock_map().dom().contains((cpu_id, pcid))) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            }
        };
        assert(typed_lock_map_2d_ids_lt(old(lctx).pcid_counter_lock_map(), old(self).pcid_needflush.lock_id_by_index(cpu_id, pcid))) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); };
        assert(old(lctx).lock_id_acyclic(old(self).pcid_needflush.lock_id_by_index(cpu_id, pcid))) by {
            reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned); reveal(UnLockedMap::typed_shard_lock_map_aligned);
            reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
        };
        let ret = self.pcid_needflush.wlock(cpu_id, pcid, Tracked(&mut *lctx), Ghost(KernelObjId::PcidNeedFlush(cpu_id, pcid)));
        self.pcid_needflush.set_ghost(cpu_id, pcid, Ghost(Some(lctx.cpu_id())), Tracked(&*lctx), Tracked(ret.borrow()));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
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
            lp.view().token() == old(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
            old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
                || old(self).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pcid),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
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
        self.pcid_needflush.wunlock(cpu_id, pcid, Tracked(&mut *lctx), lp, Ghost(KernelObjId::PcidNeedFlush(cpu_id, pcid)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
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
            lp.view().token() == self.pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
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
            lp.view().token() == old(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
        ensures
            final(self).inv(),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), lctx),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view() == (PcidNeedFlush { needflush: true, ..old(self).pcid_needflush.spec_index(cpu_id, pcid).view() }),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == old(self).pcid_needflush.spec_index(cpu_id, pcid).locking_thread(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == old(self).pcid_needflush.spec_index(cpu_id, pcid).view_ghost(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).view_rodata() == old(self).pcid_needflush.spec_index(cpu_id, pcid).view_rodata(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).is_init(),
            final(self).pcid_needflush.spec_index(cpu_id, pcid).being_killed() == old(self).pcid_needflush.spec_index(cpu_id, pcid).being_killed(),
            final(self).pcid_needflush.entries_unchanged_except(&old(self).pcid_needflush, cpu_id, pcid),
            *final(self) == (KernelK { pcid_needflush: final(self).pcid_needflush, ..*old(self) }),
    {
        assert(self.pcid_needflush.inv() && self.pcid_needflush.spec_index(cpu_id, pcid).is_init()) by { pcid_needflush_wf_implies_array_inv(self.pcid_needflush); pcid_needflush_wf_at(self.pcid_needflush, cpu_id, pcid); };
        let entry = self.pcid_needflush.borrow_mut_typed(cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(lctx), lp);
        entry.set(true);
        proof {
            assert(typed_lock_maps_aligned(self, lctx)) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            mark_pcid_needflush_eof(*old(self), *self, *lctx, cpu_id, pcid);
        }
    }
}
}

// ---- locker_unlocker_cpu_offline_flag.rs ----
verus! {

impl KernelK {
    pub fn wlock_cpu_offline_flag(&mut self, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).cpu_offline_mp.dom().contains(flags_ptr),
            index_valid(NUM_CPUS, cpu_id),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(self), old(lctx)),
            // An ordinary caller holds only non-Off cpus and containers no deeper than the table and, when the table is its own
            // running cpu's, that cpu's process and thread. A killer of a deeper table holds its own cpu, Idle cpus no deeper
            // than the table, its process, thread, and container, objects it marked, and flags below this one.
            ({
                let depth = old(self).cpu_offline_mp.spec_index(flags_ptr).ctn_depth.view();
                let cpu_i = old(lctx).cpu_id();
                let cpu = old(self).cpu_arr.spec_index(cpu_i).view().view().view();
                ||| {
                    &&& old(lctx).cpu_offline_flag_lock_map().dom().is_empty()
                    &&& forall|i: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(i)] old(lctx).cpu_lock_map().dom().contains(i) ==> !(old(self).cpu_arr.spec_index(i).view().view().view().state is Off)
                    &&& forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p)
                        ==> index_valid(NUM_CPUS, cpu_i) && old(lctx).cpu_lock_map().dom().contains(cpu_i) && cpu.state is Running && cpu.current_prc == Some(p) && flags_ptr == cpu_offline_flags_ptr(cpu.owning_ctn)
                    &&& forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t)
                        ==> index_valid(NUM_CPUS, cpu_i) && old(lctx).cpu_lock_map().dom().contains(cpu_i) && cpu.state is Running && cpu.current_thrd == Some(t) && flags_ptr == cpu_offline_flags_ptr(cpu.owning_ctn)
                    &&& old(lctx).cpu_set_lock_map().dom().is_empty()
                    &&& old(lctx).page_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty()
                    &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                    &&& old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).pagetable_lock_map().dom().is_empty()
                    &&& old(lctx).iommu_table_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty()
                    &&& old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g)
                    &&& forall|i: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(i)] old(lctx).cpu_lock_map().dom().contains(i) ==> old(self).cpu_arr.spec_index(i).view().view().view().ctn_depth <= depth
                    &&& forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> old(self).ctn_mp.spec_index(c).view_rodata().view().depth <= depth
                }
                ||| {
                    &&& index_valid(NUM_CPUS, cpu_i)
                    &&& old(lctx).cpu_lock_map().dom().contains(cpu_i)
                    &&& forall|i: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(i)] old(lctx).cpu_lock_map().dom().contains(i) && i != cpu_i
                        ==> old(self).cpu_arr.spec_index(i).view().view().view().state is Idle && old(self).cpu_arr.spec_index(i).view().view().view().ctn_depth <= depth
                    &&& cpu.state is Running
                    &&& cpu.ctn_depth < depth
                    &&& forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) && cpu.current_prc != Some(p) ==> old(self).prc_mp.spec_index(p).being_killed()
                    &&& forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) && cpu.current_thrd != Some(t) ==> old(self).thrd_mp.spec_index(t).being_killed()
                    &&& forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && c != cpu.owning_ctn ==> old(self).ctn_mp.spec_index(c).being_killed()
                    &&& forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s) ==> old(self).cpu_set_mp.spec_index(s).being_killed()
                    &&& typed_lock_map_2d_ids_lt(old(lctx).cpu_offline_flag_lock_map(), old(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id))
                    &&& old(lctx).page_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty()
                    &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                    &&& old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).pagetable_lock_map().dom().is_empty()
                    &&& old(lctx).iommu_table_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty()
                    &&& old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g)
                }
            }),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { cpu_offline_mp: final(self).cpu_offline_mp, ..*old(self) }),
            final(self).cpu_offline_mp.unchanged_except(&old(self).cpu_offline_mp, flags_ptr),
            final(self).cpu_offline_mp.perms_wf(),
            final(self).cpu_offline_mp.spec_index(flags_ptr).inv(),
            final(self).cpu_offline_mp.spec_index(flags_ptr).owning_ctn == old(self).cpu_offline_mp.spec_index(flags_ptr).owning_ctn,
            final(self).cpu_offline_mp.spec_index(flags_ptr).ctn_depth == old(self).cpu_offline_mp.spec_index(flags_ptr).ctn_depth,
            final(self).cpu_offline_mp.spec_index(flags_ptr).flags.unchanged_except(&old(self).cpu_offline_mp.spec_index(flags_ptr).flags, cpu_id),
            final(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id) == old(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id),
            final(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().ctn_depth == old(self).cpu_offline_mp.spec_index(flags_ptr).ctn_depth,
            cpu_offline_requests_of(final(self).cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(old(self).cpu_offline_mp.spec_index(flags_ptr)),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view(), final(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view(),
                old(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::CpuOfflineFlag(flags_ptr, cpu_id), TypedHeldLock { lock_id: final(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
    {
        proof {
            cpu_offline_flags_wf_implies_perms_wf(old(self).cpu_offline_mp, old(self).cpu_arr); cpu_offline_flags_wf_at(old(self).cpu_offline_mp, old(self).cpu_arr, flags_ptr);
            assert(old(lctx).lock_id_acyclic(old(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id))) by {
                let cpu_i = old(lctx).cpu_id();
                let cpu = old(self).cpu_arr.spec_index(cpu_i).view().view().view();
                thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, cpu_i); process_cpu_wf_at(old(self).prc_mp, old(self).cpu_arr, cpu_i);
                container_cpu_wf_cpu_at(old(self).ctn_mp, old(self).cpu_set_mp, old(self).cpu_arr, cpu_i);
                if index_valid(NUM_CPUS, cpu_i) && cpu.state is Running {
                    process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, cpu.current_thrd->Some_0);
                    process_thread_wf_ctn_depth_at(old(self).ctn_mp, old(self).prc_mp, old(self).thrd_mp, old(self).thrd_mp.spec_index(cpu.current_thrd->Some_0).view().owning_prc, cpu.current_thrd->Some_0);
                    container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, cpu.current_prc->Some_0);
                }
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned);
                reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
            };
            assert(!old(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().locked_by_thread(old(lctx).thread_id())) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
        }
        let ret = self.cpu_offline_mp.wlock_flag(flags_ptr, cpu_id, Tracked(&mut *lctx));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(cpu_offline_requests_of(self.cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(old(self).cpu_offline_mp.spec_index(flags_ptr))) by {
                reveal(cpu_offline_requests_of);
                assert_seqs_equal!(cpu_offline_requests_of(self.cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(old(self).cpu_offline_mp.spec_index(flags_ptr)));
            };
            cpu_offline_flag_lock_op_eof(*old(self), *self, flags_ptr, cpu_id);
        }
        ret
    }

    pub fn wunlock_cpu_offline_flag(&mut self, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).cpu_offline_mp.dom().contains(flags_ptr),
            index_valid(NUM_CPUS, cpu_id),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).cpu_offline_flag_lock_map(), (flags_ptr, cpu_id), TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { cpu_offline_mp: final(self).cpu_offline_mp, ..*old(self) }),
            final(self).cpu_offline_mp.unchanged_except(&old(self).cpu_offline_mp, flags_ptr),
            final(self).cpu_offline_mp.perms_wf(),
            final(self).cpu_offline_mp.spec_index(flags_ptr).inv(),
            final(self).cpu_offline_mp.spec_index(flags_ptr).owning_ctn == old(self).cpu_offline_mp.spec_index(flags_ptr).owning_ctn,
            final(self).cpu_offline_mp.spec_index(flags_ptr).ctn_depth == old(self).cpu_offline_mp.spec_index(flags_ptr).ctn_depth,
            final(self).cpu_offline_mp.spec_index(flags_ptr).flags.unchanged_except(&old(self).cpu_offline_mp.spec_index(flags_ptr).flags, cpu_id),
            cpu_offline_requests_of(final(self).cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(old(self).cpu_offline_mp.spec_index(flags_ptr)),
            wunlock_ensures(old(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view(), final(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view()),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::CpuOfflineFlag(flags_ptr, cpu_id), old(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id)),
    {
        proof {
            cpu_offline_flags_wf_implies_perms_wf(old(self).cpu_offline_mp, old(self).cpu_arr); cpu_offline_flags_wf_at(old(self).cpu_offline_mp, old(self).cpu_arr, flags_ptr);
            assert(old(lctx).lock_entry_contains(old(self).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id), KernelObjId::CpuOfflineFlag(flags_ptr, cpu_id))) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
            assert(old(self).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().wlocked_by(old(lctx))) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
        }
        self.cpu_offline_mp.wunlock_flag(flags_ptr, cpu_id, Tracked(&mut *lctx), lock_perm);
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(cpu_offline_requests_of(self.cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(old(self).cpu_offline_mp.spec_index(flags_ptr))) by {
                reveal(cpu_offline_requests_of);
                assert_seqs_equal!(cpu_offline_requests_of(self.cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(old(self).cpu_offline_mp.spec_index(flags_ptr)));
            };
            cpu_offline_flag_lock_op_eof(*old(self), *self, flags_ptr, cpu_id);
        }
    }
}
}

// ---- locker_unlocker_cpu_offline_flag_eof.rs ----
verus! {
/// Closes `inv()` after a cpu-offline-flag write lock or unlock: only the flag's lock state moved.
pub(super) proof fn cpu_offline_flag_lock_op_eof(pre: KernelK, post: KernelK, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId)
    requires
        pre.inv(),
        pre.cpu_offline_mp.dom().contains(flags_ptr),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_offline_mp: post.cpu_offline_mp, ..pre }),
        post.cpu_offline_mp.perms_wf(),
        post.cpu_offline_mp.unchanged_except(&pre.cpu_offline_mp, flags_ptr),
        post.cpu_offline_mp.spec_index(flags_ptr).inv(),
        post.cpu_offline_mp.spec_index(flags_ptr).owning_ctn == pre.cpu_offline_mp.spec_index(flags_ptr).owning_ctn,
        post.cpu_offline_mp.spec_index(flags_ptr).ctn_depth == pre.cpu_offline_mp.spec_index(flags_ptr).ctn_depth,
        post.cpu_offline_mp.spec_index(flags_ptr).flags.unchanged_except(&pre.cpu_offline_mp.spec_index(flags_ptr).flags, cpu_id),
        post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().inv(),
        post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view() == pre.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view(),
        cpu_offline_requests_of(post.cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(flags_ptr)),
    ensures
        post.inv(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    assert(cpu_offline_flags_invariant_fields_unchanged(pre.cpu_offline_mp, post.cpu_offline_mp)) by {
        cpu_offline_flags_lock_op_implies_cpu_offline_flags_invariant_fields_unchanged(pre.cpu_offline_mp, post.cpu_offline_mp, flags_ptr, cpu_id);
    };
    cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view());
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
    assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_cpu_offline_flags_wf); };
}
} // verus!
