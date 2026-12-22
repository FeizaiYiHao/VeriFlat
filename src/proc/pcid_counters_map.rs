use crate::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use vstd::simple_pptr::PPtr;
#[cfg(verus_keep_ghost)]
use super::pcid_counters_map_eof::*;

verus! {
/// Linear ownership of the original page's bytes outside the retyped objects.
/// Only the split of a complete allocator page can mint this permission.
tracked struct PcidBackingPerm {
    pcid_allc_ptr: RwLockPcidAllocatorPtr,
}

/// The table lives in place in its allocator's page. Every cell owns its own token because the
/// other cells can be accessed concurrently. The table has no runtime header or whole-table token.
pub struct PcidCounterCells {
    backing: Tracked<PcidBackingPerm>,
    perms: Tracked<Map<Pcid, PcidCounterPerm>>,
}

impl PcidCounterCells {
    pub closed spec fn view(&self) -> Map<Pcid, PcidCounterPerm> { self.perms.view() }
    pub closed spec fn backing_allocator(&self) -> RwLockPcidAllocatorPtr { self.backing.view().pcid_allc_ptr }
    pub open spec fn addr(&self) -> RwLockPcidCountersPtr { pcid_counters_ptr(self.backing_allocator()) }

    pub open spec fn spec_index(&self, pcid: Pcid) -> LockedArrayElement<PcidCounter, (), (), NO_KILL_STATE>
        recommends pcid_valid(pcid),
    {
        LockedArrayElement { value: self.view().spec_index(pcid).value(), lock_minor: pcid }
    }

    pub open spec fn lock_id_by_index(&self, pcid: Pcid) -> LockId
        recommends pcid_valid(pcid),
    {
        self.spec_index(pcid).lock_id()
    }

    pub open spec fn inv(&self) -> bool {
        &&& page_ptr_2m_valid(self.backing_allocator())
        &&& forall|pcid: Pcid|
            #![trigger self.view().dom().contains(pcid)]
            #![trigger self.spec_index(pcid)]
            {
                &&& self.view().dom().contains(pcid) <==> pcid_valid(pcid)
                &&& pcid_valid(pcid) ==> {
                    &&& self.view().spec_index(pcid).is_init()
                    &&& self.view().spec_index(pcid).addr() == (self.addr() + pcid * PCID_COUNTER_CELL_BYTES) as usize
                    &&& self.spec_index(pcid).view().inv()
                    &&& self.spec_index(pcid).view().view().index.view() == (self.addr(), pcid)
                }
            }
    }
}

/// The map owns each table's independently transferable cell permissions.
pub struct PcidCountersUnLockedMap {
    tables: Tracked<Map<RwLockPcidCountersPtr, PcidCounters>>,
}

impl PcidCountersUnLockedMap {
    pub fn new_empty() -> (ret: Self)
        ensures
            pcid_counters_objects_wf(ret),
            ret.dom().is_empty(),
    {
        let ret = Self { tables: Tracked(Map::tracked_empty()) };
        proof { pcid_counters_map_new_empty_eof(ret); }
        ret
    }

    pub closed spec fn view(&self) -> Map<RwLockPcidCountersPtr, PcidCounters> { self.tables.view() }
    pub open spec fn dom(&self) -> Set<RwLockPcidCountersPtr> { self.view().dom() }
    pub open spec fn spec_index(&self, pcid_counters_table_ptr: RwLockPcidCountersPtr) -> PcidCounters
        recommends self.dom().contains(pcid_counters_table_ptr),
    {
        self.view().spec_index(pcid_counters_table_ptr)
    }

    pub fn insert_with_perm(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, Tracked(table): Tracked<PcidCounters>)
        requires
            pcid_counters_objects_wf(*old(self)),
            !old(self).dom().contains(pcid_counters_table_ptr),
            table.addr() == pcid_counters_table_ptr,
            table.inv(),
            table.nested_locks_free_or_write_held_by(None),
        ensures
            pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom().insert(pcid_counters_table_ptr),
            final(self).dom().contains(pcid_counters_table_ptr),
            final(self).spec_index(pcid_counters_table_ptr) == table,
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                old(self).dom().contains(other) ==> final(self).spec_index(other) == old(self).spec_index(other),
    {
        proof { self.tables.borrow_mut().tracked_insert(pcid_counters_table_ptr, table); pcid_counters_map_insert_eof(*old(self), *self, pcid_counters_table_ptr, self.spec_index(pcid_counters_table_ptr)); }
    }

    pub fn remove_with_perm(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, Tracked(lctx): Tracked<&LocalContext>) -> (ret: Tracked<PcidCounters>)
        requires
            old(self).dom().contains(pcid_counters_table_ptr),
            old(self).spec_index(pcid_counters_table_ptr).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
        ensures
            pcid_counters_objects_wf(*old(self)) ==> pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom().remove(pcid_counters_table_ptr),
            ret.view() == old(self).spec_index(pcid_counters_table_ptr),
            pcid_counters_objects_wf(*old(self)) ==> ret.view().addr() == pcid_counters_table_ptr && ret.view().inv(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                final(self).dom().contains(other) ==> final(self).spec_index(other) == old(self).spec_index(other),
    {
        let tracked table = self.tables.borrow_mut().tracked_remove(pcid_counters_table_ptr);
        proof { pcid_counters_map_remove_eof(*old(self), *self, pcid_counters_table_ptr); }
        Tracked(table)
    }

    pub(crate) fn wlock_counter(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            pcid_counters_objects_wf(*old(self)),
            old(self).dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            wlock_requires(old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(), old(lctx)),
            old(lctx).lock_id_acyclic(pcid_counter_lock_id(pcid)),
        ensures
            pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                final(self).dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).addr() == old(self).spec_index(pcid_counters_table_ptr).addr(),
            final(self).spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).spec_index(pcid_counters_table_ptr).backing_allocator(),
            final(self).spec_index(pcid_counters_table_ptr).owning_ctn == old(self).spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).spec_index(pcid_counters_table_ptr).ctn_depth == old(self).spec_index(pcid_counters_table_ptr).ctn_depth,
            forall|other: Pcid| #![trigger final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(), final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(),
                pcid_counter_lock_id(pcid), final(lctx), ret.view()),
            lock_ensures(old(lctx), final(lctx), pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid)),
    {
        proof { pcid_counters_objects_wf_at(*self, pcid_counters_table_ptr); }
        let addr = pcid_counters_table_ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked mut table = self.tables.borrow_mut().tracked_remove(pcid_counters_table_ptr);
        let tracked mut perm = table.cells.perms.borrow_mut().tracked_remove(pcid);
        let ret = wlock_object_minor(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(&mut perm), Tracked(lctx), Ghost(KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid)));
        proof {
            let updated_perm = perm;
            table.cells.perms.borrow_mut().tracked_insert(pcid, perm);
            assert_maps_equal!(table.cells.view(), old(self).spec_index(pcid_counters_table_ptr).cells.view().insert(pcid, updated_perm));
            let updated = table;
            self.tables.borrow_mut().tracked_insert(pcid_counters_table_ptr, table);
            assert_maps_equal!(self.view(), old(self).view().insert(pcid_counters_table_ptr, updated));
            pcid_counters_map_cell_op_eof(*old(self), *self, pcid_counters_table_ptr, pcid);
        }
        ret
    }

    pub(crate) fn wunlock_counter(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            pcid_counters_objects_wf(*old(self)),
            old(self).dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().wlocked_by(old(lctx)),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().write_lock_perm_match(&lock_perm.view()),
            old(lctx).lock_entry_contains(pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid)),
        ensures
            pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                final(self).dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).addr() == old(self).spec_index(pcid_counters_table_ptr).addr(),
            final(self).spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).spec_index(pcid_counters_table_ptr).backing_allocator(),
            final(self).spec_index(pcid_counters_table_ptr).owning_ctn == old(self).spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).spec_index(pcid_counters_table_ptr).ctn_depth == old(self).spec_index(pcid_counters_table_ptr).ctn_depth,
            forall|other: Pcid| #![trigger final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            wunlock_ensures(old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view(), final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view()),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid), pcid_counter_lock_id(pcid)),
    {
        proof { pcid_counters_objects_wf_at(*self, pcid_counters_table_ptr); }
        let addr = pcid_counters_table_ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked mut table = self.tables.borrow_mut().tracked_remove(pcid_counters_table_ptr);
        let tracked mut perm = table.cells.perms.borrow_mut().tracked_remove(pcid);
        wunlock_object_minor(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(&mut perm), Tracked(lctx), lock_perm, Ghost(KernelObjId::PcidCounter(pcid_counters_table_ptr, pcid)));
        proof {
            let updated_perm = perm;
            table.cells.perms.borrow_mut().tracked_insert(pcid, perm);
            assert_maps_equal!(table.cells.view(), old(self).spec_index(pcid_counters_table_ptr).cells.view().insert(pcid, updated_perm));
            let updated = table;
            self.tables.borrow_mut().tracked_insert(pcid_counters_table_ptr, table);
            assert_maps_equal!(self.view(), old(self).view().insert(pcid_counters_table_ptr, updated));
            pcid_counters_map_cell_op_eof(*old(self), *self, pcid_counters_table_ptr, pcid);
        }
    }

    pub fn counter_count(&self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_objects_wf(*self),
            self.dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            lock_perm.view().state() is WriteLock,
            self.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
        ensures ret == self.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count,
    {
        proof { pcid_counters_objects_wf_at(*self, pcid_counters_table_ptr); }
        let addr = pcid_counters_table_ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked table = self.tables.borrow().tracked_borrow(pcid_counters_table_ptr);
        let tracked perm = table.cells.perms.borrow().tracked_borrow(pcid);
        borrow(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(perm), lock_perm).count
    }

    pub fn add_holder(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Ghost(process): Ghost<RwLockProcessPtr>,
        Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_objects_wf(*old(self)),
            old(self).dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().wlocked_by(lctx),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
            !old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(process),
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
        ensures
            pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)] old(self).dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).owning_ctn == old(self).spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).spec_index(pcid_counters_table_ptr).ctn_depth == old(self).spec_index(pcid_counters_table_ptr).ctn_depth,
            final(self).spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).spec_index(pcid_counters_table_ptr).backing_allocator(),
            forall|other: Pcid| #![trigger final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other)]
                pcid_valid(other) && other != pcid ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread(),
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index,
            ret == final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count,
            ret == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count + 1,
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().insert(process),
    {
        self.change_holder(pcid_counters_table_ptr, pcid, Ghost(process), true, Tracked(lctx), lock_perm)
    }

    pub fn remove_holder(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Ghost(process): Ghost<RwLockProcessPtr>,
        Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_objects_wf(*old(self)),
            old(self).dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().wlocked_by(lctx),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(process),
        ensures
            pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)] old(self).dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).owning_ctn == old(self).spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).spec_index(pcid_counters_table_ptr).ctn_depth == old(self).spec_index(pcid_counters_table_ptr).ctn_depth,
            final(self).spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).spec_index(pcid_counters_table_ptr).backing_allocator(),
            forall|other: Pcid| #![trigger final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other)]
                pcid_valid(other) && other != pcid ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread(),
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index,
            ret == final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count,
            ret + 1 == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count,
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().remove(process),
    {
        self.change_holder(pcid_counters_table_ptr, pcid, Ghost(process), false, Tracked(lctx), lock_perm)
    }

    fn change_holder(&mut self, pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, Ghost(process): Ghost<RwLockProcessPtr>, insert: bool,
        Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_objects_wf(*old(self)),
            old(self).dom().contains(pcid_counters_table_ptr),
            pcid_valid(pcid),
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().wlocked_by(lctx),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
            insert ==> !old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(process) && old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
            !insert ==> old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(process),
        ensures
            pcid_counters_objects_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)] old(self).dom().contains(other) && other != pcid_counters_table_ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).owning_ctn == old(self).spec_index(pcid_counters_table_ptr).owning_ctn,
            final(self).spec_index(pcid_counters_table_ptr).ctn_depth == old(self).spec_index(pcid_counters_table_ptr).ctn_depth,
            final(self).spec_index(pcid_counters_table_ptr).backing_allocator() == old(self).spec_index(pcid_counters_table_ptr).backing_allocator(),
            forall|other: Pcid| #![trigger final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other)]
                pcid_valid(other) && other != pcid ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other) == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(other),
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread(),
            final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().index,
            ret == final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count,
            insert ==> ret == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count + 1,
            insert ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().insert(process),
            !insert ==> ret + 1 == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count,
            !insert ==> final(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().remove(process),
    {
        proof { pcid_counters_objects_wf_at(*self, pcid_counters_table_ptr); }
        let addr = pcid_counters_table_ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked mut table = self.tables.borrow_mut().tracked_remove(pcid_counters_table_ptr);
        let tracked mut perm = table.cells.perms.borrow_mut().tracked_remove(pcid);
        let count = {
            let cell = borrow_mut(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(&mut perm), Tracked(lctx), lock_perm);
            if insert {
                cell.add_holder(Ghost(process));
            } else {
                cell.remove_holder(Ghost(process));
            }
            cell.count
        };
        proof {
            let updated_perm = perm;
            table.cells.perms.borrow_mut().tracked_insert(pcid, perm);
            assert_maps_equal!(table.cells.view(), old(self).spec_index(pcid_counters_table_ptr).cells.view().insert(pcid, updated_perm));
            let updated = table;
            self.tables.borrow_mut().tracked_insert(pcid_counters_table_ptr, table);
            assert_maps_equal!(self.view(), old(self).view().insert(pcid_counters_table_ptr, updated));
            pcid_counters_map_cell_op_eof(*old(self), *self, pcid_counters_table_ptr, pcid);
        }
        count
    }

    #[verifier::opaque]
    pub open spec fn typed_counter_lock_map_aligned(&self, held: Map<(RwLockPcidCountersPtr, Pcid), TypedHeldLock>, thread_id: LockThreadId) -> bool {
        &&& forall|ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger held.dom().contains((ptr, pcid))]
            #![trigger self.spec_index(ptr).cells.spec_index(pcid).view().locked_by_thread(thread_id)]
            held.dom().contains((ptr, pcid)) == (self.dom().contains(ptr) && pcid_valid(pcid) && self.spec_index(ptr).cells.spec_index(pcid).view().locked_by_thread(thread_id))
                && (held.dom().contains((ptr, pcid)) ==> held.spec_index((ptr, pcid)).lock_id == pcid_counter_lock_id(pcid))
        &&& forall|ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Read)]
            #![trigger self.spec_index(ptr).cells.spec_index(pcid).view().rlocked_by_thread(thread_id)]
            typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Read) == (self.dom().contains(ptr) && pcid_valid(pcid) && self.spec_index(ptr).cells.spec_index(pcid).view().rlocked_by_thread(thread_id))
        &&& forall|ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Write)]
            #![trigger self.spec_index(ptr).cells.spec_index(pcid).view().wlocked_by_thread(thread_id)]
            typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Write) == (self.dom().contains(ptr) && pcid_valid(pcid) && self.spec_index(ptr).cells.spec_index(pcid).view().wlocked_by_thread(thread_id))
    }
}

/// Every counter table sits at its key and satisfies its own invariant.
#[verifier::opaque]
pub open spec fn pcid_counters_objects_wf(pcid_counters_mp: PcidCountersUnLockedMap) -> bool {
    forall|ptr: RwLockPcidCountersPtr|
        #![trigger pcid_counters_mp.dom().contains(ptr)]
        pcid_counters_mp.dom().contains(ptr) ==> {
            &&& pcid_counters_mp.spec_index(ptr).addr() == ptr
            &&& pcid_counters_mp.spec_index(ptr).inv()
        }
}

/// pcid_counters_objects_wf at one table: the table sits at its key and satisfies its invariant.
pub proof fn pcid_counters_objects_wf_at(pcid_counters_mp: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr)
    requires
        pcid_counters_objects_wf(pcid_counters_mp),
        pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
    ensures
        pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr() == pcid_counters_table_ptr,
        pcid_counters_mp.spec_index(pcid_counters_table_ptr).inv(),
{ reveal(pcid_counters_objects_wf); }

/// A counter table occupies the fixed tail area of its PCID allocator's backing page.
#[verifier::opaque]
pub open spec fn pcid_allocator_pcid_counters_wf(pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap) -> bool {
    &&& forall|pa: RwLockPcidAllocatorPtr|
        #![trigger pcid_allc_mp.dom().contains(pa)]
        pcid_allc_mp.dom().contains(pa) ==> {
            let pcid_counters_table_ptr = pcid_counters_ptr(pa);
            &&& pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
            &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).addr() == pcid_counters_table_ptr
            &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator() == pa
            &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn == pcid_allc_mp.spec_index(pa).view().owning_ctn
            &&& pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth == pcid_allc_mp.spec_index(pa).view().ctn_depth
        }
    &&& forall|table_ptr: RwLockPcidCountersPtr|
        #![trigger pcid_counters_mp.dom().contains(table_ptr)]
        pcid_counters_mp.dom().contains(table_ptr) ==> {
            let pcid_allc_ptr = ((table_ptr as int) - PCID_COUNTERS_OFFSET) as usize;
            &&& PCID_COUNTERS_OFFSET <= table_ptr
            &&& pcid_allc_mp.dom().contains(pcid_allc_ptr)
        }
}

/// pcid_allocator_pcid_counters_wf at one allocator: its counter table is in the map at `pcid_counters_ptr`, backed by it, with its container and depth.
pub proof fn pcid_allocator_pcid_counters_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pcid_allocator_pcid_counters_wf(pcid_allc_mp, pcid_counters_mp),
        pcid_allc_mp.dom().contains(pcid_allc_ptr),
    ensures
        pcid_counters_mp.dom().contains(pcid_counters_ptr(pcid_allc_ptr)),
        pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allc_ptr)).addr() == pcid_counters_ptr(pcid_allc_ptr),
        pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allc_ptr)).backing_allocator() == pcid_allc_ptr,
        pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allc_ptr)).owning_ctn == pcid_allc_mp.spec_index(pcid_allc_ptr).view().owning_ctn,
        pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allc_ptr)).ctn_depth == pcid_allc_mp.spec_index(pcid_allc_ptr).view().ctn_depth,
{ reveal(pcid_allocator_pcid_counters_wf); }

/// pcid_allocator_pcid_counters_wf at one counter table: the PCID allocator `PCID_COUNTERS_OFFSET` below it is in the allocator map.
pub proof fn pcid_allocator_pcid_counters_wf_table_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_counters_mp: PcidCountersUnLockedMap, pcid_counters_table_ptr: RwLockPcidCountersPtr)
    requires
        pcid_allocator_pcid_counters_wf(pcid_allc_mp, pcid_counters_mp),
        pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
    ensures
        PCID_COUNTERS_OFFSET <= pcid_counters_table_ptr,
        pcid_allc_mp.dom().contains(((pcid_counters_table_ptr as int) - PCID_COUNTERS_OFFSET) as usize),
{ reveal(pcid_allocator_pcid_counters_wf); }
}
