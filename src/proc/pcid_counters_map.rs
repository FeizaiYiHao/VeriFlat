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
    allocator: RwLockPcidAllocatorPtr,
}

/// The table lives in place in its allocator's page. Every cell owns its own token because the
/// other cells can be accessed concurrently. The table has no runtime header or whole-table token.
pub struct PcidCounterCells {
    backing: Tracked<PcidBackingPerm>,
    perms: Tracked<Map<Pcid, PcidCounterPerm>>,
}

impl PcidCounterCells {
    pub closed spec fn view(&self) -> Map<Pcid, PcidCounterPerm> { self.perms.view() }
    pub closed spec fn backing_allocator(&self) -> RwLockPcidAllocatorPtr { self.backing.view().allocator }
    pub open spec fn addr(&self) -> RwLockPcidCountersPtr { pcid_counters_ptr(self.backing_allocator()) }

    pub open spec fn spec_index(&self, pcid: Pcid) -> LockedArrayElement<PcidCounter, (), (), NO_KILL_STATE>
        recommends pcid_valid(pcid),
    {
        LockedArrayElement { value: self.view()[pcid].value(), lock_minor: pcid }
    }

    pub open spec fn lock_id_by_index(&self, pcid: Pcid) -> LockId
        recommends pcid_valid(pcid),
    {
        self.spec_index(pcid).lock_id()
    }

    pub open spec fn inv(&self) -> bool {
        &&& page_ptr_2m_valid(self.backing_allocator())
        &&& forall|pcid: Pcid| #![trigger self.view().dom().contains(pcid)] #![trigger self.spec_index(pcid)] {
            &&& self.view().dom().contains(pcid) <==> pcid_valid(pcid)
            &&& pcid_valid(pcid) ==> {
                &&& self.view()[pcid].is_init()
                &&& self.view()[pcid].addr() == (self.addr() + pcid * PCID_COUNTER_CELL_BYTES) as usize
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
            pcid_counters_perms_wf(ret),
            ret.dom().is_empty(),
    {
        let ret = Self { tables: Tracked(Map::tracked_empty()) };
        proof { pcid_counter_map_new_empty_eof(ret); }
        ret
    }

    pub closed spec fn view(&self) -> Map<RwLockPcidCountersPtr, PcidCounters> { self.tables.view() }
    pub open spec fn dom(&self) -> Set<RwLockPcidCountersPtr> { self.view().dom() }
    pub open spec fn spec_index(&self, ptr: RwLockPcidCountersPtr) -> PcidCounters
        recommends self.dom().contains(ptr),
    {
        self.view()[ptr]
    }

    pub fn insert_with_perm(&mut self, ptr: RwLockPcidCountersPtr, Tracked(table): Tracked<PcidCounters>)
        requires
            pcid_counters_perms_wf(*old(self)),
            !old(self).dom().contains(ptr),
            table.addr() == ptr,
            table.inv(),
            table.nested_locks_free_or_write_held_by(None),
        ensures
            pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom().insert(ptr),
            final(self).dom().contains(ptr),
            final(self).spec_index(ptr) == table,
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                old(self).dom().contains(other) ==> final(self).spec_index(other) == old(self).spec_index(other),
    {
        proof { self.tables.borrow_mut().tracked_insert(ptr, table); pcid_counter_map_insert_eof(*old(self), *self, ptr, self.spec_index(ptr)); }
    }

    pub fn remove_with_perm(&mut self, ptr: RwLockPcidCountersPtr, Tracked(lctx): Tracked<&LocalContext>) -> (ret: Tracked<PcidCounters>)
        requires
            old(self).dom().contains(ptr),
            old(self).spec_index(ptr).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
        ensures
            pcid_counters_perms_wf(*old(self)) ==> pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom().remove(ptr),
            ret.view() == old(self).spec_index(ptr),
            pcid_counters_perms_wf(*old(self)) ==> ret.view().addr() == ptr && ret.view().inv(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                final(self).dom().contains(other) ==> final(self).spec_index(other) == old(self).spec_index(other),
    {
        let tracked table = self.tables.borrow_mut().tracked_remove(ptr);
        proof { pcid_counter_map_remove_eof(*old(self), *self, ptr); }
        Tracked(table)
    }

    pub(crate) fn wlock_counter(&mut self, ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            pcid_counters_perms_wf(*old(self)),
            old(self).dom().contains(ptr),
            pcid_valid(pcid),
            wlock_requires(old(self).spec_index(ptr).cells.spec_index(pcid).view(), old(lctx)),
            old(lctx).lock_id_acyclic(pcid_counter_lock_id(pcid)),
        ensures
            pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                final(self).dom().contains(other) && other != ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(ptr).addr() == old(self).spec_index(ptr).addr(),
            final(self).spec_index(ptr).backing_allocator() == old(self).spec_index(ptr).backing_allocator(),
            final(self).spec_index(ptr).owning_container == old(self).spec_index(ptr).owning_container,
            final(self).spec_index(ptr).container_depth == old(self).spec_index(ptr).container_depth,
            forall|other: Pcid| #![trigger final(self).spec_index(ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).spec_index(ptr).cells.spec_index(other) == old(self).spec_index(ptr).cells.spec_index(other),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).spec_index(ptr).cells.spec_index(pcid).view(), final(self).spec_index(ptr).cells.spec_index(pcid).view(),
                pcid_counter_lock_id(pcid), final(lctx), ret.view()),
            lock_ensures(old(lctx), final(lctx), pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(ptr, pcid)),
    {
        proof { pcid_counters_perms_wf_at(*self, ptr); }
        let addr = ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked mut table = self.tables.borrow_mut().tracked_remove(ptr);
        let tracked mut perm = table.cells.perms.borrow_mut().tracked_remove(pcid);
        let ret = wlock_object_minor(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(&mut perm), Tracked(lctx), Ghost(KernelObjId::PcidCounter(ptr, pcid)));
        proof {
            let updated_perm = perm;
            table.cells.perms.borrow_mut().tracked_insert(pcid, perm);
            assert_maps_equal!(table.cells.view(), old(self).spec_index(ptr).cells.view().insert(pcid, updated_perm));
            let updated = table;
            self.tables.borrow_mut().tracked_insert(ptr, table);
            assert_maps_equal!(self.view(), old(self).view().insert(ptr, updated));
            pcid_counter_map_cell_op_eof(*old(self), *self, ptr, pcid);
        }
        ret
    }

    pub(crate) fn wunlock_counter(&mut self, ptr: RwLockPcidCountersPtr, pcid: Pcid, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            pcid_counters_perms_wf(*old(self)),
            old(self).dom().contains(ptr),
            pcid_valid(pcid),
            old(self).spec_index(ptr).cells.spec_index(pcid).view().wlocked_by(old(lctx)),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(ptr).cells.spec_index(pcid).view().write_lock_perm_match(&lock_perm.view()),
            old(lctx).lock_entry_contains(pcid_counter_lock_id(pcid), KernelObjId::PcidCounter(ptr, pcid)),
        ensures
            pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)]
                final(self).dom().contains(other) && other != ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(ptr).addr() == old(self).spec_index(ptr).addr(),
            final(self).spec_index(ptr).backing_allocator() == old(self).spec_index(ptr).backing_allocator(),
            final(self).spec_index(ptr).owning_container == old(self).spec_index(ptr).owning_container,
            final(self).spec_index(ptr).container_depth == old(self).spec_index(ptr).container_depth,
            forall|other: Pcid| #![trigger final(self).spec_index(ptr).cells.spec_index(other)] pcid_valid(other) && other != pcid
                ==> final(self).spec_index(ptr).cells.spec_index(other) == old(self).spec_index(ptr).cells.spec_index(other),
            wunlock_ensures(old(self).spec_index(ptr).cells.spec_index(pcid).view(), final(self).spec_index(ptr).cells.spec_index(pcid).view()),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidCounter(ptr, pcid), pcid_counter_lock_id(pcid)),
    {
        proof { pcid_counters_perms_wf_at(*self, ptr); }
        let addr = ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked mut table = self.tables.borrow_mut().tracked_remove(ptr);
        let tracked mut perm = table.cells.perms.borrow_mut().tracked_remove(pcid);
        wunlock_object_minor(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(&mut perm), Tracked(lctx), lock_perm, Ghost(KernelObjId::PcidCounter(ptr, pcid)));
        proof {
            let updated_perm = perm;
            table.cells.perms.borrow_mut().tracked_insert(pcid, perm);
            assert_maps_equal!(table.cells.view(), old(self).spec_index(ptr).cells.view().insert(pcid, updated_perm));
            let updated = table;
            self.tables.borrow_mut().tracked_insert(ptr, table);
            assert_maps_equal!(self.view(), old(self).view().insert(ptr, updated));
            pcid_counter_map_cell_op_eof(*old(self), *self, ptr, pcid);
        }
    }

    pub fn counter_count(&self, ptr: RwLockPcidCountersPtr, pcid: Pcid, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_perms_wf(*self),
            self.dom().contains(ptr),
            pcid_valid(pcid),
            lock_perm.view().state() is WriteLock,
            self.spec_index(ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
        ensures ret == self.spec_index(ptr).cells.spec_index(pcid).view().view().count,
    {
        proof { pcid_counters_perms_wf_at(*self, ptr); }
        let addr = ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked table = self.tables.borrow().tracked_borrow(ptr);
        let tracked perm = table.cells.perms.borrow().tracked_borrow(pcid);
        borrow(&PPtr::<PcidCounterRwLock>::from_usize(addr), Tracked(perm), lock_perm).count
    }

    pub fn add_holder(&mut self, ptr: RwLockPcidCountersPtr, pcid: Pcid, Ghost(process): Ghost<RwLockProcessPtr>,
        Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_perms_wf(*old(self)),
            old(self).dom().contains(ptr),
            pcid_valid(pcid),
            old(self).spec_index(ptr).cells.spec_index(pcid).view().wlocked_by(lctx),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
            !old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().contains(process),
            old(self).spec_index(ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
        ensures
            pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)] old(self).dom().contains(other) && other != ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(ptr).owning_container == old(self).spec_index(ptr).owning_container,
            final(self).spec_index(ptr).container_depth == old(self).spec_index(ptr).container_depth,
            final(self).spec_index(ptr).backing_allocator() == old(self).spec_index(ptr).backing_allocator(),
            forall|other: Pcid| #![trigger final(self).spec_index(ptr).cells.spec_index(other)]
                pcid_valid(other) && other != pcid ==> final(self).spec_index(ptr).cells.spec_index(other) == old(self).spec_index(ptr).cells.spec_index(other),
            final(self).spec_index(ptr).cells.spec_index(pcid).view().locking_thread() == old(self).spec_index(ptr).cells.spec_index(pcid).view().locking_thread(),
            final(self).spec_index(ptr).cells.spec_index(pcid).view().view().index == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().index,
            ret == final(self).spec_index(ptr).cells.spec_index(pcid).view().view().count,
            ret == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().count + 1,
            final(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().insert(process),
    {
        self.change_holder(ptr, pcid, Ghost(process), true, Tracked(lctx), lock_perm)
    }

    pub fn remove_holder(&mut self, ptr: RwLockPcidCountersPtr, pcid: Pcid, Ghost(process): Ghost<RwLockProcessPtr>,
        Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_perms_wf(*old(self)),
            old(self).dom().contains(ptr),
            pcid_valid(pcid),
            old(self).spec_index(ptr).cells.spec_index(pcid).view().wlocked_by(lctx),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
            old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().contains(process),
        ensures
            pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)] old(self).dom().contains(other) && other != ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(ptr).owning_container == old(self).spec_index(ptr).owning_container,
            final(self).spec_index(ptr).container_depth == old(self).spec_index(ptr).container_depth,
            final(self).spec_index(ptr).backing_allocator() == old(self).spec_index(ptr).backing_allocator(),
            forall|other: Pcid| #![trigger final(self).spec_index(ptr).cells.spec_index(other)]
                pcid_valid(other) && other != pcid ==> final(self).spec_index(ptr).cells.spec_index(other) == old(self).spec_index(ptr).cells.spec_index(other),
            final(self).spec_index(ptr).cells.spec_index(pcid).view().locking_thread() == old(self).spec_index(ptr).cells.spec_index(pcid).view().locking_thread(),
            final(self).spec_index(ptr).cells.spec_index(pcid).view().view().index == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().index,
            ret == final(self).spec_index(ptr).cells.spec_index(pcid).view().view().count,
            ret + 1 == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().count,
            final(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().remove(process),
    {
        self.change_holder(ptr, pcid, Ghost(process), false, Tracked(lctx), lock_perm)
    }

    fn change_holder(&mut self, ptr: RwLockPcidCountersPtr, pcid: Pcid, Ghost(process): Ghost<RwLockProcessPtr>, insert: bool,
        Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: usize)
        requires
            pcid_counters_perms_wf(*old(self)),
            old(self).dom().contains(ptr),
            pcid_valid(pcid),
            old(self).spec_index(ptr).cells.spec_index(pcid).view().wlocked_by(lctx),
            lock_perm.view().state() is WriteLock,
            old(self).spec_index(ptr).cells.spec_index(pcid).view().write_lock_perm_match(lock_perm.view()),
            insert ==> !old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().contains(process) && old(self).spec_index(ptr).cells.spec_index(pcid).view().view().count < usize::MAX,
            !insert ==> old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().contains(process),
        ensures
            pcid_counters_perms_wf(*final(self)),
            final(self).dom() == old(self).dom(),
            forall|other: RwLockPcidCountersPtr| #![trigger final(self).spec_index(other)] old(self).dom().contains(other) && other != ptr ==> final(self).spec_index(other) == old(self).spec_index(other),
            final(self).spec_index(ptr).owning_container == old(self).spec_index(ptr).owning_container,
            final(self).spec_index(ptr).container_depth == old(self).spec_index(ptr).container_depth,
            final(self).spec_index(ptr).backing_allocator() == old(self).spec_index(ptr).backing_allocator(),
            forall|other: Pcid| #![trigger final(self).spec_index(ptr).cells.spec_index(other)]
                pcid_valid(other) && other != pcid ==> final(self).spec_index(ptr).cells.spec_index(other) == old(self).spec_index(ptr).cells.spec_index(other),
            final(self).spec_index(ptr).cells.spec_index(pcid).view().locking_thread() == old(self).spec_index(ptr).cells.spec_index(pcid).view().locking_thread(),
            final(self).spec_index(ptr).cells.spec_index(pcid).view().view().index == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().index,
            ret == final(self).spec_index(ptr).cells.spec_index(pcid).view().view().count,
            insert ==> ret == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().count + 1 && final(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().insert(process),
            !insert ==> ret + 1 == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().count && final(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view() == old(self).spec_index(ptr).cells.spec_index(pcid).view().view().holders.view().remove(process),
    {
        proof { pcid_counters_perms_wf_at(*self, ptr); }
        let addr = ptr + pcid * PCID_COUNTER_CELL_BYTES;
        let tracked mut table = self.tables.borrow_mut().tracked_remove(ptr);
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
            assert_maps_equal!(table.cells.view(), old(self).spec_index(ptr).cells.view().insert(pcid, updated_perm));
            let updated = table;
            self.tables.borrow_mut().tracked_insert(ptr, table);
            assert_maps_equal!(self.view(), old(self).view().insert(ptr, updated));
            pcid_counter_map_cell_op_eof(*old(self), *self, ptr, pcid);
        }
        count
    }

    #[verifier::opaque]
    pub open spec fn typed_counter_lock_map_aligned(&self, held: Map<(RwLockPcidCountersPtr, Pcid), TypedHeldLock>, thread_id: LockThreadId) -> bool {
        &&& forall|ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger held.dom().contains((ptr, pcid))]
            #![trigger self.spec_index(ptr).cells.spec_index(pcid).view().locked_by_thread(thread_id)]
            held.dom().contains((ptr, pcid)) == (self.dom().contains(ptr) && pcid_valid(pcid)
                && self.spec_index(ptr).cells.spec_index(pcid).view().locked_by_thread(thread_id))
                && (held.dom().contains((ptr, pcid)) ==> held[(ptr, pcid)].lock_id == pcid_counter_lock_id(pcid))
        &&& forall|ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Read)]
            #![trigger self.spec_index(ptr).cells.spec_index(pcid).view().rlocked_by_thread(thread_id)]
            typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Read) == (self.dom().contains(ptr) && pcid_valid(pcid)
                && self.spec_index(ptr).cells.spec_index(pcid).view().rlocked_by_thread(thread_id))
        &&& forall|ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Write)]
            #![trigger self.spec_index(ptr).cells.spec_index(pcid).view().wlocked_by_thread(thread_id)]
            typed_lock_map_contains_mode(held, (ptr, pcid), TypedLockMode::Write) == (self.dom().contains(ptr) && pcid_valid(pcid)
                && self.spec_index(ptr).cells.spec_index(pcid).view().wlocked_by_thread(thread_id))
    }
}

#[verifier::opaque]
pub open spec fn pcid_counters_perms_wf(map: PcidCountersUnLockedMap) -> bool {
    forall|ptr: RwLockPcidCountersPtr| #![trigger map.dom().contains(ptr)] map.dom().contains(ptr) ==> {
        &&& map.spec_index(ptr).addr() == ptr
        &&& map.spec_index(ptr).inv()
    }
}

pub proof fn pcid_counters_perms_wf_at(map: PcidCountersUnLockedMap, ptr: RwLockPcidCountersPtr)
    requires
        pcid_counters_perms_wf(map),
        map.dom().contains(ptr),
    ensures
        map.spec_index(ptr).addr() == ptr,
        map.spec_index(ptr).inv(),
{ reveal(pcid_counters_perms_wf); }

/// A counter table occupies the fixed tail area of its PCID allocator's backing page.
#[verifier::opaque]
pub open spec fn pcid_allocator_pcid_counters_wf(allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap) -> bool {
    &&& forall|allc_ptr: RwLockPcidAllocatorPtr| #![trigger allocators.dom().contains(allc_ptr)] allocators.dom().contains(allc_ptr) ==> {
        let table_ptr = pcid_counters_ptr(allc_ptr);
        &&& counters.dom().contains(table_ptr)
        &&& counters.spec_index(table_ptr).addr() == table_ptr
        &&& counters.spec_index(table_ptr).backing_allocator() == allc_ptr
        &&& counters.spec_index(table_ptr).owning_container == allocators.spec_index(allc_ptr).view().owning_ctn
        &&& counters.spec_index(table_ptr).container_depth == allocators.spec_index(allc_ptr).view().ctn_depth
    }
    &&& forall|table_ptr: RwLockPcidCountersPtr| #![trigger counters.dom().contains(table_ptr)] counters.dom().contains(table_ptr) ==> {
        let allc_ptr = ((table_ptr as int) - PCID_COUNTERS_OFFSET) as usize;
        &&& PCID_COUNTERS_OFFSET <= table_ptr
        &&& allocators.dom().contains(allc_ptr)
    }
}

pub proof fn pcid_allocator_pcid_counters_wf_at(allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pcid_allocator_pcid_counters_wf(allocators, counters),
        allocators.dom().contains(allc_ptr),
    ensures
        counters.dom().contains(pcid_counters_ptr(allc_ptr)),
        counters.spec_index(pcid_counters_ptr(allc_ptr)).addr() == pcid_counters_ptr(allc_ptr),
        counters.spec_index(pcid_counters_ptr(allc_ptr)).backing_allocator() == allc_ptr,
        counters.spec_index(pcid_counters_ptr(allc_ptr)).owning_container == allocators.spec_index(allc_ptr).view().owning_ctn,
        counters.spec_index(pcid_counters_ptr(allc_ptr)).container_depth == allocators.spec_index(allc_ptr).view().ctn_depth,
{ reveal(pcid_allocator_pcid_counters_wf); }

pub proof fn pcid_allocator_pcid_counters_wf_table_at(allocators: PcidAllocatorLockedMap, counters: PcidCountersUnLockedMap, table_ptr: RwLockPcidCountersPtr)
    requires
        pcid_allocator_pcid_counters_wf(allocators, counters),
        counters.dom().contains(table_ptr),
    ensures
        PCID_COUNTERS_OFFSET <= table_ptr,
        allocators.dom().contains(((table_ptr as int) - PCID_COUNTERS_OFFSET) as usize),
{ reveal(pcid_allocator_pcid_counters_wf); }
}
