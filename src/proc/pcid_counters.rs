use crate::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {
/// Offset of the counter table in a PCID allocator's 2M page; the allocator header lies below it.
pub const PCID_COUNTERS_OFFSET: usize = 64 * 1024;
/// Size of one counter cell: one cache line.
pub const PCID_COUNTER_CELL_BYTES: usize = 64;

/// Permission for the allocator header bytes below the counter table.
pub type PcidAllocatorHeaderPerm = PointsTo<[u8; PCID_COUNTERS_OFFSET]>;
/// The lock cell holding one PCID's counter.
pub type PcidCounterRwLock = LockCell<PcidCounter, (), (), NO_KILL_STATE>;
/// The permission of one counter cell.
pub type PcidCounterPerm = LockObjPerm<PcidCounter, (), (), NO_KILL_STATE>;

/// The separately write-locked counter of one PCID. Padding isolates neighbouring counters.
pub struct PcidCounter {
    pub count: usize,
    pub holders: Ghost<Set<RwLockProcessPtr>>,
    pub index: Ghost<(RwLockPcidCountersPtr, Pcid)>,
    pub line_pad: [usize; 6],
}

impl LockInvTrait for PcidCounter {
    open spec fn inv(&self) -> bool {
        &&& pcid_valid(self.index.view().1)
        // vstd::set::Set is finite by construction.
        &&& self.count == self.holders.view().len()
    }
}

impl PcidCounter {
    pub(crate) fn add_holder(&mut self, Ghost(prc_ptr): Ghost<RwLockProcessPtr>)
        requires
            old(self).inv(),
            !old(self).holders.view().contains(prc_ptr),
            old(self).count < usize::MAX,
        ensures
            final(self).inv(),
            final(self).count == old(self).count + 1,
            final(self).holders.view() == old(self).holders.view().insert(prc_ptr),
            final(self).index == old(self).index,
            final(self).line_pad == old(self).line_pad,
    {
        proof { vstd::set::lemma_set_insert_len(self.holders.view(), prc_ptr); }
        self.holders = Ghost(self.holders.view().insert(prc_ptr));
        self.count += 1;
    }

    pub(crate) fn remove_holder(&mut self, Ghost(prc_ptr): Ghost<RwLockProcessPtr>)
        requires
            old(self).inv(),
            old(self).holders.view().contains(prc_ptr),
        ensures
            final(self).inv(),
            final(self).count + 1 == old(self).count,
            final(self).holders.view() == old(self).holders.view().remove(prc_ptr),
            final(self).index == old(self).index,
            final(self).line_pad == old(self).line_pad,
    {
        proof { vstd::set::lemma_set_remove_len(self.holders.view(), prc_ptr); }
        self.holders = Ghost(self.holders.view().remove(prc_ptr));
        self.count -= 1;
    }
}

impl LockOwnerIdTrait for PcidCounter {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::None }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
}

impl LockMajorTrait for PcidCounter {
    open spec fn lock_major_1(&self) -> LockMajorId { PCID_COUNTER_LOCK_MAJOR }
    open spec fn lock_major_2(&self) -> LockMajorId { PCID_COUNTER_LOCK_MAJOR }
    open spec fn lock_major_3(&self) -> LockMajorId { PCID_COUNTER_LOCK_MAJOR }
    open spec fn lock_major_default(&self) -> LockMajorId { PCID_COUNTER_LOCK_MAJOR }
    open spec fn lock_major_1_predicate(&self) -> bool { true }
    open spec fn lock_major_2_predicate(&self) -> bool { false }
    open spec fn lock_major_3_predicate(&self) -> bool { false }
    open spec fn lock_major_default_predicate(&self) -> bool { false }
}

impl LockMinorTrait for PcidCounter {
    open spec fn lock_minor(&self) -> LockMinorId { seq![self.index.view().1] }
}

/// The lock id of `pcid`'s counter cell: ownerless, major PCID_COUNTER_LOCK_MAJOR, minor the PCID.
pub open spec fn pcid_counter_lock_id(pcid: Pcid) -> LockId {
    LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: PCID_COUNTER_LOCK_MAJOR, minor: seq![pcid] }
}

/// The address of the counter table in the PCID allocator page at `pcid_allc_ptr`: PCID_COUNTERS_OFFSET above it.
pub open spec fn pcid_counters_ptr(pcid_allc_ptr: RwLockPcidAllocatorPtr) -> RwLockPcidCountersPtr {
    (pcid_allc_ptr + PCID_COUNTERS_OFFSET) as usize
}

/// Executable `pcid_counters_ptr`.
pub fn pcid_counters_ptr_exec(pcid_allc_ptr: RwLockPcidAllocatorPtr) -> (ret: RwLockPcidCountersPtr)
    requires page_ptr_2m_valid(pcid_allc_ptr),
    ensures ret == pcid_counters_ptr(pcid_allc_ptr),
{
    pcid_allc_ptr + PCID_COUNTERS_OFFSET
}

/// The PCID counters of one container: one separately locked cell per PCID, in the tail of the PCID allocator's 2M page.
pub struct PcidCounters {
    pub owning_ctn: Ghost<RwLockContainerPtr>,
    pub ctn_depth: Ghost<usize>,
    pub cells: PcidCounterCells,
}

impl PcidCounters {
    pub open spec fn addr(&self) -> RwLockPcidCountersPtr { self.cells.addr() }
    pub open spec fn backing_allocator(&self) -> RwLockPcidAllocatorPtr { self.cells.backing_allocator() }
    pub open spec fn inv(&self) -> bool { self.cells.inv() }

    pub open spec fn initially_unlocked_with_root(&self, root_prc_ptr: RwLockProcessPtr) -> bool {
        forall|pcid: Pcid| #![trigger self.cells.spec_index(pcid)] pcid_valid(pcid) ==> {
            let counter_lock = self.cells.spec_index(pcid).view();
            &&& counter_lock.locking_thread() is None
            &&& counter_lock.view().count == if pcid == 1 { 1usize } else { 0usize }
            &&& counter_lock.view().holders.view() == if pcid == 1 { set![root_prc_ptr] } else { Set::empty() }
        }
    }
}

impl NestedMapMembership for PcidCounters {
    open spec fn nested_locks_free_or_write_held_by(&self, writer: Option<LockThreadId>) -> bool {
        forall|pcid: Pcid| #![trigger self.cells.spec_index(pcid)] pcid_valid(pcid) ==> lock_free_or_write_held_by(self.cells.spec_index(pcid).view().locking_thread(), writer)
    }
}
}

const _: () = assert!(core::mem::size_of::<PcidCounterRwLock>() == PCID_COUNTER_CELL_BYTES);
const _: () = assert!(PCID_COUNTERS_OFFSET % PCID_COUNTER_CELL_BYTES == 0);
const _: () = assert!(core::mem::size_of::<PcidAllocatorRwLock>() <= PCID_COUNTERS_OFFSET);
const _: () = assert!(PCID_COUNTERS_OFFSET + PCID_MAX * PCID_COUNTER_CELL_BYTES <= PAGE_SZ_2M);
