use crate::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub const PCID_COUNTERS_OFFSET: usize = 64 * 1024;
pub const PCID_COUNTER_CELL_BYTES: usize = 64;

pub type PcidAllocatorHeaderPerm = PointsTo<[u8; PCID_COUNTERS_OFFSET]>;
pub type PcidCounterRwLock = LockCell<PcidCounter, (), (), NO_KILL_STATE>;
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
        &&& self.count == self.holders.view().len()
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

pub open spec fn pcid_counter_lock_id(pcid: Pcid) -> LockId {
    LockId { container: LockOwnerId::None, process: LockOwnerId::None, major: PCID_COUNTER_LOCK_MAJOR, minor: seq![pcid] }
}

pub open spec fn pcid_counters_ptr(allc_ptr: RwLockPcidAllocatorPtr) -> RwLockPcidCountersPtr {
    (allc_ptr + PCID_COUNTERS_OFFSET) as usize
}

pub fn pcid_counters_ptr_exec(allc_ptr: RwLockPcidAllocatorPtr) -> (ret: RwLockPcidCountersPtr)
    requires page_ptr_2m_valid(allc_ptr),
    ensures ret == pcid_counters_ptr(allc_ptr),
{
    allc_ptr + PCID_COUNTERS_OFFSET
}

/// Linear ownership of the original page's bytes outside the retyped objects.
/// Only the split of a complete allocator page can mint this permission.
pub(crate) tracked struct PcidBackingPerm {
    allocator: RwLockPcidAllocatorPtr,
}

/// The table lives in place in its allocator's page. Every cell owns its own token because the
/// other cells can be accessed concurrently. The table has no runtime header or whole-table token.
pub struct PcidCounterCells {
    pub(crate) backing: Tracked<PcidBackingPerm>,
    pub(crate) perms: Tracked<Map<Pcid, PcidCounterPerm>>,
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

pub struct PcidCounters {
    pub owning_container: Ghost<RwLockContainerPtr>,
    pub container_depth: Ghost<usize>,
    pub cells: PcidCounterCells,
}

impl PcidCounters {
    pub open spec fn addr(&self) -> RwLockPcidCountersPtr { self.cells.addr() }
    pub open spec fn backing_allocator(&self) -> RwLockPcidAllocatorPtr { self.cells.backing_allocator() }
    pub open spec fn inv(&self) -> bool { self.cells.inv() }

    pub open spec fn initially_unlocked_with_root(&self, root: RwLockProcessPtr) -> bool {
        forall|pcid: Pcid| #![trigger self.cells.spec_index(pcid)] pcid_valid(pcid) ==> {
            let cell = self.cells.spec_index(pcid).view();
            &&& cell.locking_thread() is None
            &&& cell.view().count == if pcid == 1 { 1usize } else { 0usize }
            &&& cell.view().holders.view() == if pcid == 1 { set![root] } else { Set::empty() }
        }
    }
}

/// Split the owned allocator page into its header and the counter region. Write each cell
/// separately in the page and mint one token for it. The inverse consumes every token.
#[verifier::external_body]
pub(crate) fn split_pcid_allocator_page_into_counters(
    allc_ptr: RwLockPcidAllocatorPtr, Ghost(owner): Ghost<RwLockContainerPtr>, Ghost(depth): Ghost<usize>,
    Ghost(root): Ghost<RwLockProcessPtr>, Tracked(page_perm): Tracked<PagePerm2m>,
) -> (ret: (Tracked<PcidAllocatorHeaderPerm>, Tracked<PcidCounters>))
    requires
        page_ptr_2m_valid(allc_ptr),
        page_perm.is_init(),
        page_perm.addr() == allc_ptr,
    ensures
        ret.0.view().is_init(),
        ret.0.view().addr() == allc_ptr,
        ret.1.view().addr() == pcid_counters_ptr(allc_ptr),
        ret.1.view().backing_allocator() == allc_ptr,
        ret.1.view().owning_container.view() == owner,
        ret.1.view().container_depth.view() == depth,
        ret.1.view().inv(),
        ret.1.view().initially_unlocked_with_root(root),
        ret.1.view().nested_locks_free_or_write_held_by(None),
{
    let table = (allc_ptr + PCID_COUNTERS_OFFSET) as *mut PcidCounterRwLock;
    for pcid in 0..PCID_MAX {
        let is_root = pcid == 1;
        let counter = PcidCounter {
            count: if is_root { 1 } else { 0 },
            holders: Ghost(if is_root { set![root] } else { Set::empty() }),
            index: Ghost((pcid_counters_ptr(allc_ptr), pcid)),
            line_pad: [0; 6],
        };
        unsafe { table.add(pcid).write(LockCell::new_unlocked(counter, (), Ghost(()))); }
    }
    (Tracked::assume_new(), Tracked::assume_new())
}

impl NestedMapMembership for PcidCounters {
    open spec fn nested_locks_free_or_write_held_by(&self, writer: Option<LockThreadId>) -> bool {
        forall|pcid: Pcid| #![trigger self.cells.spec_index(pcid)] pcid_valid(pcid)
            ==> lock_free_or_write_held_by(self.cells.spec_index(pcid).view().locking_thread(), writer)
    }
}

}

const _: () = assert!(core::mem::size_of::<PcidCounterRwLock>() == PCID_COUNTER_CELL_BYTES);
const _: () = assert!(PCID_COUNTERS_OFFSET % PCID_COUNTER_CELL_BYTES == 0);
const _: () = assert!(core::mem::size_of::<PcidAllocatorRwLock>() <= PCID_COUNTERS_OFFSET);
const _: () = assert!(PCID_COUNTERS_OFFSET + PCID_MAX * PCID_COUNTER_CELL_BYTES <= PAGE_SZ_2M);
