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
        // vstd::set::Set is finite by construction.
        &&& self.count == self.holders.view().len()
    }
}

impl PcidCounter {
    pub(crate) fn add_holder(&mut self, Ghost(process): Ghost<RwLockProcessPtr>)
        requires
            old(self).inv(),
            !old(self).holders.view().contains(process),
            old(self).count < usize::MAX,
        ensures
            final(self).inv(),
            final(self).count == old(self).count + 1,
            final(self).holders.view() == old(self).holders.view().insert(process),
            final(self).index == old(self).index,
            final(self).line_pad == old(self).line_pad,
    {
        proof { vstd::set::lemma_set_insert_len(self.holders.view(), process); }
        self.holders = Ghost(self.holders.view().insert(process));
        self.count += 1;
    }

    pub(crate) fn remove_holder(&mut self, Ghost(process): Ghost<RwLockProcessPtr>)
        requires
            old(self).inv(),
            old(self).holders.view().contains(process),
        ensures
            final(self).inv(),
            final(self).count + 1 == old(self).count,
            final(self).holders.view() == old(self).holders.view().remove(process),
            final(self).index == old(self).index,
            final(self).line_pad == old(self).line_pad,
    {
        proof { vstd::set::lemma_set_remove_len(self.holders.view(), process); }
        self.holders = Ghost(self.holders.view().remove(process));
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
