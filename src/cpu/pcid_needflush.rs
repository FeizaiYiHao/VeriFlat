use vstd::prelude::*;
use crate::*;

verus! {
pub const PCID_NEEDFLUSH_MINOR_STRIDE: usize = 10000;

/// The needflush cell of one (cpu, pcid) slot, named by `index`. A set `needflush` means that cpu's TLB and structure
/// cache for that PCID may hold stale translations and must be flushed before the cpu runs that PCID again.
/// `line_pad` makes the needflush lock cell exactly one 64-byte cache line (layout assert at the end of this file).
pub struct PcidNeedFlush {
    pub needflush: bool,
    pub index: Ghost<(CpuId, Pcid)>,
    pub line_pad: [usize; 6],
}

pub type PcidNeedFlushArray = LockedArray2D<PcidNeedFlush, (), Option<CpuId>, NUM_CPUS, PCID_MAX>;

impl PcidNeedFlush {
    pub closed spec fn index(&self) -> (CpuId, Pcid) { self.index.view() }

    pub fn new(Ghost(cpu_id): Ghost<CpuId>, Ghost(pcid): Ghost<Pcid>) -> (ret: Self)
        requires
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
        ensures
            ret.inv(),
            !ret.needflush,
            ret.index() == (cpu_id, pcid),
    {
        Self { needflush: false, index: Ghost((cpu_id, pcid)), line_pad: [0usize; 6] }
    }
    pub fn set(&mut self, value: bool)
        ensures
            final(self).needflush == value,
            final(self).index() == old(self).index(),
            final(self).index == old(self).index,
            final(self).line_pad == old(self).line_pad,
    {
        self.needflush = value;
    }
}

impl LockInvTrait for PcidNeedFlush {
    /// The cell's slot is a valid (cpu, pcid).
    open spec fn inv(&self) -> bool {
        let cpu_id = self.index().0;
        let pcid = self.index().1;
        &&& index_valid(NUM_CPUS, cpu_id)
        &&& pcid_valid(pcid)
        // The lock minor cpu * STRIDE + pcid is unique and fits in usize.
        &&& pcid < PCID_NEEDFLUSH_MINOR_STRIDE
        &&& cpu_id * PCID_NEEDFLUSH_MINOR_STRIDE + pcid <= usize::MAX
    }
}

impl LockOwnerIdTrait for PcidNeedFlush {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::None }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
}

impl LockMinorTrait for PcidNeedFlush {
    open spec fn lock_minor(&self) -> LockMinorId { seq![(self.index().0 * PCID_NEEDFLUSH_MINOR_STRIDE + self.index().1) as usize] }
}

impl LockMajorTrait for PcidNeedFlush {
    open spec fn lock_major_1(&self) -> LockMajorId { PCID_NEEDFLUSH_LOCK_MAJOR }
    open spec fn lock_major_2(&self) -> LockMajorId { PCID_NEEDFLUSH_LOCK_MAJOR }
    open spec fn lock_major_3(&self) -> LockMajorId { PCID_NEEDFLUSH_LOCK_MAJOR }
    open spec fn lock_major_default(&self) -> LockMajorId { PCID_NEEDFLUSH_LOCK_MAJOR }
    open spec fn lock_major_1_predicate(&self) -> bool { true }
    open spec fn lock_major_2_predicate(&self) -> bool { false }
    open spec fn lock_major_3_predicate(&self) -> bool { false }
    open spec fn lock_major_default_predicate(&self) -> bool { false }
}

impl PcidNeedFlushArray {
    /// Every entry other than `(cpu_id, pcid)` is unchanged.
    #[verifier::inline]
    pub open spec fn entries_unchanged_except(&self, old: &Self, cpu_id: CpuId, pcid: Pcid) -> bool {
        forall|c: CpuId, p: Pcid| #![trigger self.spec_index(c, p)] #![trigger old.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
            ==> self.spec_index(c, p) == old.spec_index(c, p)
    }
}

/// The flush flag of every entry other than `(cpu_id, pcid)` is unchanged.
#[verifier::inline]
pub open spec fn pcid_needflush_bits_unchanged_except(post: PcidNeedFlushArray, pre: PcidNeedFlushArray, cpu_id: CpuId, pcid: Pcid) -> bool {
    forall|c: CpuId, p: Pcid| #![trigger post.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
        ==> post.spec_index(c, p).view().needflush == pre.spec_index(c, p).view().needflush
}
}

// Layout contract: every needflush lock cell is exactly one cache line.
const _: () = assert!(core::mem::size_of::<LockCell<PcidNeedFlush, (), Option<CpuId>, NO_KILL_STATE>>() == 64);
