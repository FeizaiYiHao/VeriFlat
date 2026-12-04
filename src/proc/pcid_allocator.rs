use vstd::prelude::*;
verus! {
use crate::*;

/// PCID allocator payload: the free PCIDs of one container as a stack. Ownership and lock-ordering metadata are ghost
/// state; the holders and reservations of the PCIDs live in the lock cell's ghost part (`PcidAllocatorGhost`).
/// The allocator and its generic `LockCell` header are backed by one 2MiB page.
#[repr(C)]
pub struct PcidAllocator {
    pub owning_container: Ghost<RwLockContainerPtr>,
    pub container_depth: Ghost<usize>,
    pub free_stack: ArrayVec<Pcid, PCID_MAX>,
}

/// The processes holding each PCID and the PCIDs a creating thread has reserved but not yet given to its child. Updated
/// without the allocator's lock when a child takes over its creator's reservation.
pub ghost struct PcidAllocatorGhost {
    pub holders: Seq<Set<RwLockProcessPtr>>,
    pub reserved: Map<Pcid, RwLockThreadPtr>,
}

/// The free stack of a new allocator: every PCID from `PCID_MAX - 1` down to 2, so that the first pops return 2, 3, 4, ...
/// PCID 0 is the kernel's and PCID 1 belongs to the container's root process.
pub open spec fn pcid_initial_free_stack() -> Seq<Pcid> {
    Seq::new((PCID_MAX - 2) as nat, |i: int| (PCID_MAX - 1 - i) as usize)
}

/// The ghost part of a new allocator whose root process `root` holds PCID 1.
pub open spec fn pcid_allocator_ghost_with_root(root: RwLockProcessPtr) -> PcidAllocatorGhost {
    PcidAllocatorGhost {
        holders: Seq::new(PCID_MAX as nat, |i: int| if i == 1 { set![root] } else { Set::<RwLockProcessPtr>::empty() }),
        reserved: Map::empty(),
    }
}

impl PcidAllocatorGhost {
    /// Every PCID has at most one holder, PCID 0 none, and a reserved PCID is a valid nonzero PCID without a holder.
    pub open spec fn wf(&self) -> bool {
        &&& self.holders.len() == PCID_MAX
        &&& self.holders[KERNEL_DEFAULT_PCID as int].is_empty()
        &&& forall|pcid: Pcid| #![trigger self.holders[pcid as int]] pcid_valid(pcid) ==> self.holders[pcid as int].len() <= 1
        &&& forall|pcid: Pcid| #![trigger self.reserved.dom().contains(pcid)]
            self.reserved.dom().contains(pcid) ==> pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && self.holders[pcid as int].is_empty()
    }

    /// `self` is `old` with `pcid` reserved by `thrd_ptr`.
    pub open spec fn reserve_ensures(&self, old: &Self, pcid: Pcid, thrd_ptr: RwLockThreadPtr) -> bool {
        &&& self.holders == old.holders
        &&& self.reserved == old.reserved.insert(pcid, thrd_ptr)
    }

    /// `self` is `old` with the reservation of `pcid` ended and `prc_ptr` its only holder.
    pub open spec fn take_reservation_ensures(&self, old: &Self, pcid: Pcid, prc_ptr: RwLockProcessPtr) -> bool {
        &&& self.holders == old.holders.update(pcid as int, set![prc_ptr])
        &&& self.reserved == old.reserved.remove(pcid)
    }

    /// `self` is `old` with `pcid` released by its holders.
    pub open spec fn release_ensures(&self, old: &Self, pcid: Pcid) -> bool {
        &&& self.holders == old.holders.update(pcid as int, Set::empty())
        &&& self.reserved == old.reserved
    }

    pub open spec fn process_is_unallocated(&self, prc_ptr: RwLockProcessPtr) -> bool {
        forall|pcid: Pcid| #![trigger self.holders[pcid as int].contains(prc_ptr)] pcid_valid(pcid) ==> !self.holders[pcid as int].contains(prc_ptr)
    }
}

impl PcidAllocator {
    /// A new allocator of container `owning_container` at depth `container_depth` whose free stack is
    /// `pcid_initial_free_stack()`.
    pub fn new_empty(owning_container: RwLockContainerPtr, container_depth: usize) -> (ret: Self)
        ensures
            ret.inv(),
            ret.owning_container.view() == owning_container,
            ret.container_depth.view() == container_depth,
            ret.free_stack.view() == pcid_initial_free_stack(),
            forall|pcid: Pcid| #![trigger ret.free_stack.view().contains(pcid)] ret.free_stack.view().contains(pcid) <==> 2 <= pcid < PCID_MAX,
    {
        let mut free_stack = ArrayVec::<Pcid, PCID_MAX>::new_with_init_value(0);
        let mut pcid = PCID_MAX - 1;
        while pcid >= 2
            invariant
                1 <= pcid < PCID_MAX,
                free_stack.wf(),
                free_stack.len() == PCID_MAX - 1 - pcid,
                free_stack.view() =~= pcid_initial_free_stack().subrange(0, (PCID_MAX - 1 - pcid) as int),
                forall|p: Pcid| #![trigger free_stack.view().contains(p)] free_stack.view().contains(p) <==> pcid < p < PCID_MAX,
            decreases pcid,
        {
            proof { broadcast use vstd::seq_lib::lemma_seq_contains_after_push; }
            free_stack.push(pcid);
            pcid = pcid - 1;
        }
        let ret = Self { owning_container: Ghost(owning_container), container_depth: Ghost(container_depth), free_stack };
        proof { assert(ret.free_stack.view() =~= pcid_initial_free_stack()); }
        ret
    }

    /// The free stack holds distinct valid nonzero PCIDs.
    pub open spec fn wf(&self) -> bool {
        &&& self.free_stack.wf()
        &&& self.free_stack.view().no_duplicates()
        &&& forall|i: int| #![trigger self.free_stack.view()[i]]
            0 <= i < self.free_stack.view().len() ==> pcid_valid(self.free_stack.view()[i]) && self.free_stack.view()[i] != KERNEL_DEFAULT_PCID
    }

    /// Pops the top of the free stack, or returns None when no PCID is free.
    pub fn pop_free(&mut self) -> (ret: Option<Pcid>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).owning_container == old(self).owning_container,
            final(self).container_depth == old(self).container_depth,
            ret is None <==> old(self).free_stack.view().len() == 0,
            ret is None ==> final(self).free_stack.view() == old(self).free_stack.view(),
            ret is Some ==> ret->Some_0 == old(self).free_stack.view().last() && final(self).free_stack.view() == old(self).free_stack.view().drop_last(),
            ret is Some ==> pcid_valid(ret->Some_0) && ret->Some_0 != KERNEL_DEFAULT_PCID && !final(self).free_stack.view().contains(ret->Some_0),
            ret is Some ==> forall|pcid: Pcid| #![trigger final(self).free_stack.view().contains(pcid)] #![trigger old(self).free_stack.view().contains(pcid)]
                old(self).free_stack.view().contains(pcid) <==> pcid == ret->Some_0 || final(self).free_stack.view().contains(pcid),
    {
        if self.free_stack.len() == 0 {
            return None;
        }
        let ghost pre = self.free_stack.view();
        let pcid = self.free_stack.pop();
        proof { broadcast use vstd::seq_lib::lemma_seq_contains_after_push; assert(pre =~= self.free_stack.view().push(pcid)); }
        Some(pcid)
    }

    /// Pushes the PCID `pcid`, which the free stack does not hold, on the free stack.
    pub fn push_free(&mut self, pcid: Pcid)
        requires
            old(self).wf(),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            !old(self).free_stack.view().contains(pcid),
        ensures
            final(self).wf(),
            final(self).owning_container == old(self).owning_container,
            final(self).container_depth == old(self).container_depth,
            final(self).free_stack.view() == old(self).free_stack.view().push(pcid),
            forall|q: Pcid| #![trigger final(self).free_stack.view().contains(q)] #![trigger old(self).free_stack.view().contains(q)]
                final(self).free_stack.view().contains(q) <==> q == pcid || old(self).free_stack.view().contains(q),
    {
        proof {
            let s = self.free_stack.view();
            s.unique_seq_to_set();
            assert(s.to_set().subset_of(Set::range(1usize, PCID_MAX).remove(pcid))) by { s.to_set_ensures(); broadcast use vstd::set_lib::range_set_properties; };
            vstd::set_lib::lemma_len_subset(s.to_set(), Set::range(1usize, PCID_MAX).remove(pcid));
            assert(Set::range(1usize, PCID_MAX).len() == PCID_MAX - 1 && Set::range(1usize, PCID_MAX).contains(pcid)) by { broadcast use vstd::set_lib::range_set_properties; };
        }
        self.free_stack.push(pcid);
        proof { broadcast use vstd::seq_lib::lemma_seq_contains_after_push; }
    }
}

impl LockInvTrait for PcidAllocator {
    /// Same as `wf`.
    open spec fn inv(&self) -> bool { self.wf() }
}

impl LockMajorTrait for PcidAllocator {
    open spec fn lock_major_1(&self) -> LockMajorId { PCID_ALLOCATOR_LOCK_MAJOR }
    open spec fn lock_major_2(&self) -> LockMajorId { 233 }
    open spec fn lock_major_3(&self) -> LockMajorId { 233 }
    open spec fn lock_major_default(&self) -> LockMajorId { 233 }
    open spec fn lock_major_1_predicate(&self) -> bool { true }
    open spec fn lock_major_2_predicate(&self) -> bool { true }
    open spec fn lock_major_3_predicate(&self) -> bool { true }
    open spec fn lock_major_default_predicate(&self) -> bool { true }
}

impl LockOwnerIdTrait for PcidAllocator {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::None }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
}
} // verus!

const ASSERT_PCID_ALLOCATOR_PAYLOAD_SIZE: [(); (PCID_MAX + 1) * core::mem::size_of::<usize>()] = [(); core::mem::size_of::<PcidAllocator>()];
const ASSERT_PCID_ALLOCATOR_LOCK_FITS_2M: [(); 1] = [(); (core::mem::size_of::<LockCell<PcidAllocator, (), PcidAllocatorGhost, PCID_ALLOCATOR_HAS_KILL_STATE, >>() <= PAGE_SZ_2M) as usize];
