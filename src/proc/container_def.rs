use vstd::prelude::*;
verus! {
use crate::*;
use core::mem::offset_of;

/// Each container occupies one 2 MiB page.
#[repr(C)]
pub struct Container {
    /// The ancestor containers, indexed by depth from the root container.
    pub uppertree_seq: Ghost<Seq<RwLockContainerPtr>>,
    /// Set by a killer once the marked container is ready to retire; K-only, never projected.
    pub retire_ready: Ghost<bool>,
    /// The marked container has removed its root process; K-only, never projected.
    pub root_prc_removed: Ghost<bool>,
    // Set when the root process becomes zombie; independent of the lock's kill state.
    pub zombie: bool,
    pub parent_linkedlist_node: ExternalNode<RwLockContainerPtr>,
    pub children: LinkedList<RwLockContainerPtr, 233>,

    /// The container's root process.
    pub root_prc: RwLockProcessPtr,
    /// The pages whose owner is this container.
    pub owned_pgs: Ghost<Set<PagePtr>>,
}
pub struct ContainerRO {
    pub parent: Option<RwLockContainerPtr>,
    pub depth: usize,
    pub sched_ptr: RwLockSchedulerPtr,
    pub pcid_allc_ptr: RwLockPcidAllocatorPtr,
    pub cpu_set: RwLockCpuSetPtr,
    pub allc_ptr_4k: RwLockPageAllocatorPtr,
    pub allc_ptr_2m: RwLockPageAllocatorPtr,
    pub allc_ptr_1g: RwLockPageAllocatorPtr,
}

/// Lock-free ghost state associated with a container's `LockCell`.
pub struct ContainerGhost {
    /// The descendant containers.
    pub subtree_set: Ghost<Set<RwLockContainerPtr>>,
    /// The processes of this container.
    pub owned_prcs: Ghost<Set<RwLockProcessPtr>>,
    /// The threads of this container.
    pub owned_thrds: Ghost<Set<RwLockThreadPtr>>,
    /// The threads of the descendant containers: every thread that has this container among its upper containers.
    pub owned_indirect_thrds: Ghost<Set<RwLockThreadPtr>>,
    /// The endpoints of this container.
    pub owned_edps: Ghost<Set<RwLockEndpointPtr>>,
}

pub ghost struct ContainerU {
    pub lock_state: LockStateU,
    /// Concrete process owner of a live write acquisition; absent when unlocked or killed.
    pub write_owner: Option<LockOwnerId>,
    pub zombie: bool,
    pub children: Seq<RwLockContainerPtr>,
    pub uppertree_seq: Seq<RwLockContainerPtr>,
    pub subtree_set: Set<RwLockContainerPtr>,
    pub root_prc: RwLockProcessPtr,
    pub owned_prcs: Set<RwLockProcessPtr>,
    pub owned_thrds: Set<RwLockThreadPtr>,
    pub owned_edps: Set<RwLockEndpointPtr>,
    pub owned_pgs: Set<PagePtr>,
    pub parent: Option<RwLockContainerPtr>,
    pub depth: usize,
    pub run_queues: Seq<Seq<RwLockThreadPtr>>,
    pub cpu_set: RwLockCpuSetPtr,
    pub cpu_set_lock: LockStateU,
    pub cpu_offline_requests: Seq<bool>,
    /// The free PCIDs as a stack: a create takes the last one, a release appends.
    pub free_pcids: Seq<Pcid>,
    pub quota_4k: usize,
    pub quota_2m: usize,
    pub quota_1g: usize,
    pub being_killed: bool,
    pub cpu_set_killed: bool,
}

impl LockInvTrait for Container {
    /// Same as `wf`.
    open spec fn inv(&self) -> bool { self.wf() }
}

impl Container {
    pub fn new_boot_root(ctn_ptr: RwLockContainerPtr, root_process: RwLockProcessPtr, owned_pages: Ghost<Set<PagePtr>>, parent_linkedlist_node: ExternalNode<RwLockContainerPtr>) -> (ret: Self)
        requires
            parent_linkedlist_node.is_init(),
        ensures
            ret.inv(),
            ret.uppertree_seq.view() == Seq::<RwLockContainerPtr>::empty(),
            !ret.retire_ready.view(),
            !ret.root_prc_removed.view(),
            !ret.zombie,
            ret.parent_linkedlist_node.is_init(),
            ret.parent_linkedlist_node == parent_linkedlist_node,
            ret.children.view() == Seq::<RwLockContainerPtr>::empty(),
            ret.children.map() == Map::<usize, RwLockContainerPtr>::empty(),
            ret.root_prc == root_process,
            ret.owned_pgs == owned_pages,
    {
        let mut ret = Self::new_staged(ctn_ptr, root_process, 0, parent_linkedlist_node);
        ret.owned_pgs = owned_pages;
        ret
    }

    pub fn new_staged(ctn_ptr: RwLockContainerPtr, root_process: RwLockProcessPtr, depth: usize, parent_linkedlist_node: ExternalNode<RwLockContainerPtr>) -> (ret: Self)
        requires
            parent_linkedlist_node.is_init(),
        ensures
            ret.inv(),
            ret.uppertree_seq.view() == Seq::<RwLockContainerPtr>::empty(),
            !ret.retire_ready.view(),
            !ret.root_prc_removed.view(),
            !ret.zombie,
            ret.parent_linkedlist_node.is_init(),
            ret.parent_linkedlist_node == parent_linkedlist_node,
            ret.children.view() == Seq::<RwLockContainerPtr>::empty(),
            ret.children.map() == Map::<usize, RwLockContainerPtr>::empty(),
            ret.root_prc == root_process,
            ret.owned_pgs.view() == Set::<PagePtr>::empty(),
    {
        Self { uppertree_seq: Ghost(Seq::empty()), retire_ready: Ghost(false), root_prc_removed: Ghost(false), zombie: false, parent_linkedlist_node,
            children: LinkedList::new(Some(depth), Some(ctn_ptr)), root_prc: root_process, owned_pgs: Ghost(Set::empty()) }
    }

    /// The child list is well formed.
    pub open spec fn wf(&self) -> bool { self.children.wf() }
}

impl LockMajorTrait for Container {
    open spec fn lock_major_1(&self) -> LockMajorId { CONTAINER_LOCK_MAJOR }
    open spec fn lock_major_2(&self) -> LockMajorId { 233 }
    open spec fn lock_major_3(&self) -> LockMajorId { 233 }
    open spec fn lock_major_default(&self) -> LockMajorId { 233 }
    open spec fn lock_major_1_predicate(&self) -> bool { true }
    open spec fn lock_major_2_predicate(&self) -> bool { true }
    open spec fn lock_major_3_predicate(&self) -> bool { true }
    open spec fn lock_major_default_predicate(&self) -> bool { true }
}

// Intentional payload defaults: `ContainerRO` selects both owner components (its fixed depth and the dynamic process
// owner recorded by the lock), so these are never consulted.
impl LockOwnerIdTrait for Container {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::None }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
}

impl LockOwnerIdTrait for ContainerRO {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::Some(self.depth) }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
    // The process component is the concrete owner of the current dynamic write acquisition.
    open spec fn process_source(&self) -> OwnerSource { OwnerSource::Dynamic }
}
} // verus!
