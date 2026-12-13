use vstd::prelude::*;
use vstd::simple_pptr::*;
verus! {
use crate::*;

pub struct Endpoint {
    pub queue: LinkedList<RwLockThreadPtr, 233>,
    pub queue_state: EndpointState,
    pub rf_counter: usize,
    /// The (thread, descriptor index) pairs that hold this endpoint.
    pub owning_threads: Ghost<Set<(RwLockThreadPtr, EndpointIdx)>>,
    pub owning_container: RwLockContainerPtr,
}

pub ghost struct EndpointU {
    pub lock_state: LockStateU,
    pub queue: Seq<RwLockThreadPtr>,
    pub queue_state: EndpointState,
    pub owning_threads: Set<(RwLockThreadPtr, EndpointIdx)>,
    pub owning_container: RwLockContainerPtr,
    pub killed: bool,
}

impl LockInvTrait for Endpoint {
    /// The waiter queue is well formed, and the reference counter counts the descriptors that hold the endpoint.
    open spec fn inv(&self) -> bool {
        &&& self.queue.wf()
        &&& self.rf_counter == self.owning_threads.view().len()
        // A live endpoint is held by at least one descriptor.
        &&& self.rf_counter != 0
    }
}

impl LockMajorTrait for Endpoint {
    open spec fn lock_major_1(&self) -> LockMajorId { ENDPOINT_LOCK_MAJOR }
    open spec fn lock_major_2(&self) -> LockMajorId { ENDPOINT_LOCK_MAJOR }
    open spec fn lock_major_3(&self) -> LockMajorId { ENDPOINT_LOCK_MAJOR }
    open spec fn lock_major_default(&self) -> LockMajorId { ENDPOINT_LOCK_MAJOR }
    open spec fn lock_major_1_predicate(&self) -> bool { true }
    open spec fn lock_major_2_predicate(&self) -> bool { true }
    open spec fn lock_major_3_predicate(&self) -> bool { true }
    open spec fn lock_major_default_predicate(&self) -> bool { true }
}

impl LockOwnerIdTrait for Endpoint {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::None }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
}

impl Endpoint {
    pub fn new_root(edp_ptr: RwLockEndpointPtr, owning_container: RwLockContainerPtr, owning_thread: RwLockThreadPtr) -> (ret: Self)
        ensures
            ret.inv(),
            ret.queue.view() == Seq::<RwLockThreadPtr>::empty(),
            ret.queue.map() == Map::<usize, RwLockThreadPtr>::empty(),
            ret.queue.container_depth.view() == Some(0),
            ret.queue.lock_minor() == seq![edp_ptr],
            ret.queue_state is RECEIVE,
            ret.rf_counter == 1,
            ret.owning_threads.view() =~= set![(owning_thread, 0usize)],
            ret.owning_container == owning_container,
    {
        Self::new_held(edp_ptr, owning_container, owning_thread, 0)
    }

    /// An empty receive endpoint of `owning_container` held only at descriptor `edp_idx` of `owning_thread`.
    pub fn new_held(edp_ptr: RwLockEndpointPtr, owning_container: RwLockContainerPtr, owning_thread: RwLockThreadPtr, edp_idx: EndpointIdx) -> (ret: Self)
        ensures
            ret.inv(),
            ret.queue.view() == Seq::<RwLockThreadPtr>::empty(),
            ret.queue.map() == Map::<usize, RwLockThreadPtr>::empty(),
            ret.queue.container_depth.view() == Some(0),
            ret.queue.lock_minor() == seq![edp_ptr],
            ret.queue_state is RECEIVE,
            ret.rf_counter == 1,
            ret.owning_threads.view() =~= set![(owning_thread, edp_idx)],
            ret.owning_container == owning_container,
    {
        Self { queue: LinkedList::new(Some(0), Some(edp_ptr)), queue_state: EndpointState::RECEIVE, rf_counter: 1, owning_threads: Ghost(Set::<(RwLockThreadPtr, EndpointIdx)>::empty().insert((owning_thread, edp_idx))), owning_container }
    }

    pub fn dequeue_waiter(&mut self, thrd_ptr: RwLockThreadPtr) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).queue.len() != 0,
            old(self).queue.view().spec_index(0) == thrd_ptr,
        ensures
            final(self).inv(),
            final(self).queue.container_depth == old(self).queue.container_depth,
            final(self).queue.lock_minor() == old(self).queue.lock_minor(),
            final(self).queue.length == old(self).queue.length - 1,
            final(self).queue.view() == old(self).queue.view().skip(1),
            final(self).queue.dom() == old(self).queue.dom().remove(ret.0),
            final(self).queue.map() == old(self).queue.map().remove(ret.0),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
            old(self).queue.dom().contains(ret.0),
            old(self).queue.map().dom().contains(ret.0),
            old(self).queue.map().spec_index(ret.0) == thrd_ptr,
            forall|value: RwLockThreadPtr| #![trigger final(self).queue.view().contains(value)] old(self).queue.view().contains(value) && value != thrd_ptr ==> final(self).queue.view().contains(value),
            forall|value: RwLockThreadPtr| #![trigger final(self).queue.view().contains(value)] final(self).queue.view().contains(value) ==> old(self).queue.view().contains(value),
            !final(self).queue.view().contains(thrd_ptr),
            final(self).queue_state == old(self).queue_state,
            final(self).rf_counter == old(self).rf_counter,
            final(self).owning_threads == old(self).owning_threads,
            final(self).owning_container == old(self).owning_container,
    {
        self.queue.pop_head()
    }

    /// Removes the waiter at `node_addr` from anywhere in the queue and returns its node.
    pub fn remove_waiter(&mut self, node_addr: usize) -> (ret: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).queue.dom().contains(node_addr),
        ensures
            final(self).inv(),
            final(self).queue.container_depth == old(self).queue.container_depth,
            final(self).queue.lock_minor() == old(self).queue.lock_minor(),
            final(self).queue.length == old(self).queue.length - 1,
            final(self).queue.view() == old(self).queue.view().remove_value(old(self).queue.map().spec_index(node_addr)),
            final(self).queue.dom() == old(self).queue.dom().remove(node_addr),
            final(self).queue.map() == old(self).queue.map().remove(node_addr),
            ret.view().is_init(),
            ret.view().addr() == node_addr,
            ret.view().value().view() == old(self).queue.map().spec_index(node_addr),
            final(self).queue_state == old(self).queue_state,
            final(self).rf_counter == old(self).rf_counter,
            final(self).owning_threads == old(self).owning_threads,
            final(self).owning_container == old(self).owning_container,
    {
        let (_, node_perm) = self.queue.remove(node_addr);
        node_perm
    }

    pub fn enqueue_waiter(&mut self, thrd_ptr: RwLockThreadPtr, waiting_state: ThreadState, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            waiting_state.is_endpoint_waiting(),
            node_perm.view().is_init(),
            node_perm.view().addr() == node_addr,
            node_perm.view().value().view() == thrd_ptr,
            !old(self).queue.view().contains(thrd_ptr),
            old(self).queue.length != usize::MAX,
        ensures
            final(self).inv(),
            final(self).queue.length == old(self).queue.length + 1,
            final(self).queue.view() == old(self).queue.view().push(thrd_ptr),
            final(self).queue.dom() == old(self).queue.dom().insert(node_addr),
            final(self).queue.map() == old(self).queue.map().insert(node_addr, thrd_ptr),
            !old(self).queue.dom().contains(node_addr),
            !old(self).queue.map().dom().contains(node_addr),
            final(self).queue.container_depth == old(self).queue.container_depth,
            final(self).queue.lock_minor() == old(self).queue.lock_minor(),
            final(self).queue_state == if old(self).queue.length == 0 {
                match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
            } else { old(self).queue_state },
            final(self).rf_counter == old(self).rf_counter,
            final(self).owning_threads == old(self).owning_threads,
            final(self).owning_container == old(self).owning_container,
    {
        let queue_len = self.queue.length;
        if queue_len == 0 {
            self.queue_state = match waiting_state {
                ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND,
                _ => EndpointState::RECEIVE,
            };
        }
        self.queue.push_tail(node_addr, node_perm);
    }
}
} // verus!
