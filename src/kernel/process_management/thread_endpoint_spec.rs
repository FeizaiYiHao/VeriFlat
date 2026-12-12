use vstd::prelude::*;
use crate::*;

verus! {
/// A thread's endpoint descriptor slot and the endpoint's owning_threads name each other.
// Proof dependencies (confirmed for descriptor updates): thread_objects_wf.
#[verifier::opaque]
pub open spec fn thread_endpoint_descriptors_wf(thrd_mp: ThreadLockedMap, edp_mp: EndpointLockedMap) -> bool {
    // Descriptor slot -> endpoint.
    &&& forall|t: RwLockThreadPtr, edp_idx: EndpointIdx|
        #![trigger thrd_mp.spec_index(t).view().endpoint_descriptors.view().spec_index(edp_idx as int)]
        #![trigger thrd_mp.dom().contains(t), edp_idx_valid(edp_idx)]
        thrd_mp.dom().contains(t)
            && edp_idx_valid(edp_idx)
            && thrd_mp.spec_index(t).view().endpoint_descriptors.view().spec_index(edp_idx as int) is Some
            ==> {
                let edp_ptr = thrd_mp.spec_index(t).view().endpoint_descriptors.view().spec_index(edp_idx as int)->Some_0;
                &&& edp_mp.dom().contains(edp_ptr)
                &&& edp_mp.spec_index(edp_ptr).view().owning_threads.view().contains((t, edp_idx))
            }
    // Endpoint -> descriptor slot.
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, edp_idx: EndpointIdx|
        #![trigger edp_mp.spec_index(e).view().owning_threads.view().contains((t, edp_idx))]
        edp_mp.dom().contains(e) && edp_mp.spec_index(e).view().owning_threads.view().contains((t, edp_idx)) ==> {
            &&& thrd_mp.dom().contains(t)
            &&& edp_idx_valid(edp_idx)
            &&& thrd_mp.spec_index(t).view().endpoint_descriptors.view().spec_index(edp_idx as int) == Some(e)
        }
}

pub proof fn thread_endpoint_descriptors_wf_thread_at(thrd_mp: ThreadLockedMap, ep_mp: EndpointLockedMap, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx)
    requires
        thread_endpoint_descriptors_wf(thrd_mp, ep_mp),
    ensures
        thrd_mp.dom().contains(thrd_ptr) && edp_idx_valid(edp_idx) && thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int) is Some ==> ({
            let edp_ptr = thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int).unwrap();
            &&& ep_mp.dom().contains(edp_ptr)
            &&& ep_mp.spec_index(edp_ptr).view().owning_threads.view().contains((thrd_ptr, edp_idx))
        }),
{ reveal(thread_endpoint_descriptors_wf); }

pub proof fn thread_endpoint_descriptors_wf_endpoint_at(thrd_mp: ThreadLockedMap, ep_mp: EndpointLockedMap, edp_ptr: RwLockEndpointPtr, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx)
    requires
        thread_endpoint_descriptors_wf(thrd_mp, ep_mp),
    ensures
        ep_mp.dom().contains(edp_ptr) && ep_mp.spec_index(edp_ptr).view().owning_threads.view().contains((thrd_ptr, edp_idx)) ==> {
            &&& thrd_mp.dom().contains(thrd_ptr)
            &&& edp_idx_valid(edp_idx)
            &&& thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int) == Some(edp_ptr)
        },
{ reveal(thread_endpoint_descriptors_wf); }

/// A thread waits on an endpoint iff it is in that endpoint's queue, in the direction of the queue.
// Proof dependencies (confirmed): thread_objects_wf, thread_endpoint_descriptors_wf.
#[verifier::opaque]
pub open spec fn thread_endpoint_queue_wf(thrd_mp: ThreadLockedMap, edp_mp: EndpointLockedMap) -> bool
    recommends
        thread_objects_wf(thrd_mp),
        thread_endpoint_descriptors_wf(thrd_mp, edp_mp)
{
    // Waiting thread -> endpoint queue.
    &&& forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).view().state]
        #![trigger thrd_mp.spec_index(t).view().blocking_endpoint_ptr]
        thrd_mp.dom().contains(t) && thrd_mp.spec_index(t).view().state.is_endpoint_waiting() ==> {
            let edp_ptr = thrd_mp.spec_index(t).view().blocking_endpoint_ptr->Some_0;
            let node = thrd_mp.spec_index(t).view().endpoint_linkedlist_node.addr();
            &&& edp_mp.dom().contains(edp_ptr)
            &&& edp_mp.spec_index(edp_ptr).view().queue.view().contains(t)
            // the thread's queue node maps back to it
            &&& edp_mp.spec_index(edp_ptr).view().queue.map().dom().contains(node)
            &&& edp_mp.spec_index(edp_ptr).view().queue.map().spec_index(node) == t
        }
    // Endpoint queue -> waiting thread.
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr|
        #![trigger edp_mp.spec_index(e).view().queue.view().contains(t)]
        #![trigger thrd_mp.spec_index(t).view().state, edp_mp.dom().contains(e)]
        #![trigger thrd_mp.spec_index(t).view().blocking_endpoint_ptr, edp_mp.dom().contains(e)]
        edp_mp.dom().contains(e) && edp_mp.spec_index(e).view().queue.view().contains(t) ==> {
            &&& thrd_mp.dom().contains(t)
            &&& thrd_mp.spec_index(t).view().state.is_endpoint_waiting()
            &&& thrd_mp.spec_index(t).view().blocking_endpoint_ptr->Some_0 == e
            &&& match edp_mp.spec_index(e).view().queue_state {
                EndpointState::SEND => thrd_mp.spec_index(t).view().state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => thrd_mp.spec_index(t).view().state.is_endpoint_receive_waiting(),
            }
        }
}

pub proof fn thread_endpoint_queue_wf_thread_at(thrd_mp: ThreadLockedMap, ep_mp: EndpointLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_endpoint_queue_wf(thrd_mp, ep_mp),
    ensures
        thrd_mp.dom().contains(thrd_ptr) && thrd_mp.spec_index(thrd_ptr).view().state.is_endpoint_waiting() ==> ({
            let edp_ptr = thrd_mp.spec_index(thrd_ptr).view().blocking_endpoint_ptr.unwrap();
            let node = thrd_mp.spec_index(thrd_ptr).view().endpoint_linkedlist_node.addr();
            &&& ep_mp.dom().contains(edp_ptr)
            &&& ep_mp.spec_index(edp_ptr).view().queue.view().contains(thrd_ptr)
            &&& ep_mp.spec_index(edp_ptr).view().queue.map().dom().contains(node)
            &&& ep_mp.spec_index(edp_ptr).view().queue.map().spec_index(node) == thrd_ptr
        }),
{ reveal(thread_endpoint_queue_wf); }

pub proof fn thread_endpoint_queue_wf_endpoint_at(thrd_mp: ThreadLockedMap, ep_mp: EndpointLockedMap, edp_ptr: RwLockEndpointPtr, thrd_ptr: RwLockThreadPtr)
    requires
        thread_endpoint_queue_wf(thrd_mp, ep_mp),
    ensures
        ep_mp.dom().contains(edp_ptr) && ep_mp.spec_index(edp_ptr).view().queue.view().contains(thrd_ptr) ==> {
            &&& thrd_mp.dom().contains(thrd_ptr)
            &&& thrd_mp.spec_index(thrd_ptr).view().state.is_endpoint_waiting()
            &&& thrd_mp.spec_index(thrd_ptr).view().blocking_endpoint_ptr.unwrap() == edp_ptr
            &&& match ep_mp.spec_index(edp_ptr).view().queue_state {
                EndpointState::SEND => thrd_mp.spec_index(thrd_ptr).view().state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => thrd_mp.spec_index(thrd_ptr).view().state.is_endpoint_receive_waiting(),
            }
        },
{ reveal(thread_endpoint_queue_wf); }
}
