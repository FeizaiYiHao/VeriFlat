use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_endpoint_spec::{ipc_begin_transit_eof_transition_framing, ipc_copy_endpoint_reference_eof_transition_framing, ipc_finish_transit_eof_transition_framing};

verus! {
/// The receiver's descriptor slot bound to the payload endpoint and the payload endpoint's new owning entry keep the
/// thread-endpoint reference relation.
proof fn ipc_copy_endpoint_reference_eof_thread_endpoint_descriptors(
    pre: KernelK, post: KernelK, receiver_thrd_ptr: RwLockThreadPtr, target_edp_idx: EndpointIdx, payload_edp_ptr: RwLockEndpointPtr,
)
    requires
        thread_endpoint_descriptors_wf(pre.thrd_mp, pre.edp_mp),
        ipc_copy_endpoint_reference_eof_transition_framing(pre, post, receiver_thrd_ptr, target_edp_idx, payload_edp_ptr),
        edp_idx_valid(target_edp_idx),
        pre.thrd_mp.dom().contains(receiver_thrd_ptr),
        pre.thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.spec_index(target_edp_idx) is None,
        pre.edp_mp.dom().contains(payload_edp_ptr),
    ensures thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
{
    reveal(ipc_copy_endpoint_reference_eof_transition_framing);
    reveal(thread_endpoint_descriptors_wf);
    // Descriptor slot -> endpoint: only the receiver's slot `target_edp_idx` is new; every other slot is as before.
    assert forall|t: RwLockThreadPtr, edp_idx: EndpointIdx|
        #![trigger post.thrd_mp.spec_index(t).view().edp_descriptors.view().spec_index(edp_idx as int)]
        post.thrd_mp.dom().contains(t) && edp_idx_valid(edp_idx)
            && post.thrd_mp.spec_index(t).view().edp_descriptors.view().spec_index(edp_idx as int) is Some implies {
            let edp_ptr = post.thrd_mp.spec_index(t).view().edp_descriptors.view().spec_index(edp_idx as int)->Some_0;
            &&& post.edp_mp.dom().contains(edp_ptr)
            &&& post.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((t, edp_idx))
        } by {
        if t != receiver_thrd_ptr || edp_idx != target_edp_idx {
            assert(post.thrd_mp.spec_index(t).view().edp_descriptors.view().spec_index(edp_idx as int)
                == pre.thrd_mp.spec_index(t).view().edp_descriptors.view().spec_index(edp_idx as int));
        }
    };
    // Endpoint -> descriptor slot: only the payload endpoint gains the pair `(receiver, target_edp_idx)`.
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, edp_idx: EndpointIdx|
        #![trigger post.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, edp_idx))]
        post.edp_mp.dom().contains(e) && post.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, edp_idx)) implies {
            &&& post.thrd_mp.dom().contains(t)
            &&& edp_idx_valid(edp_idx)
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view().spec_index(edp_idx as int) == Some(e)
        } by {
        if e != payload_edp_ptr || t != receiver_thrd_ptr || edp_idx != target_edp_idx {
            assert(pre.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, edp_idx)));
        }
    };
}

/// The thread and endpoint subsystem invariants close after the receiver's descriptor slot is bound to the payload endpoint.
proof fn ipc_copy_endpoint_reference_eof_subsystems(
    pre: KernelK, post: KernelK, receiver_thrd_ptr: RwLockThreadPtr, target_edp_idx: EndpointIdx, payload_edp_ptr: RwLockEndpointPtr,
)
    requires
        pre.inv(),
        edp_idx_valid(target_edp_idx),
        pre.thrd_mp.dom().contains(receiver_thrd_ptr),
        pre.thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.spec_index(target_edp_idx) is None,
        !(pre.thrd_mp.spec_index(receiver_thrd_ptr).view().state is DANGLING),
        pre.edp_mp.dom().contains(payload_edp_ptr),
        ipc_copy_endpoint_reference_eof_transition_framing(pre, post, receiver_thrd_ptr, target_edp_idx, payload_edp_ptr),
        post.thrd_mp.perms_wf(),
        post.edp_mp.perms_wf(),
    ensures post.subsystems_inv(),
{
    reveal(ipc_copy_endpoint_reference_eof_transition_framing);
    thread_endpoint_descriptors_wf_endpoint_at(pre.thrd_mp, pre.edp_mp, payload_edp_ptr, receiver_thrd_ptr, target_edp_idx);
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(endpoint_objects_wf(post.edp_mp)) by { reveal(endpoint_objects_wf); };
}

/// Closes every kernel invariant after the receiver's descriptor slot is bound to the payload endpoint.
pub(super) proof fn ipc_copy_endpoint_reference_eof(
    pre: KernelK, post: KernelK, receiver_thrd_ptr: RwLockThreadPtr, target_edp_idx: EndpointIdx, payload_edp_ptr: RwLockEndpointPtr,
)
    requires
        pre.inv(),
        edp_idx_valid(target_edp_idx),
        pre.thrd_mp.dom().contains(receiver_thrd_ptr),
        pre.thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.spec_index(target_edp_idx) is None,
        !(pre.thrd_mp.spec_index(receiver_thrd_ptr).view().state is DANGLING),
        pre.edp_mp.dom().contains(payload_edp_ptr),
        {
            let endpoint_owner = pre.edp_mp.spec_index(payload_edp_ptr).view().owning_ctn;
            &&& pre.ctn_mp.dom().contains(endpoint_owner)
            &&& {
                let receiver_container = pre.thrd_mp.spec_index(receiver_thrd_ptr).view().owning_ctn;
                ||| endpoint_owner == receiver_container
                ||| pre.ctn_mp.spec_index(endpoint_owner).view_ghost().subtree_set.view().contains(receiver_container)
            }
        },
        ipc_copy_endpoint_reference_eof_transition_framing(pre, post, receiver_thrd_ptr, target_edp_idx, payload_edp_ptr),
        post.thrd_mp.perms_wf(),
        post.edp_mp.perms_wf(),
    ensures post.inv(),
{
    reveal(ipc_copy_endpoint_reference_eof_transition_framing);
    thread_endpoint_descriptors_wf_endpoint_at(pre.thrd_mp, pre.edp_mp, payload_edp_ptr, receiver_thrd_ptr, target_edp_idx);
    ipc_copy_endpoint_reference_eof_subsystems(pre, post, receiver_thrd_ptr, target_edp_idx, payload_edp_ptr);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    assert(post.process_management_inv()) by {
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        ipc_copy_endpoint_reference_eof_thread_endpoint_descriptors(pre, post, receiver_thrd_ptr, target_edp_idx, payload_edp_ptr);
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_queue_fields(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(container_thread_endpoint_wf); reveal(thread_endpoint_descriptors_wf); reveal(container_endpoint_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
    };
}

/// Closes every kernel invariant after the channel's head waiter is dequeued into transit.
pub(super) proof fn ipc_begin_transit_eof(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, channel_edp_ptr: RwLockEndpointPtr,
)
    requires
        pre.inv(),
        current_thrd_ptr != peer_thrd_ptr,
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state is SENDING || pre.thrd_mp.spec_index(peer_thrd_ptr).view().state is RECEIVING,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(channel_edp_ptr),
        pre.edp_mp.dom().contains(channel_edp_ptr),
        pre.edp_mp.spec_index(channel_edp_ptr).view().queue.len() != 0,
        pre.edp_mp.spec_index(channel_edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        ipc_begin_transit_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, channel_edp_ptr),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
    ensures post.inv(),
{
    reveal(ipc_begin_transit_eof_transition_framing);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { reveal(LinkedList::wf_map); reveal(thread_endpoint_queue_wf); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); reveal(thread_endpoint_queue_wf); reveal(container_thread_endpoint_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
    };
}

/// Closes every kernel invariant after the transit peer is scheduled, from the summary and the
/// thread and scheduler representation facts.
pub(super) proof fn ipc_finish_transit_eof(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, peer_sched_ptr: RwLockSchedulerPtr,
    wake_cpu_id: CpuId, peer_result: RetValueType,
)
    requires
        pre.inv(),
        current_thrd_ptr != peer_thrd_ptr,
        index_valid(NUM_CPUS, wake_cpu_id),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT,
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.sched_mp.spec_index(peer_sched_ptr).owning_ctn == pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn,
        !pre.sched_mp.spec_index(peer_sched_ptr).shard(wake_cpu_id).queue.view().contains(peer_thrd_ptr),
        ipc_finish_transit_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, peer_sched_ptr, wake_cpu_id, peer_result),
        !(pre.cpu_op.view().view()[wake_cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(pre.cpu_op.view(), wake_cpu_id)),
        thread_objects_wf(post.thrd_mp),
        scheduler_objects_wf(post.sched_mp),
    ensures post.inv(),
{
    reveal(ipc_finish_transit_eof_transition_framing);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    assert(post.process_management_inv()) by {
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by {
            container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp);
        };
        assert({
            &&& container_scheduler_wf(post.ctn_mp, post.sched_mp)
            &&& container_thread_wf(post.ctn_mp, post.thrd_mp)
            &&& process_thread_wf(post.prc_mp, post.thrd_mp)
            &&& thread_cpu_wf(post.thrd_mp, post.cpu_arr)
        }) by { reveal(container_scheduler_wf); reveal(container_thread_wf); reveal(process_thread_wf); reveal(thread_cpu_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
            seq_push_implies_contains::<RwLockThreadPtr>();
            reveal(container_scheduler_wf); reveal(thread_scheduler_wf); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_map);
        };
    };
    one_shard_grows_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre, post, peer_sched_ptr, wake_cpu_id);
}
} // verus!
