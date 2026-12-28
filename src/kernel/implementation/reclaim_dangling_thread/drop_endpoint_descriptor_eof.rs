use vstd::prelude::*;
use crate::*;

verus! {
/// Clears descriptor `index` of `thrd_ptr` and drops its reference from the still write-held `edp_ptr`; every other
/// kernel field is unchanged.
#[verifier::opaque]
pub(super) open spec fn drop_endpoint_descriptor_eof_transition_framing(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx) -> bool {
    let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    let old_endpoint = pre.edp_mp.spec_index(edp_ptr);
    let new_endpoint = post.edp_mp.spec_index(edp_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& new_thread.is_init()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.view() == (Thread { edp_descriptors: new_thread.view().edp_descriptors, ..old_thread.view() })
    &&& new_thread.view().edp_descriptors.view() == old_thread.view().edp_descriptors.view().update(index as int, None)
    &&& post.edp_mp.unchanged_except(&pre.edp_mp, edp_ptr)
    &&& new_endpoint.is_init()
    &&& new_endpoint.locking_thread() == old_endpoint.locking_thread()
    &&& new_endpoint.being_killed() == old_endpoint.being_killed()
    &&& new_endpoint.killer_info() == old_endpoint.killer_info()
    &&& new_endpoint.view_rodata() == old_endpoint.view_rodata()
    &&& new_endpoint.view_ghost() == old_endpoint.view_ghost()
    &&& new_endpoint.view() == (Endpoint { rf_counter: new_endpoint.view().rf_counter, owning_thrds: new_endpoint.view().owning_thrds, ..old_endpoint.view() })
    &&& new_endpoint.view().rf_counter == old_endpoint.view().rf_counter - 1
    &&& new_endpoint.view().owning_thrds.view() == old_endpoint.view().owning_thrds.view().remove((thrd_ptr, index))
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, edp_idx: EndpointIdx|
        #![trigger post.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, edp_idx))]
        post.edp_mp.dom().contains(e) && post.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, edp_idx))
            ==> pre.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, edp_idx))
}

/// The cleared descriptor and the dropped endpoint reference keep the thread-endpoint reference relation.
proof fn drop_endpoint_descriptor_eof_thread_endpoint_descriptors(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx)
    requires
        pre.inv(),
        drop_endpoint_descriptor_eof_transition_framing(pre, post, thrd_ptr, edp_ptr, index),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((thrd_ptr, index)),
        post.thrd_mp.spec_index(thrd_ptr).inv(),
    ensures thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
{
    reveal(drop_endpoint_descriptor_eof_transition_framing);
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); };
}

/// The cleared descriptor and the dropped endpoint reference keep the kernel invariant.
pub(super) proof fn drop_endpoint_descriptor_eof(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx)
    requires
        pre.inv(),
        drop_endpoint_descriptor_eof_transition_framing(pre, post, thrd_ptr, edp_ptr, index),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((thrd_ptr, index)),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(thrd_ptr).inv(),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        post.edp_mp.perms_wf(),
        post.edp_mp.spec_index(edp_ptr).inv(),
        post.edp_mp.spec_index(edp_ptr).locking_thread() is Write,
    ensures post.inv(),
{
    reveal(drop_endpoint_descriptor_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
        assert(endpoint_objects_wf(post.edp_mp)) by { reveal(endpoint_objects_wf); };
    };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    assert(post.process_management_inv()) by {
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        drop_endpoint_descriptor_eof_thread_endpoint_descriptors(pre, post, thrd_ptr, edp_ptr, index);
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_queue_fields(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(container_thread_endpoint_wf); reveal(thread_endpoint_descriptors_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
    };
}
} // verus!
