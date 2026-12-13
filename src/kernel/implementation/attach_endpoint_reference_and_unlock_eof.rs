use vstd::prelude::*;
use crate::*;

verus! {
/// Writes `edp_ptr` into descriptor 0 of the write-held thread and records the reference on the write-held
/// endpoint; no other object changes.
#[verifier::opaque]
pub open spec fn attach_endpoint_reference_and_unlock_eof_transition_framing(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr) -> bool {
    let thread_before = pre.thrd_mp.spec_index(thrd_ptr);
    let thread_after = post.thrd_mp.spec_index(thrd_ptr);
    let endpoint_before = pre.ep_mp.spec_index(edp_ptr);
    let endpoint_after = post.ep_mp.spec_index(edp_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& post.ep_mp.unchanged_except(&pre.ep_mp, edp_ptr)
    &&& thread_after.is_init()
    &&& thread_after.view_rodata() == thread_before.view_rodata()
    &&& thread_after.view_ghost() == thread_before.view_ghost()
    &&& thread_after.locking_thread() == thread_before.locking_thread()
    &&& thread_after.being_killed() == thread_before.being_killed()
    &&& thread_after.killer_info() == thread_before.killer_info()
    &&& thread_after.view() == (Thread { endpoint_descriptors: thread_after.view().endpoint_descriptors, ..thread_before.view() })
    &&& thread_after.view().endpoint_descriptors.wf()
    &&& thread_after.view().endpoint_descriptors.view() =~= thread_before.view().endpoint_descriptors.view().update(0, Some(edp_ptr))
    &&& endpoint_after.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.killer_info() == endpoint_before.killer_info()
    &&& endpoint_after.view() == (Endpoint { rf_counter: endpoint_after.view().rf_counter, owning_threads: endpoint_after.view().owning_threads, ..endpoint_before.view() })
    &&& endpoint_after.view().rf_counter == endpoint_before.view().rf_counter + 1
    &&& endpoint_after.view().owning_threads.view() =~= endpoint_before.view().owning_threads.view().insert((thrd_ptr, 0))
}

proof fn attach_endpoint_reference_and_unlock_eof_thread_objects_wf(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr)
    requires
        pre.inv(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED,
        pre.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) is None,
        pre.ep_mp.dom().contains(edp_ptr),
        {
            ||| pre.ep_mp.spec_index(edp_ptr).view().owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container
            ||| pre.ctn_mp.spec_index(pre.ep_mp.spec_index(edp_ptr).view().owning_container).view_ghost().subtree_set.view().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_container)
        },
        attach_endpoint_reference_and_unlock_eof_transition_framing(pre, post, thrd_ptr, edp_ptr),
        post.thrd_mp.perms_wf(),
        post.ep_mp.perms_wf(),
    ensures thread_objects_wf(post.thrd_mp),
{
    reveal(attach_endpoint_reference_and_unlock_eof_transition_framing);
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
        reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
}

proof fn attach_endpoint_reference_and_unlock_eof_thread_endpoint_descriptors_wf(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr)
    requires
        pre.inv(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED,
        pre.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) is None,
        pre.ep_mp.dom().contains(edp_ptr),
        {
            ||| pre.ep_mp.spec_index(edp_ptr).view().owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container
            ||| pre.ctn_mp.spec_index(pre.ep_mp.spec_index(edp_ptr).view().owning_container).view_ghost().subtree_set.view().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_container)
        },
        attach_endpoint_reference_and_unlock_eof_transition_framing(pre, post, thrd_ptr, edp_ptr),
        post.thrd_mp.perms_wf(),
        post.ep_mp.perms_wf(),
    ensures thread_endpoint_descriptors_wf(post.thrd_mp, post.ep_mp),
{
    reveal(attach_endpoint_reference_and_unlock_eof_transition_framing); thread_endpoint_descriptors_wf_endpoint_at(pre.thrd_mp, pre.ep_mp, edp_ptr, thrd_ptr, 0);
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.ep_mp)) by {
        assert forall|t_ptr: RwLockThreadPtr, edp_idx: EndpointIdx| #![trigger post.thrd_mp.spec_index(t_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int)]
            post.thrd_mp.dom().contains(t_ptr) && edp_idx_valid(edp_idx) && post.thrd_mp.spec_index(t_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int) is Some implies ({
            let e_ptr = post.thrd_mp.spec_index(t_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int).unwrap();
            &&& post.ep_mp.dom().contains(e_ptr)
            &&& post.ep_mp.spec_index(e_ptr).view().owning_threads.view().contains((t_ptr, edp_idx))
        }) by { thread_endpoint_descriptors_wf_thread_at(pre.thrd_mp, pre.ep_mp, t_ptr, edp_idx); };
        assert forall|e_ptr: RwLockEndpointPtr, t_ptr: RwLockThreadPtr, edp_idx: EndpointIdx| #![trigger post.ep_mp.spec_index(e_ptr).view().owning_threads.view().contains((t_ptr, edp_idx))]
            post.ep_mp.dom().contains(e_ptr) && post.ep_mp.spec_index(e_ptr).view().owning_threads.view().contains((t_ptr, edp_idx)) implies ({
            &&& post.thrd_mp.dom().contains(t_ptr)
            &&& edp_idx_valid(edp_idx)
            &&& post.thrd_mp.spec_index(t_ptr).view().endpoint_descriptors.view().spec_index(edp_idx as int) == Some(e_ptr)
        }) by { thread_endpoint_descriptors_wf_endpoint_at(pre.thrd_mp, pre.ep_mp, e_ptr, t_ptr, edp_idx); };
        reveal(thread_endpoint_descriptors_wf);
    };
}

/// Closes every kernel invariant after descriptor 0 of the scheduled thread is bound to the endpoint.
pub(super) proof fn attach_endpoint_reference_and_unlock_eof(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr)
    requires
        pre.inv(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED,
        pre.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) is None,
        pre.ep_mp.dom().contains(edp_ptr),
        {
            ||| pre.ep_mp.spec_index(edp_ptr).view().owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container
            ||| pre.ctn_mp.spec_index(pre.ep_mp.spec_index(edp_ptr).view().owning_container).view_ghost().subtree_set.view().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_container)
        },
        attach_endpoint_reference_and_unlock_eof_transition_framing(pre, post, thrd_ptr, edp_ptr),
        post.thrd_mp.perms_wf(),
        post.ep_mp.perms_wf(),
    ensures post.inv(),
{
    reveal(attach_endpoint_reference_and_unlock_eof_transition_framing);
    thread_endpoint_descriptors_wf_endpoint_at(pre.thrd_mp, pre.ep_mp, edp_ptr, thrd_ptr, 0);
    assert(post.subsystems_inv()) by {
        attach_endpoint_reference_and_unlock_eof_thread_objects_wf(pre, post, thrd_ptr, edp_ptr);
        assert(endpoint_objects_wf(post.ep_mp)) by { reveal(endpoint_objects_wf); };
        reveal(KernelK::default_pagetable_wf);
    };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    assert(post.process_management_inv()) by {
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_cnt_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by { thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp); };
        assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.ep_mp, post.ep_mp); };
        attach_endpoint_reference_and_unlock_eof_thread_endpoint_descriptors_wf(pre, post, thrd_ptr, edp_ptr);
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp)) by { thread_endpoint_queue_wf_preserved_for_queue_fields(pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { reveal(container_thread_endpoint_wf); reveal(thread_endpoint_descriptors_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
    };
}
} // verus!
