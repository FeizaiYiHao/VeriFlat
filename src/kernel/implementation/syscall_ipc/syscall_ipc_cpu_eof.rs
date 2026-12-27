use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_cpu_spec::ipc_cpu_rendezvous_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_dispatch::running_thread_not_in_endpoint_queue;

verus! {
/// The cpu and emptied-thread relations close after the transition.
proof fn ipc_cpu_rendezvous_eof_cpu_wf(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType,
    thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, transfer_cpu_id),
        current_thrd_ptr != peer_thrd_ptr,
        source_container != target_container,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn != pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
        index_valid(NUM_CPUS, wake_cpu_id),
        wake_cpu_id == pre.thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu,
        source_cpu_set != target_cpu_set,
        pre.ctn_mp.dom().contains(source_container),
        pre.ctn_mp.dom().contains(target_container),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.cpu_set_mp.dom().contains(source_cpu_set),
        pre.cpu_set_mp.dom().contains(target_cpu_set),
        !pre.cpu_set_mp.spec_index(source_cpu_set).being_killed() && !pre.cpu_set_mp.spec_index(target_cpu_set).being_killed(),
        pre.ctn_mp.spec_index(source_container).view_rodata().view().cpu_set == source_cpu_set,
        pre.ctn_mp.spec_index(target_container).view_rodata().view().cpu_set == target_cpu_set,
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        transferred ==> {
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
            &&& !pre.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == source_container
        },
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_cpu_rendezvous_eof_transition_framing(pre, post, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id),
        post.subsystems_inv(),
    ensures
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(ipc_cpu_rendezvous_eof_transition_framing);
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
}

/// The endpoint queue, descriptor, reference-counter, and call-link relations close after the transition.
proof fn ipc_cpu_rendezvous_eof_endpoint_wf(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType,
    thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, transfer_cpu_id),
        current_thrd_ptr != peer_thrd_ptr,
        source_container != target_container,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn != pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
        index_valid(NUM_CPUS, wake_cpu_id),
        wake_cpu_id == pre.thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu,
        source_cpu_set != target_cpu_set,
        pre.ctn_mp.dom().contains(source_container),
        pre.ctn_mp.dom().contains(target_container),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.cpu_set_mp.dom().contains(source_cpu_set),
        pre.cpu_set_mp.dom().contains(target_cpu_set),
        pre.ctn_mp.spec_index(source_container).view_rodata().view().cpu_set == source_cpu_set,
        pre.ctn_mp.spec_index(target_container).view_rodata().view().cpu_set == target_cpu_set,
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        transferred ==> {
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
            &&& !pre.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == source_container
        },
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_cpu_rendezvous_eof_transition_framing(pre, post, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id),
        post.subsystems_inv(),
    ensures
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        thread_caller_callee_wf(post.thrd_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
{
    reveal(ipc_cpu_rendezvous_eof_transition_framing);
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
    assert({
        &&& container_endpoint_wf(post.ctn_mp, post.edp_mp)
        &&& thread_caller_callee_wf(post.thrd_mp)
    }) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { seq_skip_one_implies_contains_and_index_shift::<RwLockThreadPtr>(); reveal(endpoint_objects_wf); reveal(LinkedList::wf_value_list); reveal(LinkedList::value_list_unique); reveal(thread_endpoint_queue_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
}

proof fn ipc_cpu_rendezvous_eof_process_management_inv(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType,
    thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, transfer_cpu_id),
        current_thrd_ptr != peer_thrd_ptr,
        source_container != target_container,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn != pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
        index_valid(NUM_CPUS, wake_cpu_id),
        wake_cpu_id == pre.thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu,
        source_cpu_set != target_cpu_set,
        pre.ctn_mp.dom().contains(source_container),
        pre.ctn_mp.dom().contains(target_container),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.cpu_set_mp.dom().contains(source_cpu_set),
        pre.cpu_set_mp.dom().contains(target_cpu_set),
        !pre.cpu_set_mp.spec_index(source_cpu_set).being_killed() && !pre.cpu_set_mp.spec_index(target_cpu_set).being_killed(),
        pre.ctn_mp.spec_index(source_container).view_rodata().view().cpu_set == source_cpu_set,
        pre.ctn_mp.spec_index(target_container).view_rodata().view().cpu_set == target_cpu_set,
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        transferred ==> {
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
            &&& !pre.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == source_container
        },
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_cpu_rendezvous_eof_transition_framing(pre, post, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id),
        post.subsystems_inv(),
        transferred ==> thread_id != transfer_cpu_id,
    ensures post.process_management_inv(),
{
    reveal(ipc_cpu_rendezvous_eof_transition_framing);
    ipc_cpu_rendezvous_eof_cpu_wf(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id);
    ipc_cpu_rendezvous_eof_endpoint_wf(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert({
            &&& container_scheduler_wf(post.ctn_mp, post.sched_mp)
            &&& container_thread_wf(post.ctn_mp, post.thrd_mp)
            &&& process_thread_wf(post.prc_mp, post.thrd_mp)
        }) by { reveal(container_scheduler_wf); reveal(container_thread_wf); reveal(process_thread_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(thread_objects_wf);
            seq_push_implies_contains::<RwLockThreadPtr>();
            reveal(scheduler_objects_wf); reveal(LinkedList::wf_map); reveal(container_thread_wf); reveal(container_scheduler_wf); reveal(thread_scheduler_wf);
        };
    };
}

proof fn ipc_cpu_rendezvous_eof_memory_management_inv(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType,
    thread_id: LockThreadId,
)
    requires
        pre.inv(),
        ipc_cpu_rendezvous_eof_transition_framing(pre, post, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id),
        post.subsystems_inv(),
    ensures post.memory_management_inv(),
{
    hide(Seq::contains);
    reveal(ipc_cpu_rendezvous_eof_transition_framing);
    assert(post.memory_management_inv()) by {
        assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
        assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); };
        assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
            container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
            unchanged_members_implies_thread_effective_quota_4k_fold_sum_eq_forall();
            unchanged_thread_pending_4k_implies_per_container_pending_4k_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
            container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
            unchanged_members_implies_thread_effective_quota_2m_fold_sum_eq_forall();
            unchanged_thread_pending_2m_implies_per_container_pending_2m_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
            reveal(container_allocator_quota_sum_1g_wf); reveal(container_thread_wf);
            unchanged_members_implies_thread_effective_quota_1g_fold_sum_eq_forall();
            unchanged_thread_pending_1g_implies_per_container_pending_1g_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
    };
}

/// The rendezvous fields of the step and the scheduler-shard push close after the transition.
proof fn ipc_cpu_rendezvous_eof_rendezvous_fields(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType,
    thread_id: LockThreadId, snapshot: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, edp_idx: EndpointIdx, waiting_state: ThreadState,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, transfer_cpu_id),
        current_thrd_ptr != peer_thrd_ptr,
        source_container != target_container,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn != pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
        index_valid(NUM_CPUS, wake_cpu_id),
        wake_cpu_id == pre.thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu,
        source_cpu_set != target_cpu_set,
        pre.ctn_mp.dom().contains(source_container),
        pre.ctn_mp.dom().contains(target_container),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.cpu_set_mp.dom().contains(source_cpu_set),
        pre.cpu_set_mp.dom().contains(target_cpu_set),
        !pre.cpu_set_mp.spec_index(source_cpu_set).being_killed() && !pre.cpu_set_mp.spec_index(target_cpu_set).being_killed(),
        pre.ctn_mp.spec_index(source_container).view_rodata().view().cpu_set == source_cpu_set,
        pre.ctn_mp.spec_index(target_container).view_rodata().view().cpu_set == target_cpu_set,
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        transferred ==> {
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
            &&& !pre.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == source_container
        },
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_cpu_rendezvous_eof_transition_framing(pre, post, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id),
        post.sched_mp.spec_index(peer_sched_ptr).shards.inv(),
        post.sched_mp.spec_index(peer_sched_ptr).shard(wake_cpu_id).queue.wf(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&snapshot, &pre),
        kernel_endpoint_nonlock_fields_unchanged(snapshot.edp_mp, pre.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&snapshot, &pre),
        pre.irt.view().owners() == snapshot.irt.view().owners(),
        pre.irt.view().iommu_roots() == snapshot.irt.view().iommu_roots(),
        pre.cpu_tlb.view() == snapshot.cpu_tlb.view(),
        pre.cpu_tlb.structure_caches() == snapshot.cpu_tlb.structure_caches(),
        pre.iommu_tlb.view() == snapshot.iommu_tlb.view(),
        snapshot.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        snapshot.thrd_mp.dom().contains(current_thrd_ptr) ==> snapshot.thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
        snapshot.edp_mp.dom().contains(edp_ptr) ==> snapshot.edp_mp.spec_index(edp_ptr).locking_thread() is None,
        snapshot.thrd_mp.dom().contains(peer_thrd_ptr) ==> snapshot.thrd_mp.spec_index(peer_thrd_ptr).locking_thread() is None,
        transferred ==> snapshot.cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        edp_idx_valid(edp_idx),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
        waiting_state is SENDING || waiting_state is RECEIVING,
        (pre.edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != (waiting_state is SENDING),
        (cpu_transfer is Some) == transferred,
        cpu_transfer is Some ==> {
            &&& cpu_transfer.unwrap().0 == transfer_cpu_id
            &&& pre.thrd_mp.dom().contains(cpu_transfer.unwrap().1)
            &&& pre.thrd_mp.spec_index(cpu_transfer.unwrap().1).view().owning_ctn == target_container
        },
    ensures kernel_ipc_rendezvous_fields(&snapshot, &post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, None),
{
    reveal(ipc_cpu_rendezvous_eof_transition_framing);
    assert(scheduler_shards_of(post.sched_mp.spec_index(peer_sched_ptr)) =~= scheduler_shards_of(pre.sched_mp.spec_index(peer_sched_ptr)).update(wake_cpu_id as int, scheduler_shards_of(pre.sched_mp.spec_index(peer_sched_ptr))[wake_cpu_id as int].push(peer_thrd_ptr))) by {
        reveal(scheduler_shards_of);
    };
    assert(kernel_ipc_rendezvous_fields(&snapshot, &post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, None)) by {
        running_thread_not_in_endpoint_queue(&pre, edp_ptr, current_thrd_ptr);
        reveal(kernel_ipc_rendezvous_fields); reveal(container_scheduler_wf);
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
        reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
        reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(kernel_endpoint_nonlock_fields_unchanged);
    };
}

pub(super) proof fn ipc_cpu_rendezvous_eof(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType,
    thread_id: LockThreadId, snapshot: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, edp_idx: EndpointIdx, waiting_state: ThreadState,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, transfer_cpu_id),
        current_thrd_ptr != peer_thrd_ptr,
        source_container != target_container,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn != pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
        index_valid(NUM_CPUS, wake_cpu_id),
        wake_cpu_id == pre.thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu,
        source_cpu_set != target_cpu_set,
        pre.ctn_mp.dom().contains(source_container),
        pre.ctn_mp.dom().contains(target_container),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.cpu_set_mp.dom().contains(source_cpu_set),
        pre.cpu_set_mp.dom().contains(target_cpu_set),
        !pre.cpu_set_mp.spec_index(source_cpu_set).being_killed() && !pre.cpu_set_mp.spec_index(target_cpu_set).being_killed(),
        pre.ctn_mp.spec_index(source_container).view_rodata().view().cpu_set == source_cpu_set,
        pre.ctn_mp.spec_index(target_container).view_rodata().view().cpu_set == target_cpu_set,
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        transferred ==> {
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
            &&& !pre.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& pre.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == source_container
        },
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_cpu_rendezvous_eof_transition_framing(pre, post, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id),
        post.cpu_arr.inv(),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.wf(),
        post.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.wf(),
        post.edp_mp.spec_index(edp_ptr).view().queue.wf(),
        post.sched_mp.perms_wf(),
        post.sched_mp.spec_index(peer_sched_ptr).shards.inv(),
        post.sched_mp.spec_index(peer_sched_ptr).shard(wake_cpu_id).queue.wf(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&snapshot, &pre),
        kernel_endpoint_nonlock_fields_unchanged(snapshot.edp_mp, pre.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&snapshot, &pre),
        pre.irt.view().owners() == snapshot.irt.view().owners(),
        pre.irt.view().iommu_roots() == snapshot.irt.view().iommu_roots(),
        pre.cpu_tlb.view() == snapshot.cpu_tlb.view(),
        pre.cpu_tlb.structure_caches() == snapshot.cpu_tlb.structure_caches(),
        pre.iommu_tlb.view() == snapshot.iommu_tlb.view(),
        snapshot.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        snapshot.thrd_mp.dom().contains(current_thrd_ptr) ==> snapshot.thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
        snapshot.edp_mp.dom().contains(edp_ptr) ==> snapshot.edp_mp.spec_index(edp_ptr).locking_thread() is None,
        snapshot.thrd_mp.dom().contains(peer_thrd_ptr) ==> snapshot.thrd_mp.spec_index(peer_thrd_ptr).locking_thread() is None,
        transferred ==> snapshot.cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        edp_idx_valid(edp_idx),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
        waiting_state is SENDING || waiting_state is RECEIVING,
        (pre.edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != (waiting_state is SENDING),
        (cpu_transfer is Some) == transferred,
        cpu_transfer is Some ==> {
            &&& cpu_transfer.unwrap().0 == transfer_cpu_id
            &&& pre.thrd_mp.dom().contains(cpu_transfer.unwrap().1)
            &&& pre.thrd_mp.spec_index(cpu_transfer.unwrap().1).view().owning_ctn == target_container
        },
        transferred ==> thread_id != transfer_cpu_id,
        !(post.cpu_op.view().view()[wake_cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), wake_cpu_id)),
    ensures
        post.inv(),
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) && (!transferred || i != transfer_cpu_id) ==> post.cpu_arr.spec_index(i) == pre.cpu_arr.spec_index(i),
        kernel_ipc_rendezvous_fields(&snapshot, &post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, None),
{
    reveal(ipc_cpu_rendezvous_eof_transition_framing);
    cpu_op_unchanged_or_wake_raised_implies_cpu_op_conjuncts(pre, post, wake_cpu_id);
    assert(post.subsystems_inv()) by {
        assert({
            &&& thread_objects_wf(post.thrd_mp)
            &&& endpoint_objects_wf(post.edp_mp)
            &&& scheduler_objects_wf(post.sched_mp)
        }) by {
            reveal(thread_objects_wf); reveal(endpoint_objects_wf); reveal(scheduler_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked);
            reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
        reveal(cpu_set_objects_wf); reveal(cpu_array_wf); reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf);
    };
    ipc_cpu_rendezvous_eof_memory_management_inv(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id);
    ipc_cpu_rendezvous_eof_process_management_inv(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result, thread_id);
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { if transferred { cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, transfer_cpu_id); } wake_raised_and_two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved(pre, post, peer_sched_ptr, wake_cpu_id, wake_cpu_id); };
    assert(post.inv()) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
        reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf);
    };
    ipc_cpu_rendezvous_eof_rendezvous_fields(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set, transfer_cpu_id, transferred, peer_result,
        thread_id, snapshot, cpu_id, prc_ptr, edp_idx, waiting_state, cpu_transfer);
}
}
