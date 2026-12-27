use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_transition_spec::{ipc_block_current_eof_transition_framing, ipc_schedule_waiting_peer_eof_transition_framing};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_dispatch::running_thread_not_in_endpoint_queue;

verus! {
proof fn ipc_block_current_eof_subsystems(
    pre: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, default_cr3: PageTableRoot,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        waiting_state.is_endpoint_waiting(),
        payload.wf(),
        waiting_state is RECEIVING_CALL ==> pre.thrd_mp.spec_index(current_thrd_ptr).view().caller is None,
        !pre.edp_mp.spec_index(edp_ptr).view().queue.view().contains(current_thrd_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.len() == 0 || match pre.edp_mp.spec_index(edp_ptr).view().queue_state {
                EndpointState::SEND => waiting_state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => waiting_state.is_endpoint_receive_waiting(),
            },
        pre.cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() == pre.edp_mp.spec_index(edp_ptr).view().queue.length,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        default_cr3 == pre.dflt_pt.view().cr3,
        ipc_block_current_eof_transition_framing(pre, post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
    ensures post.subsystems_inv(),
{
    reveal(ipc_block_current_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert({
            &&& cpu_array_wf(post.cpu_arr, post.dflt_pt.view())
            &&& thread_objects_wf(post.thrd_mp)
            &&& endpoint_objects_wf(post.edp_mp)
        }) by { reveal(cpu_array_wf); reveal(thread_objects_wf); };
        reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf);
    };
}

proof fn ipc_block_current_eof_memory(
    pre: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, default_cr3: PageTableRoot,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        waiting_state.is_endpoint_waiting(),
        payload.wf(),
        waiting_state is RECEIVING_CALL ==> pre.thrd_mp.spec_index(current_thrd_ptr).view().caller is None,
        !pre.edp_mp.spec_index(edp_ptr).view().queue.view().contains(current_thrd_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.len() == 0 || match pre.edp_mp.spec_index(edp_ptr).view().queue_state {
                EndpointState::SEND => waiting_state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => waiting_state.is_endpoint_receive_waiting(),
            },
        pre.cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() == pre.edp_mp.spec_index(edp_ptr).view().queue.length,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        default_cr3 == pre.dflt_pt.view().cr3,
        ipc_block_current_eof_transition_framing(pre, post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
    ensures post.memory_management_inv(),
{
    reveal(ipc_block_current_eof_transition_framing);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
}

/// The blocked caller and its idled cpu leave the cpu relations closed.
proof fn ipc_block_current_eof_cpu_wf(
    pre: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, default_cr3: PageTableRoot,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        waiting_state.is_endpoint_waiting(),
        payload.wf(),
        waiting_state is RECEIVING_CALL ==> pre.thrd_mp.spec_index(current_thrd_ptr).view().caller is None,
        !pre.edp_mp.spec_index(edp_ptr).view().queue.view().contains(current_thrd_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.len() == 0 || match pre.edp_mp.spec_index(edp_ptr).view().queue_state {
                EndpointState::SEND => waiting_state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => waiting_state.is_endpoint_receive_waiting(),
            },
        pre.cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() == pre.edp_mp.spec_index(edp_ptr).view().queue.length,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        default_cr3 == pre.dflt_pt.view().cr3,
        ipc_block_current_eof_transition_framing(pre, post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
        post.subsystems_inv(),
    ensures
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(ipc_block_current_eof_transition_framing);
    assert({
        &&& container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)
        &&& process_cpu_wf(post.prc_mp, post.cpu_arr)
        &&& thread_cpu_wf(post.thrd_mp, post.cpu_arr)
    }) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
}

proof fn ipc_block_current_eof_process_management_inv(
    pre: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, default_cr3: PageTableRoot,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        waiting_state.is_endpoint_waiting(),
        payload.wf(),
        waiting_state is RECEIVING_CALL ==> pre.thrd_mp.spec_index(current_thrd_ptr).view().caller is None,
        !pre.edp_mp.spec_index(edp_ptr).view().queue.view().contains(current_thrd_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.len() == 0 || match pre.edp_mp.spec_index(edp_ptr).view().queue_state {
                EndpointState::SEND => waiting_state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => waiting_state.is_endpoint_receive_waiting(),
            },
        pre.cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() == pre.edp_mp.spec_index(edp_ptr).view().queue.length,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        default_cr3 == pre.dflt_pt.view().cr3,
        ipc_block_current_eof_transition_framing(pre, post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(ipc_block_current_eof_transition_framing);
    ipc_block_current_eof_cpu_wf(pre, post, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert({
            &&& container_endpoint_wf(post.ctn_mp, post.edp_mp)
            &&& thread_caller_callee_wf(post.thrd_mp)
        }) by { reveal(container_endpoint_wf); reveal(thread_caller_callee_wf); };
        assert({
            &&& thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)
            &&& container_thread_wf(post.ctn_mp, post.thrd_mp)
            &&& process_thread_wf(post.prc_mp, post.thrd_mp)
        }) by { reveal(thread_scheduler_wf); reveal(container_thread_wf); reveal(process_thread_wf); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { seq_push_implies_contains::<RwLockThreadPtr>(); reveal(thread_endpoint_queue_wf); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(container_endpoint_wf); reveal(thread_endpoint_descriptors_wf); reveal(container_thread_endpoint_wf); };
    };
}

/// Closes every kernel invariant after the caller blocks on the endpoint and its cpu idles on the default page table.
pub(super) proof fn ipc_block_current_eof(
    pre: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, default_cr3: PageTableRoot,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        waiting_state.is_endpoint_waiting(),
        payload.wf(),
        waiting_state is RECEIVING_CALL ==> pre.thrd_mp.spec_index(current_thrd_ptr).view().caller is None,
        !pre.edp_mp.spec_index(edp_ptr).view().queue.view().contains(current_thrd_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.len() == 0 || match pre.edp_mp.spec_index(edp_ptr).view().queue_state {
                EndpointState::SEND => waiting_state.is_endpoint_send_waiting(),
                EndpointState::RECEIVE => waiting_state.is_endpoint_receive_waiting(),
            },
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() == pre.edp_mp.spec_index(edp_ptr).view().queue.length,
        pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() is Write,
        default_cr3 == pre.dflt_pt.view().cr3,
        ipc_block_current_eof_transition_framing(pre, post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        post.cpu_arr.inv(),
        post.cpu_tlb.inv(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
    ensures post.inv(),
{
    assert(!pre.cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); };
    reveal(ipc_block_current_eof_transition_framing);
    ipc_block_current_eof_subsystems(pre, post, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3);
    ipc_block_current_eof_memory(pre, post, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3);
    ipc_block_current_eof_process_management_inv(pre, post, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, default_cr3);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); store_buffers_empty_in_step_or_off_at(pre.cpu_op.view(), cpu_id);
    };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(ipc_block_current_eof_transition_framing); cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()); halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post); };
}

/// The cpu and emptied-thread relations close after the transition.
proof fn ipc_schedule_waiting_peer_eof_cpu_wf(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, peer_result: RetValueType, thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, wake_cpu_id),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_schedule_waiting_peer_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        scheduler_objects_wf(post.sched_mp),
    ensures
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(ipc_schedule_waiting_peer_eof_transition_framing);
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert({
        &&& container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)
        &&& process_cpu_wf(post.prc_mp, post.cpu_arr)
        &&& thread_cpu_wf(post.thrd_mp, post.cpu_arr)
    }) by { reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
}

/// The endpoint queue, descriptor, reference-counter, and call-link relations close after the transition.
proof fn ipc_schedule_waiting_peer_eof_endpoint_wf(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, peer_result: RetValueType, thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, wake_cpu_id),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_schedule_waiting_peer_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        scheduler_objects_wf(post.sched_mp),
    ensures
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        thread_caller_callee_wf(post.thrd_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
{
    reveal(ipc_schedule_waiting_peer_eof_transition_framing);
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_objects_wf); thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
    assert({
        &&& container_endpoint_wf(post.ctn_mp, post.edp_mp)
        &&& thread_caller_callee_wf(post.thrd_mp)
    }) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by {
        seq_skip_one_implies_contains_and_index_shift::<RwLockThreadPtr>(); reveal(endpoint_objects_wf); reveal(LinkedList::wf_value_list); reveal(LinkedList::value_list_unique); reveal(thread_endpoint_queue_wf);
    };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by {
        reveal(container_endpoint_wf); reveal(thread_endpoint_descriptors_wf); reveal(thread_endpoint_queue_wf); container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp);
    };
}

pub(super) proof fn ipc_schedule_waiting_peer_eof_process(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, peer_result: RetValueType, thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, wake_cpu_id),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_schedule_waiting_peer_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        scheduler_objects_wf(post.sched_mp),
    ensures
        post.process_management_inv(),
{
    reveal(ipc_schedule_waiting_peer_eof_transition_framing);
    ipc_schedule_waiting_peer_eof_cpu_wf(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id);
    ipc_schedule_waiting_peer_eof_endpoint_wf(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert({
            &&& container_scheduler_wf(post.ctn_mp, post.sched_mp)
            &&& container_thread_wf(post.ctn_mp, post.thrd_mp)
            &&& process_thread_wf(post.prc_mp, post.thrd_mp)
        }) by { reveal(container_scheduler_wf); reveal(container_thread_wf); reveal(process_thread_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
            seq_push_implies_contains::<RwLockThreadPtr>();
            reveal(scheduler_objects_wf); reveal(LinkedList::wf_map); reveal(container_scheduler_wf); reveal(thread_scheduler_wf);
        };
    };
}

pub(super) proof fn ipc_schedule_waiting_peer_eof(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, peer_result: RetValueType, thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, wake_cpu_id),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.sched_mp.dom().contains(peer_sched_ptr),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().len() > 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        !pre.sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr()),
        ipc_schedule_waiting_peer_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id),
        thread_objects_wf(post.thrd_mp),
        endpoint_objects_wf(post.edp_mp),
        scheduler_objects_wf(post.sched_mp),
        !(post.cpu_op.view().view()[wake_cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), wake_cpu_id)),
    ensures post.inv(),
{
    reveal(ipc_schedule_waiting_peer_eof_transition_framing);
    cpu_op_unchanged_or_wake_raised_implies_cpu_op_conjuncts(pre, post, wake_cpu_id);
    ipc_schedule_waiting_peer_eof_process(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_thread_endpoint_memory_fields(pre, post); };
    wake_raised_and_two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved(pre, post, peer_sched_ptr, wake_cpu_id, wake_cpu_id);
}

/// Records the rendezvous step fields between the syscall's snapshot and the scheduled state.
pub(super) proof fn ipc_schedule_waiting_peer_eof_rendezvous_fields(
    snapshot: KernelK, pre: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr,
    peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, waiting_state: ThreadState,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, peer_result: RetValueType, thread_id: LockThreadId,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(current_thrd_ptr),
        pre.thrd_mp.dom().contains(peer_thrd_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        pre.edp_mp.spec_index(edp_ptr).view().queue.len() != 0,
        pre.edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
        edp_idx_valid(edp_idx),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
        waiting_state.is_endpoint_waiting(),
        (pre.edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != waiting_state.is_endpoint_send_waiting(),
        wake_cpu_id == if pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn == pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn { cpu_id } else { pre.thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu },
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        ipc_schedule_waiting_peer_eof_transition_framing(pre, post, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, peer_result, thread_id),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&snapshot, &pre),
        kernel_endpoint_nonlock_fields_unchanged(snapshot.edp_mp, pre.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&snapshot, &pre),
        pre.irt.view().owners() == snapshot.irt.view().owners(),
        pre.irt.view().iommu_roots() == snapshot.irt.view().iommu_roots(),
        pre.cpu_tlb.view() == snapshot.cpu_tlb.view(),
        pre.cpu_tlb.structure_caches() == snapshot.cpu_tlb.structure_caches(),
        pre.iommu_tlb.view() == snapshot.iommu_tlb.view(),
        pre.cpu_set_mp == snapshot.cpu_set_mp,
        snapshot.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        snapshot.thrd_mp.dom().contains(current_thrd_ptr) ==> snapshot.thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
        snapshot.edp_mp.dom().contains(edp_ptr) ==> snapshot.edp_mp.spec_index(edp_ptr).locking_thread() is None,
        snapshot.thrd_mp.dom().contains(peer_thrd_ptr) ==> snapshot.thrd_mp.spec_index(peer_thrd_ptr).locking_thread() is None,
    ensures kernel_ipc_rendezvous_fields(&snapshot, &post, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, None, None),
{
    reveal(ipc_schedule_waiting_peer_eof_transition_framing);
    running_thread_not_in_endpoint_queue(&pre, edp_ptr, current_thrd_ptr);
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, current_thrd_ptr); container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, peer_thrd_ptr);
    reveal(kernel_ipc_rendezvous_fields); reveal(container_scheduler_wf); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
    reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
    reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(kernel_endpoint_nonlock_fields_unchanged);
}
} // verus!
