use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::wake_waiting_reply_caller_spec::wake_waiting_reply_caller_eof_transition_framing;

verus! {
proof fn wake_waiting_reply_caller_eof_memory_management_inv(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
)
    requires
        pre.inv(),
        wake_waiting_reply_caller_eof_transition_framing(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result),
        post.subsystems_inv(),
    ensures post.memory_management_inv(),
{
    reveal(wake_waiting_reply_caller_eof_transition_framing);
    assert(post.memory_management_inv()) by {
        assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { reveal(scheduler_pages_wf); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_pages_wf); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); };
        assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_2m_pages_wf); };
        assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_1g_pages_wf); };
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

proof fn wake_waiting_reply_caller_eof_dangling_chain_end_wf(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
)
    requires
        pre.inv(),
        thrd_ptr != caller_ptr,
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        wake_waiting_reply_caller_eof_transition_framing(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result),
        post.subsystems_inv(),
        thread_caller_callee_wf(post.thrd_mp),
    ensures
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
{
    reveal(wake_waiting_reply_caller_eof_transition_framing);
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
}

/// The cleared caller link and the woken caller keep every call link.
proof fn wake_waiting_reply_caller_eof_call_chain_wf(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
)
    requires
        pre.inv(),
        thrd_ptr != caller_ptr,
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        wake_waiting_reply_caller_eof_transition_framing(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result),
        post.subsystems_inv(),
    ensures
        thread_caller_callee_wf(post.thrd_mp),
{
    reveal(wake_waiting_reply_caller_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
}

/// The woken caller keeps its container and process thread sets.
proof fn wake_waiting_reply_caller_eof_thread_owner_wf(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
)
    requires
        pre.inv(),
        thrd_ptr != caller_ptr,
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        wake_waiting_reply_caller_eof_transition_framing(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result),
        post.subsystems_inv(),
    ensures
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
{
    reveal(wake_waiting_reply_caller_eof_transition_framing);
    assert({
        &&& container_thread_wf(post.ctn_mp, post.thrd_mp)
        &&& process_thread_wf(post.prc_mp, post.thrd_mp)
    }) by { reveal(container_thread_wf); reveal(process_thread_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
}

proof fn wake_waiting_reply_caller_eof_process_management_inv(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
)
    requires
        pre.inv(),
        thrd_ptr != caller_ptr,
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        wake_waiting_reply_caller_eof_transition_framing(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    wake_waiting_reply_caller_eof_call_chain_wf(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result);
    wake_waiting_reply_caller_eof_dangling_chain_end_wf(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result);
    wake_waiting_reply_caller_eof_thread_owner_wf(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result);
    reveal(wake_waiting_reply_caller_eof_transition_framing);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(thread_objects_wf);
            seq_push_implies_contains::<RwLockThreadPtr>();
            reveal(scheduler_objects_wf); reveal(LinkedList::wf_map); reveal(container_thread_wf); reveal(container_scheduler_wf); reveal(thread_scheduler_wf);
        };
    };
}

/// The woken caller and the cleared caller link keep the kernel invariant.
pub(super) proof fn wake_waiting_reply_caller_eof(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
)
    requires
        pre.inv(),
        thrd_ptr != caller_ptr,
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        wake_waiting_reply_caller_eof_transition_framing(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result),
        post.thrd_mp.perms_wf(),
        scheduler_objects_wf(post.sched_mp),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
    ensures post.inv(),
{
    reveal(wake_waiting_reply_caller_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    wake_waiting_reply_caller_eof_memory_management_inv(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result);
    wake_waiting_reply_caller_eof_process_management_inv(pre, post, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result);
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(wake_waiting_reply_caller_eof_transition_framing); one_shard_grows_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre, post, sched_ptr, cpu_id); };
}
} // verus!
