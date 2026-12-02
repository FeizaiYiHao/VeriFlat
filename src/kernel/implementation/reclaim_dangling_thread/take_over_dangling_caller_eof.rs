use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::take_over_dangling_caller_spec::take_over_dangling_caller_eof_transition_framing;

verus! {
proof fn take_over_dangling_caller_eof_memory_management_inv(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        take_over_dangling_caller_eof_transition_framing(pre, post, thrd_ptr, dangling_ptr),
        post.subsystems_inv(),
    ensures post.memory_management_inv(),
{
    reveal(take_over_dangling_caller_eof_transition_framing);
    assert(post.memory_management_inv()) by {
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_pages_wf); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_2m_pages_wf); };
        assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_1g_pages_wf); };
        assert(container_process_allocator_quota_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
            container_process_allocator_quota_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp); reveal(container_thread_wf); reveal(container_process_wf);
            unchanged_members_implies_thread_effective_quota_4k_fold_sum_eq_forall();
            unchanged_thread_pending_4k_implies_per_container_pending_4k_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_process_allocator_quota_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
            container_process_allocator_quota_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp); reveal(container_thread_wf); reveal(container_process_wf);
            unchanged_members_implies_thread_effective_quota_2m_fold_sum_eq_forall();
            unchanged_thread_pending_2m_implies_per_container_pending_2m_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_process_allocator_quota_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
            reveal(container_process_allocator_quota_1g_wf); reveal(container_thread_wf); reveal(container_process_wf);
            unchanged_members_implies_thread_effective_quota_1g_fold_sum_eq_forall();
            unchanged_thread_pending_1g_implies_per_container_pending_1g_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
    };
}

proof fn take_over_dangling_caller_eof_call_chain_wf(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        thrd_ptr != dangling_ptr,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        !pre.thrd_mp.spec_index(dangling_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thread_id == pre.thrd_mp.spec_index(dangling_ptr).locking_thread()->Write_thread_id,
        take_over_dangling_caller_eof_transition_framing(pre, post, thrd_ptr, dangling_ptr),
        post.subsystems_inv(),
    ensures thread_caller_callee_wf(post.thrd_mp),
{ reveal(take_over_dangling_caller_eof_transition_framing); reveal(thread_caller_callee_wf); }

proof fn take_over_dangling_caller_eof_dangling_chain_end_wf(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        thrd_ptr != dangling_ptr,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        !pre.thrd_mp.spec_index(dangling_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thread_id == pre.thrd_mp.spec_index(dangling_ptr).locking_thread()->Write_thread_id,
        take_over_dangling_caller_eof_transition_framing(pre, post, thrd_ptr, dangling_ptr),
        post.subsystems_inv(),
        thread_caller_callee_wf(post.thrd_mp),
    ensures thread_dangling_chain_end_wf(post.thrd_mp),
{
    reveal(take_over_dangling_caller_eof_transition_framing);
    assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
        let thread = pre.thrd_mp.spec_index(thrd_ptr);
        thread_perms_wf_at(pre.thrd_mp, thrd_ptr); thread_perms_wf_at(pre.thrd_mp, dangling_ptr); thread_caller_callee_wf_at(pre.thrd_mp, thrd_ptr);
        thread_dangling_chain_end_wf_at(pre.thrd_mp, dangling_ptr);
        if thread_is_dangling(thread) && !thread.being_killed() { thread_dangling_chain_end_wf_at(pre.thrd_mp, thrd_ptr); }
        reveal(thread_dangling_chain_end_wf);
    };
}

proof fn take_over_dangling_caller_eof_process_management_inv(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        thrd_ptr != dangling_ptr,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        !pre.thrd_mp.spec_index(dangling_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thread_id == pre.thrd_mp.spec_index(dangling_ptr).locking_thread()->Write_thread_id,
        take_over_dangling_caller_eof_transition_framing(pre, post, thrd_ptr, dangling_ptr),
        post.subsystems_inv(),
        thread_caller_callee_wf(post.thrd_mp),
        thread_dangling_chain_end_wf(post.thrd_mp),
    ensures post.process_management_inv(),
{
    reveal(take_over_dangling_caller_eof_transition_framing);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp)) by { thread_endpoint_ref_counter_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { thread_perms_wf_at(pre.thrd_mp, dangling_ptr); reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.ep_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp); };
        assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { container_thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    };
}

/// The taken-over dangling thread and the cleared call links keep the kernel invariant.
pub(super) proof fn take_over_dangling_caller_eof(pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        thrd_ptr != dangling_ptr,
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        !pre.thrd_mp.spec_index(dangling_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thread_id == pre.thrd_mp.spec_index(dangling_ptr).locking_thread()->Write_thread_id,
        take_over_dangling_caller_eof_transition_framing(pre, post, thrd_ptr, dangling_ptr),
        post.thrd_mp.perms_wf(),
    ensures post.inv(),
{
    reveal(take_over_dangling_caller_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(thread_perms_wf(post.thrd_mp)) by {
            reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
        reveal(KernelK::default_pagetable_wf);
    };
    take_over_dangling_caller_eof_memory_management_inv(pre, post, thrd_ptr, dangling_ptr);
    take_over_dangling_caller_eof_call_chain_wf(pre, post, thrd_ptr, dangling_ptr);
    take_over_dangling_caller_eof_dangling_chain_end_wf(pre, post, thrd_ptr, dangling_ptr);
    take_over_dangling_caller_eof_process_management_inv(pre, post, thrd_ptr, dangling_ptr);
}
} // verus!
