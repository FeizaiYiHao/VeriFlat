use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_spec::*;

verus! {
proof fn kill_leave_process_eof_memory(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY || pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        post.subsystems_inv(),
    ensures post.memory_management_inv(),
{
    reveal(kill_leave_process_eof_transition_framing);
    let victim = pre.thrd_mp.spec_index(victim_ptr).view();
    let ctn_ptr = victim.owning_ctn;
    assert(victim.owning_prc == prc_ptr && pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr) by { reveal(process_thread_wf); };
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, victim_ptr); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, prc_ptr);
    let dp4k = victim.quota_4k as int;
    let dp2m = victim.quota_2m as int;
    let dp1g = victim.quota_1g as int;
    container_process_thread_quota_sums_bounded(&pre, ctn_ptr, prc_ptr, victim_ptr);
    assert(post.memory_management_inv()) by {
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
        assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
            thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_match_preserved_for_process_fields_eq(pre.prc_mp, post.prc_mp, post.pt_mp); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
        assert({
            &&& container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)
            &&& container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)
            &&& container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)
        }) by {
            one_process_and_thread_changed_implies_container_quota_fold_sums_changed_by_forall(pre.ctn_mp, pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, ctn_ptr, prc_ptr, victim_ptr, dp4k, dp2m, dp1g, -dp4k, -dp2m, -dp1g);
            reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_quota_sum_2m_wf); reveal(container_allocator_quota_sum_1g_wf); reveal(container_allocator_wf);
        };
    };
}

proof fn kill_leave_process_eof_process(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, holder: LockThreadId)
    requires
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> !(pre.thrd_mp.spec_index(t).view().state is KILLED) || pre.thrd_mp.spec_index(t).being_killed(),
        pre.inv(),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY || pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(kill_leave_process_eof_transition_framing);
    process_objects_wf_at(pre.prc_mp, prc_ptr);
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_tree_fields_eq(pre.ctn_mp, pre.prc_mp, post.prc_mp); reveal(container_process_tree_wf); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by {
            process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, prc_ptr, victim_ptr);
            if pre.thrd_mp.spec_index(victim_ptr).being_killed() { process_thread_wf_killed_thread_at(pre.prc_mp, pre.thrd_mp, victim_ptr); }
            reveal(process_thread_wf);
        };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
    };
}

/// The thread that left its marked process, which absorbed its quota, keeps the kernel invariant.
pub(crate) proof fn kill_leave_process_eof(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, holder: LockThreadId,
)
    requires
        pre.inv(),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> !(pre.thrd_mp.spec_index(t).view().state is KILLED) || pre.thrd_mp.spec_index(t).being_killed(),
        pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED ==> pre.thrd_mp.spec_index(victim_ptr).being_killed() && pre.thrd_mp.spec_index(victim_ptr).view().caller is None,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY || pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).view().inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
    ensures post.inv(),
{
    reveal(kill_leave_process_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(process_objects_wf(post.prc_mp)) by { reveal(process_objects_wf); };
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    kill_leave_process_eof_memory(pre, post, prc_ptr, victim_ptr);
    kill_leave_process_eof_process(pre, post, prc_ptr, victim_ptr, holder);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { reveal(cpu_dirty_map_process_pcid_match); };
}

proof fn kill_victim_killed_eof_memory(pre: KernelK, post: KernelK)
    requires
        pre.inv(),
        post.subsystems_inv(),
        post == (KernelK {
            thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, edp_mp: post.edp_mp, cpu_arr: post.cpu_arr, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, cpu_op: post.cpu_op,
            cpu_trap_frame: post.cpu_trap_frame, cpu_fp: post.cpu_fp, ..pre
        }),
        post.edp_mp.dom() == pre.edp_mp.dom(),
        post.sched_mp.dom() == pre.sched_mp.dom(),
        post.thrd_mp.dom() == pre.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().temp_allc_cache_4k == pre.thrd_mp.spec_index(t).view().temp_allc_cache_4k
            &&& post.thrd_mp.spec_index(t).view().temp_allc_cache_2m == pre.thrd_mp.spec_index(t).view().temp_allc_cache_2m
            &&& post.thrd_mp.spec_index(t).view().temp_allc_cache_1g == pre.thrd_mp.spec_index(t).view().temp_allc_cache_1g
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().free_quota_pending_fields_unchanged(&pre.thrd_mp.spec_index(t).view())
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
        },
        forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)] pre.sched_mp.dom().contains(s) ==> post.sched_mp.spec_index(s).owning_ctn == pre.sched_mp.spec_index(s).owning_ctn,
        forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)] pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).view().owning_ctn == pre.edp_mp.spec_index(e).view().owning_ctn,
    ensures post.memory_management_inv(),
{
    assert(post.memory_management_inv()) by {
        assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { reveal(scheduler_pages_wf); };
        assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { reveal(endpoint_pages_wf); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
            thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        };
        container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
        container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
        container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
    };
}

/// The killed thread taken off its scheduler shard keeps the kernel invariant.
pub(crate) proof fn kill_dequeue_scheduled_eof(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, shard: CpuId)
    requires
        pre.inv(),
        kill_dequeue_scheduled_eof_transition_framing(pre, post, victim_ptr, sched_ptr, shard),
        index_valid(NUM_CPUS, shard),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state == (ThreadState::SCHEDULED { cpu_id: shard }),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(victim_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
        scheduler_objects_wf(post.sched_mp),
    ensures post.inv(),
{
    reveal(kill_dequeue_scheduled_eof_transition_framing);
    let before = pre.sched_mp.spec_index(sched_ptr).shard(shard).queue;
    scheduler_objects_wf_at(pre.sched_mp, sched_ptr);
    assert(before.view().no_duplicates()) by { reveal(scheduler_objects_wf); reveal(LinkedList::value_list_unique); reveal(LinkedList::wf_value_list); };
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    assert(post.subsystems_inv()) by {
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    kill_victim_killed_eof_memory(pre, post);
    assert(post.process_management_inv()) by {
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(scheduler_objects_wf); reveal(LinkedList::wf_map); reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(kill_dequeue_scheduled_eof_transition_framing); let q = pre.sched_mp.spec_index(sched_ptr).shard(shard).queue.view(); assert(q.remove_value(victim_ptr).len() <= q.len()) by { match q.index_of_first(victim_ptr) { Some(i) => { q.index_of_first_ensures(victim_ptr); }, None => {} } }; assert(post.sched_mp.spec_index(sched_ptr).shard(shard).queue.view().len() <= q.len()); one_shard_grows_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre, post, sched_ptr, shard); };
}

/// The killed thread taken out of its endpoint's queue keeps the kernel invariant.
pub(crate) proof fn kill_dequeue_endpoint_eof(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr)
    requires
        pre.inv(),
        kill_dequeue_endpoint_eof_transition_framing(pre, post, victim_ptr, edp_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.edp_mp.dom().contains(edp_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state.is_endpoint_waiting(),
        pre.thrd_mp.spec_index(victim_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
        post.edp_mp.perms_wf(),
        post.edp_mp.spec_index(edp_ptr).view().inv(),
    ensures post.inv(),
{
    reveal(kill_dequeue_endpoint_eof_transition_framing);
    let before = pre.edp_mp.spec_index(edp_ptr).view().queue;
    endpoint_objects_wf_at(pre.edp_mp, edp_ptr);
    assert(before.view().no_duplicates()) by { reveal(LinkedList::value_list_unique); reveal(LinkedList::wf_value_list); };
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    assert(post.subsystems_inv()) by {
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
        assert(endpoint_objects_wf(post.edp_mp)) by { reveal(endpoint_objects_wf); };
    };
    kill_victim_killed_eof_memory(pre, post);
    assert(post.process_management_inv()) by {
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_queue_wf); reveal(LinkedList::wf_map); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    };
}

/// The killed zombie keeps the kernel invariant.
pub(crate) proof fn kill_zombie_victim_eof(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        kill_zombie_victim_eof_transition_framing(pre, post, victim_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state is ZOMBIE,
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
    ensures post.inv(),
{
    reveal(kill_zombie_victim_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    kill_victim_killed_eof_memory(pre, post);
    assert(post.process_management_inv()) by {
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    };
}

proof fn kill_cpu_to_idle_eof_cpu_relations(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId, default_cr3: PageTableRoot)
    requires
        pre.inv(),
        kill_cpu_to_idle_eof_transition_framing(pre, post, victim_ptr, remote_cpu_id, default_cr3),
        index_valid(NUM_CPUS, remote_cpu_id),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        default_cr3 == pre.dflt_pt.view().cr3,
    ensures
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(kill_cpu_to_idle_eof_transition_framing);
    reveal(cpu_array_wf); reveal(thread_cpu_wf);
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
}

/// The remote cpu `remote_cpu_id` that runs the thread `victim_ptr`, write-held by the thread that write-holds `victim_ptr`
/// and now marked with that thread's killer `killer_info`, keeps the kernel invariant.
pub(crate) proof fn kill_mark_running_victim_cpu_eof(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId, killer_info: KillerInfo)
    requires
        pre.inv(),
        kill_mark_running_victim_cpu_eof_transition_framing(pre, post, remote_cpu_id, killer_info),
        index_valid(NUM_CPUS, remote_cpu_id),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).killer_info() == Some(killer_info),
        pre.cpu_arr.spec_index(remote_cpu_id).view().wlocked_by_thread(pre.thrd_mp.spec_index(victim_ptr).locking_thread()->Write_thrd_id),
        pre.cpu_arr.spec_index(remote_cpu_id).view().view_ghost() != Some(remote_cpu_id),
    ensures post.inv(),
{
    reveal(kill_mark_running_victim_cpu_eof_transition_framing);
    thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, victim_ptr);
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
        reveal(cpu_hw_cr3_pcid_wf); reveal(cpu_offline_flags_wf); reveal(cpu_op_wf); reveal(cpu_trap_frame_wf); reveal(cpu_fp_wf);
    };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(cpu_interrupt_state_wf(post.cpu_op.view())) by { reveal(cpu_interrupt_state_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); reveal(thread_cpu_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(kill_mark_running_victim_cpu_eof_transition_framing); cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()); halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post); };
}

proof fn kill_cpu_to_idle_eof_cpu_op(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId, default_cr3: PageTableRoot)
    requires
        pre.inv(),
        kill_cpu_to_idle_eof_transition_framing(pre, post, victim_ptr, remote_cpu_id, default_cr3),
        index_valid(NUM_CPUS, remote_cpu_id),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        pre.cpu_arr.spec_index(remote_cpu_id).view().view().kernel_call_perm() == Some(remote_cpu_id),
    ensures
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        cpu_interrupt_state_wf(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    reveal(kill_cpu_to_idle_eof_transition_framing);
    thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, victim_ptr);
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, remote_cpu_id);
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), remote_cpu_id);
    other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), remote_cpu_id);
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

/// The killed thread whose remote cpu was forced to idle on the default page table keeps the kernel invariant.
pub(crate) proof fn kill_cpu_to_idle_eof(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId, default_cr3: PageTableRoot)
    requires
        pre.inv(),
        kill_cpu_to_idle_eof_transition_framing(pre, post, victim_ptr, remote_cpu_id, default_cr3),
        index_valid(NUM_CPUS, remote_cpu_id),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        pre.thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        default_cr3 == pre.dflt_pt.view().cr3,
        pre.cpu_arr.spec_index(remote_cpu_id).view().view().kernel_call_perm() == Some(remote_cpu_id),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
    ensures post.inv(),
{
    reveal(kill_cpu_to_idle_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
        assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
        assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by { reveal(cpu_hw_cr3_pcid_wf); reveal(default_pagetable_wf); reveal(PageTable::table_pages_wf); };
        assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by {
            thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, victim_ptr); cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, remote_cpu_id); reveal(cpu_op_wf);
        };
        assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by { reveal(cpu_trap_frame_wf); };
        assert(cpu_fp_wf(post.cpu_fp.view().view(), post.cpu_arr)) by { reveal(cpu_fp_wf); };
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    kill_victim_killed_eof_memory(pre, post);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        kill_cpu_to_idle_eof_cpu_relations(pre, post, victim_ptr, remote_cpu_id, default_cr3);
        assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
        reveal(container_cpu_wf);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    kill_cpu_to_idle_eof_cpu_op(pre, post, victim_ptr, remote_cpu_id, default_cr3);
}
} // verus!
