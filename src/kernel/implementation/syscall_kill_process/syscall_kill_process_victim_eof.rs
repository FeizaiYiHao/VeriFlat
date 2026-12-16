use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_spec::*;

verus! {
proof fn kill_leave_process_eof_memory(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>)
    requires
        pre.inv(),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr, callers),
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
        assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); };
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
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); reveal(process_pagetable_wf); };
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

proof fn kill_leave_process_eof_process(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>)
    requires
        pre.inv(),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr, callers),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY || pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        post.subsystems_inv(),
        thread_dangling_chain_end_wf(post.thrd_mp),
    ensures post.process_management_inv(),
{
    reveal(kill_leave_process_eof_transition_framing);
    process_objects_wf_at(pre.prc_mp, prc_ptr);
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); };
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

/// Every dangling thread that no killer holds and that ends its chain at the thread leaving its process is one of that thread's
/// dangling callers `callers`.
proof fn kill_leave_process_eof_chain_callers(pre: KernelK, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>, holder: LockThreadId)
    requires
        thread_objects_wf(pre.thrd_mp),
        thread_caller_callee_wf(pre.thrd_mp),
        thread_dangling_chain_end_wf(pre.thrd_mp),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> !(pre.thrd_mp.spec_index(t).view().state is KILLED) || pre.thrd_mp.spec_index(t).being_killed(),
        pre.thrd_mp.spec_index(victim_ptr).view().caller is Some && thread_is_dangling(pre.thrd_mp.spec_index(pre.thrd_mp.spec_index(victim_ptr).view().caller.unwrap())) ==> callers.contains(pre.thrd_mp.spec_index(victim_ptr).view().caller.unwrap()),
        forall|v: RwLockThreadPtr| #![trigger callers.contains(v)]
            callers.contains(v) && pre.thrd_mp.dom().contains(v) && pre.thrd_mp.spec_index(v).view().caller is Some && thread_is_dangling(pre.thrd_mp.spec_index(pre.thrd_mp.spec_index(v).view().caller.unwrap())) ==> callers.contains(pre.thrd_mp.spec_index(v).view().caller.unwrap()),
    ensures
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).view_ghost()]
            pre.thrd_mp.dom().contains(t) && thread_is_dangling(pre.thrd_mp.spec_index(t)) && !pre.thrd_mp.spec_index(t).being_killed() && pre.thrd_mp.spec_index(t).view_ghost().chain_end == Some(victim_ptr) ==> callers.contains(t),
{
    reveal(thread_objects_wf);
    thread_dangling_chain_end_on_caller_chain(pre.thrd_mp, victim_ptr, callers, pre.thrd_mp.spec_index(victim_ptr).view().call_depth.view());
}

/// A killed thread without a caller leaving its process ends no dangling thread's chain, so every chain end stays live.
proof fn kill_leave_process_eof_chain_end_killed(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>, holder: LockThreadId,
)
    requires
        thread_objects_wf(pre.thrd_mp),
        thread_caller_callee_wf(pre.thrd_mp),
        thread_dangling_chain_end_wf(pre.thrd_mp),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr, callers),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        pre.thrd_mp.spec_index(victim_ptr).being_killed(),
        pre.thrd_mp.spec_index(victim_ptr).view().caller is None,
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> !(pre.thrd_mp.spec_index(t).view().state is KILLED) || pre.thrd_mp.spec_index(t).being_killed(),
    ensures thread_dangling_chain_end_wf(post.thrd_mp),
{
    reveal(kill_leave_process_eof_transition_framing);
    kill_leave_process_eof_chain_callers(pre, victim_ptr, Set::<RwLockThreadPtr>::empty(), holder);
    reveal(thread_dangling_chain_end_wf);
}

/// Thread map `post` redirects to `end` the chain of the waiting thread `victim_ptr` of `pre`, which became dangling, and of its
/// dangling callers `callers`, which are exactly the dangling threads no killer holds that ended their chains at `victim_ptr`.
proof fn kill_leave_process_eof_chain_end_redirect(
    pre: ThreadLockedMap, post: ThreadLockedMap, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>, end: RwLockThreadPtr,
)
    requires
        thread_caller_callee_wf(pre),
        thread_dangling_chain_end_wf(pre),
        pre.dom().contains(victim_ptr),
        !thread_is_dangling(pre.spec_index(victim_ptr)),
        pre.spec_index(victim_ptr).view().callee is Some,
        ({
            let callee_ptr = pre.spec_index(victim_ptr).view().callee.unwrap();
            let callee = pre.spec_index(callee_ptr);
            end == if thread_is_dangling(callee) && !callee.being_killed() { callee.view_ghost().chain_end.unwrap() } else { callee_ptr }
        }),
        callers.contains(victim_ptr),
        forall|v: RwLockThreadPtr| #![trigger callers.contains(v)]
            callers.contains(v) ==> {
                let thread = pre.spec_index(v).view();
                &&& pre.dom().contains(v)
                &&& thread.owning_ctn == pre.spec_index(victim_ptr).view().owning_ctn
                &&& thread.caller is Some && thread_is_dangling(pre.spec_index(thread.caller.unwrap())) ==> callers.contains(thread.caller.unwrap())
                &&& v != victim_ptr ==> {
                    &&& thread_is_dangling(pre.spec_index(v))
                    &&& thread.callee is Some
                    &&& callers.contains(thread.callee.unwrap())
                    &&& thread.call_depth.view() < pre.spec_index(victim_ptr).view().call_depth.view()
                }
            },
        forall|t: RwLockThreadPtr| #![trigger pre.spec_index(t).view_ghost()]
            pre.dom().contains(t) && thread_is_dangling(pre.spec_index(t)) && !pre.spec_index(t).being_killed() && pre.spec_index(t).view_ghost().chain_end == Some(victim_ptr) ==> callers.contains(t),
        post.dom() == pre.dom(),
        forall|t: RwLockThreadPtr| #![trigger post.spec_index(t)] #![trigger pre.spec_index(t)]
            pre.dom().contains(t) && t != victim_ptr && !callers.contains(t) ==> post.spec_index(t) == pre.spec_index(t),
        forall|t: RwLockThreadPtr| #![trigger post.spec_index(t)] #![trigger pre.spec_index(t)]
            callers.contains(t) && t != victim_ptr ==> {
                &&& update_ghost_ensures(pre.spec_index(t), post.spec_index(t), ThreadGhost { chain_end: Some(end), ..pre.spec_index(t).view_ghost() })
                &&& post.spec_index(t).being_killed() == pre.spec_index(t).being_killed()
            },
        ({
            let victim = pre.spec_index(victim_ptr);
            let after = post.spec_index(victim_ptr);
            &&& thread_is_dangling(after)
            &&& !after.being_killed()
            &&& after.view_ghost() == (ThreadGhost { chain_end: Some(end), ..victim.view_ghost() })
            &&& after.view().callee == victim.view().callee
            &&& after.view().caller == victim.view().caller
            &&& after.view().call_depth == victim.view().call_depth
            &&& after.view().owning_ctn == victim.view().owning_ctn
        }),
    ensures thread_dangling_chain_end_wf(post),
{
    let callee_ptr = pre.spec_index(victim_ptr).view().callee.unwrap();
    thread_caller_callee_wf_at(pre, victim_ptr); thread_caller_callee_wf_at(pre, callee_ptr);
    if thread_is_dangling(pre.spec_index(callee_ptr)) {
        if pre.spec_index(callee_ptr).being_killed() { thread_dangling_chain_end_wf_killed_at(pre, callee_ptr); } else { thread_dangling_chain_end_wf_at(pre, callee_ptr); }
    }
    reveal(thread_caller_callee_wf); reveal(thread_dangling_chain_end_wf);
}

/// Every dangling thread that ended its chain at the waiting thread leaving its process, and that thread itself, now ends it at
/// that thread's end, which no other dangling thread records: only its dangling callers, all updated, end their chains there.
proof fn kill_leave_process_eof_chain_end_waiting(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>, holder: LockThreadId,
)
    requires
        thread_objects_wf(pre.thrd_mp),
        thread_caller_callee_wf(pre.thrd_mp),
        thread_dangling_chain_end_wf(pre.thrd_mp),
        process_thread_wf(pre.prc_mp, pre.thrd_mp),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr, callers),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> !(pre.thrd_mp.spec_index(t).view().state is KILLED) || pre.thrd_mp.spec_index(t).being_killed(),
        callers.contains(victim_ptr),
        forall|v: RwLockThreadPtr| #![trigger callers.contains(v)]
            callers.contains(v) ==> {
                let thread = pre.thrd_mp.spec_index(v).view();
                &&& pre.thrd_mp.dom().contains(v)
                &&& thread.owning_ctn == pre.thrd_mp.spec_index(victim_ptr).view().owning_ctn
                &&& thread.caller is Some && thread_is_dangling(pre.thrd_mp.spec_index(thread.caller.unwrap())) ==> callers.contains(thread.caller.unwrap())
                &&& v != victim_ptr ==> {
                    &&& thread_is_dangling(pre.thrd_mp.spec_index(v))
                    &&& thread.callee is Some
                    &&& callers.contains(thread.callee.unwrap())
                    &&& thread.call_depth.view() < pre.thrd_mp.spec_index(victim_ptr).view().call_depth.view()
                }
            },
    ensures thread_dangling_chain_end_wf(post.thrd_mp),
{
    reveal(kill_leave_process_eof_transition_framing);
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let callee = pre.thrd_mp.spec_index(victim.view().callee.unwrap());
    let end = if thread_is_dangling(callee) && !callee.being_killed() { callee.view_ghost().chain_end.unwrap() } else { victim.view().callee.unwrap() };
    kill_leave_process_eof_chain_callers(pre, victim_ptr, callers, holder);
    thread_objects_wf_at(pre.thrd_mp, victim_ptr); process_thread_wf_killed_thread_at(pre.prc_mp, pre.thrd_mp, victim_ptr);
    kill_leave_process_eof_chain_end_redirect(pre.thrd_mp, post.thrd_mp, victim_ptr, callers, end);
}

/// The thread that left its marked process, which absorbed its quota, keeps the kernel invariant.
pub(crate) proof fn kill_leave_process_eof(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, callers: Set<RwLockThreadPtr>, holder: LockThreadId,
)
    requires
        pre.inv(),
        kill_leave_process_eof_transition_framing(pre, post, prc_ptr, victim_ptr, callers),
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> !(pre.thrd_mp.spec_index(t).view().state is KILLED) || pre.thrd_mp.spec_index(t).being_killed(),
        pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED ==> pre.thrd_mp.spec_index(victim_ptr).being_killed() && pre.thrd_mp.spec_index(victim_ptr).view().caller is None,
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY ==> callers.contains(victim_ptr),
        forall|v: RwLockThreadPtr| #![trigger callers.contains(v)]
            callers.contains(v) ==> {
                let thread = pre.thrd_mp.spec_index(v).view();
                &&& pre.thrd_mp.dom().contains(v)
                &&& thread.owning_ctn == pre.thrd_mp.spec_index(victim_ptr).view().owning_ctn
                &&& thread.caller is Some && thread_is_dangling(pre.thrd_mp.spec_index(thread.caller.unwrap())) ==> callers.contains(thread.caller.unwrap())
                &&& v != victim_ptr ==> {
                    &&& thread_is_dangling(pre.thrd_mp.spec_index(v))
                    &&& thread.callee is Some
                    &&& callers.contains(thread.callee.unwrap())
                    &&& thread.call_depth.view() < pre.thrd_mp.spec_index(victim_ptr).view().call_depth.view()
                }
            },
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
        reveal(KernelK::default_pagetable_wf);
    };
    kill_leave_process_eof_memory(pre, post, prc_ptr, victim_ptr, callers);
    if pre.thrd_mp.spec_index(victim_ptr).view().state is KILLED { kill_leave_process_eof_chain_end_killed(pre, post, prc_ptr, victim_ptr, callers, holder); }
    else { kill_leave_process_eof_chain_end_waiting(pre, post, prc_ptr, victim_ptr, callers, holder); }
    kill_leave_process_eof_process(pre, post, prc_ptr, victim_ptr, callers);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { reveal(cpu_dirty_map_process_pcid_match); };
}

proof fn kill_victim_killed_eof_memory(pre: KernelK, post: KernelK)
    requires
        pre.inv(),
        post.subsystems_inv(),
        post == (KernelK { thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, edp_mp: post.edp_mp, cpu_arr: post.cpu_arr, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, cpu_op: post.cpu_op, cpu_trap_frame: post.cpu_trap_frame, ..pre }),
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
        reveal(KernelK::default_pagetable_wf);
    };
    kill_victim_killed_eof_memory(pre, post);
    assert(post.process_management_inv()) by {
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(thread_objects_wf); reveal(scheduler_objects_wf); reveal(LinkedList::wf_map); reveal(container_thread_wf); reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
            process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, victim_ptr);
            process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, pre.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr);
            thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp);
        };
    };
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
        reveal(KernelK::default_pagetable_wf);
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
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
            process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, victim_ptr);
            process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, pre.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr);
            thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp);
        };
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
        reveal(KernelK::default_pagetable_wf);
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
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
            process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, victim_ptr);
            process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, pre.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr);
            thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp);
        };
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
        !pre.cpu_arr.spec_index(remote_cpu_id).view().being_killed(),
    ensures
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(kill_cpu_to_idle_eof_transition_framing);
    reveal(cpu_array_wf); reveal(thread_cpu_wf);
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(cpu_set_objects_wf); reveal(container_cpu_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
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
        !pre.cpu_arr.spec_index(remote_cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(remote_cpu_id).view().view().kernel_call_perm() == Some(remote_cpu_id),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
    ensures post.inv(),
{
    reveal(kill_cpu_to_idle_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); reveal(KernelK::default_pagetable_wf); };
        assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
        assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by { reveal(cpu_hw_cr3_pcid_wf); reveal(KernelK::default_pagetable_wf); reveal(PageTable::table_pages_wf); };
        assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
        assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by { reveal(cpu_trap_frame_wf); };
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
        reveal(KernelK::default_pagetable_wf);
    };
    kill_victim_killed_eof_memory(pre, post);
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
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by {
            process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, victim_ptr);
            process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, pre.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr);
            thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp);
        };
    };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
        reveal(container_cpu_wf);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
}
} // verus!
