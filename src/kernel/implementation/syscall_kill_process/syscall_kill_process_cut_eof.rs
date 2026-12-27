use vstd::prelude::*;
use crate::*;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_alloc_page::reclaim_dangling_thread::{free_dead_caller_commit_eof_transition_framing, free_dead_caller_commit_eof_all_but_call_links};
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::reclaim_dangling_thread::{free_dead_caller_commit_eof_transition_framing, free_dead_caller_commit_eof_all_but_call_links};
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_spec::kill_leave_process_eof_transition_framing;

verus! {
/// The kill section that cuts the write-held victim `victim_ptr`, the thread of the write-held marked process `prc_ptr` waiting for a
/// reply, from its write-held live caller `caller_ptr`: the caller is scheduled on shard `cpu_id` of `sched_ptr` without a callee; the
/// victim drops its caller and leaves `prc_ptr`, which absorbs its quota, as a dangling thread.
#[verifier::opaque]
pub(crate) open spec fn kill_cut_victim_caller_eof_transition_framing(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
) -> bool {
    let process = pre.prc_mp.spec_index(prc_ptr);
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let caller = pre.thrd_mp.spec_index(caller_ptr);
    let node_addr = victim.view().prc_linkedlist_node.addr();
    let after_process = post.prc_mp.spec_index(prc_ptr);
    let after_victim = post.thrd_mp.spec_index(victim_ptr);
    let after_caller = post.thrd_mp.spec_index(caller_ptr);
    &&& post == (KernelK { prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..pre })
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p).view().owned_thrds.view()]
        pre.prc_mp.dom().contains(p) && p != prc_ptr ==> post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
    &&& after_process.is_init() == process.is_init()
    &&& after_process.view_rodata() == process.view_rodata()
    &&& after_process.view_ghost() == process.view_ghost()
    &&& after_process.being_killed() == process.being_killed()
    &&& after_process.killer_info() == process.killer_info()
    &&& after_process.locking_thread() == process.locking_thread()
    &&& after_process.view() == (Process {
        quota_4k: (process.view().quota_4k + victim.view().quota_4k) as usize, quota_2m: (process.view().quota_2m + victim.view().quota_2m) as usize,
        quota_1g: (process.view().quota_1g + victim.view().quota_1g) as usize, owned_thrds: after_process.view().owned_thrds, ..process.view()
    })
    &&& after_process.view().owned_thrds.view() == process.view().owned_thrds.view().remove_value(victim_ptr)
    &&& after_process.view().owned_thrds.dom() == process.view().owned_thrds.dom().remove(node_addr)
    &&& after_process.view().owned_thrds.map() == process.view().owned_thrds.map().remove(node_addr)
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t)] #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) && t != victim_ptr && t != caller_ptr ==> {
        post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    }
    &&& after_victim.is_init() == victim.is_init()
    &&& after_victim.view_rodata() == victim.view_rodata()
    &&& after_victim.view_ghost() == victim.view_ghost()
    &&& after_victim.being_killed() == victim.being_killed()
    &&& after_victim.killer_info() == victim.killer_info()
    &&& after_victim.locking_thread() == victim.locking_thread()
    &&& after_victim.view() == (Thread {
        state: ThreadState::DANGLING, caller: None, call_depth: Ghost(0), quota_4k: 0, quota_2m: 0, quota_1g: 0, prc_linkedlist_node: after_victim.view().prc_linkedlist_node,
        ..victim.view()
    })
    &&& after_victim.view().prc_linkedlist_node.is_init()
    &&& after_victim.view().prc_linkedlist_node.addr() == node_addr
    &&& after_caller.is_init() == caller.is_init()
    &&& after_caller.view_rodata() == caller.view_rodata()
    &&& after_caller.view_ghost() == caller.view_ghost()
    &&& after_caller.being_killed() == caller.being_killed()
    &&& after_caller.killer_info() == caller.killer_info()
    &&& after_caller.locking_thread() == caller.locking_thread()
    &&& {
        let before = pre.sched_mp.spec_index(sched_ptr);
        let after = post.sched_mp.spec_index(sched_ptr);
        let shard_before = before.shards.spec_index(cpu_id).view();
        let shard_after = after.shards.spec_index(cpu_id).view();
        let caller_node_addr = caller.view().sched_linkedlist_node.addr();
        &&& after_caller.view() == (Thread {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.view().state)),
            sched_linkedlist_node: after_caller.view().sched_linkedlist_node, ..caller.view()
        })
        &&& after_caller.view().sched_linkedlist_node.addr() == caller_node_addr
        &&& !after_caller.view().sched_linkedlist_node.is_init()
        &&& post.sched_mp.dom() == pre.sched_mp.dom()
        &&& forall|key: RwLockSchedulerPtr| #![trigger pre.sched_mp.spec_index(key)] #![trigger post.sched_mp.spec_index(key)]
            pre.sched_mp.dom().contains(key) && key != sched_ptr ==> post.sched_mp.spec_index(key) == pre.sched_mp.spec_index(key)
        &&& after.owning_ctn == before.owning_ctn
        &&& after.shards.entries_unchanged_except(&before.shards, cpu_id)
        &&& shard_after.is_init() == shard_before.is_init()
        &&& shard_after.view().queue.view() == shard_before.view().queue.view().push(caller_ptr)
        &&& shard_after.view().queue.length as int == shard_before.view().queue.length as int + 1
        &&& shard_after.view().queue.map() == shard_before.view().queue.map().insert(caller_node_addr, caller_ptr)
        &&& shard_after.view().queue.dom() == shard_before.view().queue.dom().insert(caller_node_addr)
        &&& scheduler_shards_of(after) == scheduler_shards_of(before).update(cpu_id as int, scheduler_shards_of(before)[cpu_id as int].push(caller_ptr))
    }
}

/// The cut caller, the woken caller, and the victim that became dangling keep every call link.
proof fn kill_cut_victim_caller_eof_call_chain(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
)
    requires
        pre.inv(),
        kill_cut_victim_caller_eof_transition_framing(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
    ensures thread_caller_callee_wf(post.thrd_mp),
{
    reveal(kill_cut_victim_caller_eof_transition_framing);
    thread_caller_callee_wf_at(pre.thrd_mp, victim_ptr); thread_caller_callee_wf_at(pre.thrd_mp, caller_ptr);
    reveal(thread_caller_callee_wf);
}

proof fn kill_cut_victim_caller_eof_memory(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
)
    requires
        pre.inv(),
        kill_cut_victim_caller_eof_transition_framing(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        victim_ptr != caller_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        post.subsystems_inv(),
    ensures post.memory_management_inv(),
{
    reveal(kill_cut_victim_caller_eof_transition_framing);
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
        assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { reveal(scheduler_pages_wf); };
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

/// The cut threads keep their container, process, scheduler, and endpoint relations.
proof fn kill_cut_victim_caller_eof_process(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
    holder: LockThreadId,
)
    requires
        pre.inv(),
        kill_cut_victim_caller_eof_transition_framing(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        victim_ptr != caller_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).locking_thread() is Write,
        index_valid(NUM_CPUS, cpu_id),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).wlocked_by_thread(holder),
        pre.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(holder),
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> t == victim_ptr || t == caller_ptr || pre.thrd_mp.spec_index(t).view().state is RUNNING,
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    kill_cut_victim_caller_eof_call_chain(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id);
    reveal(kill_cut_victim_caller_eof_transition_framing);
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
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
            seq_push_implies_contains::<RwLockThreadPtr>();
            reveal(thread_objects_wf); reveal(scheduler_objects_wf); reveal(LinkedList::wf_map); reveal(container_thread_wf); reveal(container_scheduler_wf); reveal(thread_scheduler_wf);
        };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by {
            process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, prc_ptr, victim_ptr); reveal(process_thread_wf);
            process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, caller_ptr);
            container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, prc_ptr); thread_caller_callee_wf_at(pre.thrd_mp, victim_ptr);
        };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
    };
}

/// The kill section that cut the victim from its caller keeps the kernel invariant.
pub(crate) proof fn kill_cut_victim_caller_eof(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
    holder: LockThreadId,
)
    requires
        pre.inv(),
        kill_cut_victim_caller_eof_transition_framing(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        victim_ptr != caller_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(caller_ptr).locking_thread() is Write,
        index_valid(NUM_CPUS, cpu_id),
        pre.sched_mp.dom().contains(sched_ptr),
        pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        !pre.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node.addr()),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).wlocked_by_thread(holder),
        pre.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(holder),
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> t == victim_ptr || t == caller_ptr || pre.thrd_mp.spec_index(t).view().state is RUNNING,
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).view().inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
        post.thrd_mp.spec_index(caller_ptr).view().inv(),
        scheduler_objects_wf(post.sched_mp),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
    ensures post.inv(),
{
    reveal(kill_cut_victim_caller_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        assert(process_objects_wf(post.prc_mp)) by { reveal(process_objects_wf); };
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    kill_cut_victim_caller_eof_memory(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id);
    kill_cut_victim_caller_eof_process(pre, post, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id, holder);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { reveal(cpu_dirty_map_process_pcid_match); };
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(kill_cut_victim_caller_eof_transition_framing); one_shard_grows_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre, post, sched_ptr, cpu_id); };
}
/// The memory part of `kill_free_victim_dead_caller_eof`.
proof fn kill_free_victim_dead_caller_eof_memory(
    pre: KernelK, mid: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>, holder: LockThreadId,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(p) ==> pre.prc_mp.dom().contains(p) && !pre.prc_mp.spec_index(p).view().zombie,
        killer_prc_ptr != Some(prc_ptr),
        free_dead_caller_commit_eof_transition_framing(pre, mid, cpu_id, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        kill_leave_process_eof_transition_framing(mid, post, prc_ptr, victim_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.spec_index(caller_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().owning_ctn == owner,
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> t == victim_ptr || t == caller_ptr || pre.thrd_mp.spec_index(t).view().state is RUNNING,
        page_array_wf(mid.pg_arr),
        container_objects_wf(mid.ctn_mp),
        mid.prc_mp.perms_wf(),
        mid.thrd_mp.perms_wf(),
        mid.allc_4k_mp.perms_wf(),
        mid.allc_4k_mp.spec_index(allc_ptr).wf(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).view().inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
        mid.subsystems_inv(),
        mid.memory_management_inv(),
        container_process_wf(mid.ctn_mp, mid.prc_mp),
        container_thread_wf(mid.ctn_mp, mid.thrd_mp),
        post.subsystems_inv(),
    ensures post.memory_management_inv(),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    reveal(kill_leave_process_eof_transition_framing);
    let victim = pre.thrd_mp.spec_index(victim_ptr).view();
    let ctn_ptr = victim.owning_ctn;
    assert(victim.owning_prc == prc_ptr && pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr) by { reveal(process_thread_wf); };
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, victim_ptr); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, prc_ptr);
    container_process_thread_quota_sums_bounded(&pre, ctn_ptr, prc_ptr, victim_ptr);
    let dp4k = victim.quota_4k as int;
    let dp2m = victim.quota_2m as int;
    let dp1g = victim.quota_1g as int;
    assert(post.memory_management_inv()) by {
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
        assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(mid, post); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(mid.thrd_mp, post.thrd_mp, mid.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
            thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(mid.thrd_mp, post.thrd_mp, mid.pg_arr, post.pg_arr);
            thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(mid.thrd_mp, post.thrd_mp, mid.pg_arr, post.pg_arr);
            thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(mid.thrd_mp, post.thrd_mp, mid.pg_arr, post.pg_arr);
        };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_match_preserved_for_process_fields_eq(mid.prc_mp, post.prc_mp, post.pt_mp); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
        assert({
            &&& container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)
            &&& container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)
            &&& container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)
        }) by {
            one_process_and_thread_changed_implies_container_quota_fold_sums_changed_by_forall(mid.ctn_mp, mid.prc_mp, post.prc_mp, mid.thrd_mp, post.thrd_mp, ctn_ptr, prc_ptr, victim_ptr, dp4k, dp2m, dp1g, -dp4k, -dp2m, -dp1g);
            reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_quota_sum_2m_wf); reveal(container_allocator_quota_sum_1g_wf); reveal(container_allocator_wf);
        };
    };
}

/// The process part of `kill_free_victim_dead_caller_eof`.
proof fn kill_free_victim_dead_caller_eof_process(
    pre: KernelK, mid: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>, holder: LockThreadId,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(p) ==> pre.prc_mp.dom().contains(p) && !pre.prc_mp.spec_index(p).view().zombie,
        killer_prc_ptr != Some(prc_ptr),
        free_dead_caller_commit_eof_transition_framing(pre, mid, cpu_id, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        kill_leave_process_eof_transition_framing(mid, post, prc_ptr, victim_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.spec_index(caller_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().owning_ctn == owner,
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> t == victim_ptr || t == caller_ptr || pre.thrd_mp.spec_index(t).view().state is RUNNING,
        page_array_wf(mid.pg_arr),
        container_objects_wf(mid.ctn_mp),
        mid.prc_mp.perms_wf(),
        mid.thrd_mp.perms_wf(),
        mid.allc_4k_mp.perms_wf(),
        mid.allc_4k_mp.spec_index(allc_ptr).wf(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).view().inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
        mid.subsystems_inv(),
        mid.memory_management_inv(),
        container_tree_wf(mid.rt_ctn, mid.ctn_mp),
        container_process_wf(mid.ctn_mp, mid.prc_mp),
        container_process_tree_wf(mid.ctn_mp, mid.prc_mp),
        process_kill_mark_wf(mid.ctn_mp, mid.prc_mp),
        container_kill_mark_wf(mid.ctn_mp, mid.prc_mp),
        cpu_set_kill_mark_wf(mid.ctn_mp, mid.cpu_set_mp, mid.prc_mp),
        process_state_lock_wf(mid.prc_mp),
        container_endpoint_wf(mid.ctn_mp, mid.edp_mp),
        container_cpu_wf(mid.ctn_mp, mid.cpu_set_mp, mid.cpu_arr),
        thread_endpoint_descriptors_wf(mid.thrd_mp, mid.edp_mp),
        thread_endpoint_queue_wf(mid.thrd_mp, mid.edp_mp),
        container_thread_endpoint_wf(mid.ctn_mp, mid.thrd_mp, mid.edp_mp),
        container_scheduler_wf(mid.ctn_mp, mid.sched_mp),
        container_cpu_set_wf(mid.ctn_mp, mid.cpu_set_mp),
        container_cpu_offline_flags_wf(mid.ctn_mp, mid.cpu_offline_mp),
        container_pcid_allocator_wf(mid.ctn_mp, mid.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(mid.pcid_allc_mp, mid.pcid_counters_mp),
        pcid_free_stack_wf(mid.pcid_allc_mp, mid.pcid_counters_mp),
        process_pcid_counter_wf(mid.ctn_mp, mid.prc_mp, mid.pcid_counters_mp),
        thread_pcid_counter_reservation_wf(mid.ctn_mp, mid.thrd_mp, mid.pcid_allc_mp, mid.pcid_counters_mp),
        thread_scheduler_wf(mid.ctn_mp, mid.thrd_mp, mid.sched_mp),
        container_thread_wf(mid.ctn_mp, mid.thrd_mp),
        process_cpu_wf(mid.prc_mp, mid.cpu_arr),
        process_thread_wf(mid.prc_mp, mid.thrd_mp),
        process_emptied_threads_wf(mid.prc_mp, mid.thrd_mp),
        thread_cpu_wf(mid.thrd_mp, mid.cpu_arr),
        thread_zombie_wf(mid.ctn_mp, mid.prc_mp, mid.thrd_mp),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    thread_objects_wf_at(pre.thrd_mp, caller_ptr); thread_caller_callee_wf_at(pre.thrd_mp, victim_ptr); thread_caller_callee_wf_at(pre.thrd_mp, caller_ptr);
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, caller_ptr);
    reveal(free_dead_caller_commit_eof_transition_framing);
    reveal(kill_leave_process_eof_transition_framing);
    let victim = pre.thrd_mp.spec_index(victim_ptr).view();
    let ctn_ptr = victim.owning_ctn;
    assert(victim.owning_prc == prc_ptr && pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr) by { reveal(process_thread_wf); };
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, victim_ptr); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, prc_ptr);
    process_objects_wf_at(mid.prc_mp, prc_ptr);
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_tree_fields_eq(mid.ctn_mp, mid.prc_mp, post.prc_mp); reveal(container_process_tree_wf); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(mid.thrd_mp, post.thrd_mp, mid.edp_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_endpoint_waiting_eq(mid.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(mid.ctn_mp, post.ctn_mp, mid.thrd_mp, post.thrd_mp, mid.edp_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(mid.ctn_mp, post.ctn_mp, mid.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_process_at(mid.prc_mp, mid.thrd_mp, prc_ptr, victim_ptr); reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(mid.thrd_mp, post.thrd_mp, mid.cpu_arr, post.cpu_arr); };
    };
}

/// The kill section that freed the victim's dead caller (`free_dead_caller_commit`, `pre` to `mid`) and made the victim leave its marked
/// process as a dangling thread (`mid` to `post`) keeps the kernel invariant: the commit's closure gives every part but the call links
/// on `mid`, the leave keeps them, and the call links close over both.
pub(crate) proof fn kill_free_victim_dead_caller_eof(
    pre: KernelK, mid: KernelK, post: KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>, holder: LockThreadId,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(p) ==> pre.prc_mp.dom().contains(p) && !pre.prc_mp.spec_index(p).view().zombie,
        killer_prc_ptr != Some(prc_ptr),
        free_dead_caller_commit_eof_transition_framing(pre, mid, cpu_id, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        kill_leave_process_eof_transition_framing(mid, post, prc_ptr, victim_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.spec_index(caller_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().owning_ctn == owner,
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        pre.thrd_mp.dom().contains(victim_ptr),
        pre.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(victim_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        pre.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(holder),
        forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).locking_thread()]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locked_by_thread(holder) ==> t == victim_ptr || t == caller_ptr || pre.thrd_mp.spec_index(t).view().state is RUNNING,
        page_array_wf(mid.pg_arr),
        container_objects_wf(mid.ctn_mp),
        mid.prc_mp.perms_wf(),
        mid.thrd_mp.perms_wf(),
        mid.allc_4k_mp.perms_wf(),
        mid.allc_4k_mp.spec_index(allc_ptr).wf(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).view().inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(victim_ptr).view().inv(),
    ensures post.inv(),
{
    page_ptr_valid_implies_page_index_valid();
    assert(page_ptr_valid(caller_ptr)) by { thread_pages_wf_at(pre.thrd_mp, pre.pg_arr, caller_ptr); };
    assert(pre.pg_arr.spec_index(page_ptr2page_index(caller_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread })) by { thread_pages_wf_at(pre.thrd_mp, pre.pg_arr, caller_ptr); };
    thread_objects_wf_at(pre.thrd_mp, caller_ptr); thread_caller_callee_wf_at(pre.thrd_mp, victim_ptr); thread_caller_callee_wf_at(pre.thrd_mp, caller_ptr);
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, caller_ptr);
    free_dead_caller_commit_eof_all_but_call_links(pre, mid, cpu_id, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    reveal(free_dead_caller_commit_eof_transition_framing);
    reveal(kill_leave_process_eof_transition_framing);
    let victim = pre.thrd_mp.spec_index(victim_ptr).view();
    let ctn_ptr = victim.owning_ctn;
    assert(victim.owning_prc == prc_ptr && pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr) by { reveal(process_thread_wf); };
    container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, victim_ptr); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, prc_ptr);
    container_process_thread_quota_sums_bounded(&pre, ctn_ptr, prc_ptr, victim_ptr);
    assert(post.subsystems_inv()) by {
        assert(process_objects_wf(post.prc_mp)) by { reveal(process_objects_wf); };
        assert(thread_objects_wf(post.thrd_mp)) by {
            reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
            reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
            reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
        };
    };
    kill_free_victim_dead_caller_eof_memory(pre, mid, post, cpu_id, prc_ptr, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr, holder);
    kill_free_victim_dead_caller_eof_process(pre, mid, post, cpu_id, prc_ptr, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr, holder);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { reveal(cpu_dirty_map_process_pcid_match); };
}
} // verus!
