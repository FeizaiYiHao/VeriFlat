use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_eof::kill_container_retire_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_eof_entry::*;

verus! {
/// Retiring the childless container, a leaf below `parent_ptr` with an empty subtree, keeps the container tree well
/// formed.
pub(crate) proof fn kill_container_retire_eof_container_tree(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures container_tree_wf(post.rt_ctn, post.ctn_mp),
{
    reveal(kill_container_retire_eof_transition_framing);
    let target = pre.ctn_mp.spec_index(ctn_ptr);
    container_perms_wf_at(pre.ctn_mp, ctn_ptr);
    container_root_wf_at(pre.rt_ctn, pre.ctn_mp, pre.rt_ctn);
    assert(ctn_ptr != pre.rt_ctn && pre.ctn_mp.dom().contains(pre.rt_ctn)) by { reveal(container_root_wf); };
    container_linkedlist_wf_at(pre.rt_ctn, pre.ctn_mp, ctn_ptr); container_perms_wf_at(pre.ctn_mp, parent_ptr);
    assert(container_root_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_root_wf); };
    assert(container_children_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_children_parent_wf); no_duplicates_implies_remove_value_removes_only_that_value::<RwLockContainerPtr>(); };
    assert(container_linkedlist_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_linkedlist_wf); reveal(container_children_parent_wf); no_duplicates_implies_remove_value_removes_only_that_value::<RwLockContainerPtr>(); };
    assert(container_uppertree_seq_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_parent_wf); };
    assert(container_subtree_set_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_subtree_set_wf); };
    assert(container_uppertree_seq_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_wf); broadcast use kill_container_retire_eof_subtree_empty; };
    assert(container_subtree_uppertree_agree_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_subtree_uppertree_agree_wf); };
}

/// Retiring the container together with its scheduler, cpu set, offline request table, and PCID allocator keeps the
/// container-object maps and their links to containers well formed; no cpu belongs to the retired container.
pub(crate) proof fn kill_container_retire_eof_container_objects(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        scheduler_perms_wf(post.sched_mp),
        cpu_set_perms_wf(post.cpu_set_mp),
        pcid_allocator_perms_wf(post.pcid_allc_mp),
        pcid_allocator_free_stack_wf(post.pcid_allc_mp),
        pcid_counters_perms_wf(post.pcid_cnt_mp),
        pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_cnt_mp),
        pcid_allocator_pcid_counters_partition_wf(post.pcid_allc_mp, post.pcid_cnt_mp),
        cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_cnt_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, ctn_ptr); container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    container_cpu_offline_flags_wf_container_at(pre.ctn_mp, pre.cpu_offline_mp, ctn_ptr); container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, ctn_ptr);
    assert(scheduler_perms_wf(post.sched_mp)) by { reveal(scheduler_perms_wf); };
    assert(cpu_set_perms_wf(post.cpu_set_mp)) by { reveal(cpu_set_perms_wf); };
    assert(pcid_allocator_perms_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_perms_wf); };
    assert(pcid_allocator_free_stack_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_free_stack_wf); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_cnt_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    let retired_allocator = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allocator;
    let retired_table = pcid_counters_ptr(retired_allocator);
    pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, retired_allocator);
    assert(pcid_allocator_pcid_counters_partition_wf(post.pcid_allc_mp, post.pcid_cnt_mp)) by {
        reveal(pcid_allocator_pcid_counters_partition_wf);
        assert forall|allocator: RwLockPcidAllocatorPtr, pcid: Pcid|
            post.pcid_allc_mp.dom().contains(allocator) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID implies {
                let object = post.pcid_allc_mp.spec_index(allocator);
                let table = pcid_counters_ptr(allocator);
                &&& post.pcid_cnt_mp.dom().contains(table)
                &&& #[trigger] object.view().free_stack.view().contains(pcid) == (
                    post.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().count == 0
                        && !object.view_ghost().reserved.dom().contains(pcid)
                )
            } by {
                let table = pcid_counters_ptr(allocator);
                pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, allocator);
                assert(table != retired_table);
                pcid_allocator_pcid_counters_partition_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, allocator, pcid);
            };
    };
    assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { reveal(container_scheduler_wf); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_cnt_mp)) by {
        reveal(process_pcid_counter_wf);
        assert forall|process: RwLockProcessPtr| #[trigger] post.prc_mp.dom().contains(process) implies {
            let p = post.prc_mp.spec_index(process);
            let owner = p.view_rodata().view().owning_container;
            let pcid = p.view().pcid;
            let table = pcid_counters_ptr(post.ctn_mp.spec_index(owner).view_rodata().view().pcid_allocator);
            &&& post.ctn_mp.dom().contains(owner)
            &&& post.pcid_cnt_mp.dom().contains(table)
            &&& pcid_valid(pcid)
            &&& pcid == p.view_rodata().view().pcid
            &&& pcid != KERNEL_DEFAULT_PCID
            &&& post.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(process) == !p.view().zombie
        } by {
            container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, process);
            process_pcid_counter_wf_process_at(pre.ctn_mp, pre.prc_mp, pre.pcid_cnt_mp, process);
            let owner = pre.prc_mp.spec_index(process).view_rodata().view().owning_container;
            let allocator = pre.ctn_mp.spec_index(owner).view_rodata().view().pcid_allocator;
            assert(owner != ctn_ptr);
            container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, owner);
            pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, allocator);
            assert(pcid_counters_ptr(allocator) != retired_table);
        };
        assert forall|table: RwLockPcidCountersPtr, pcid: Pcid, process: RwLockProcessPtr|
            post.pcid_cnt_mp.dom().contains(table) && pcid_valid(pcid)
                && #[trigger] post.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().holders.view().contains(process) implies {
                let p = post.prc_mp.spec_index(process);
                let owner = p.view_rodata().view().owning_container;
                &&& post.prc_mp.dom().contains(process)
                &&& !p.view().zombie
                &&& p.view().pcid == pcid
                &&& owner == post.pcid_cnt_mp.spec_index(table).owning_container.view()
                &&& post.ctn_mp.dom().contains(owner)
                &&& table == pcid_counters_ptr(post.ctn_mp.spec_index(owner).view_rodata().view().pcid_allocator)
            } by {
                process_pcid_counter_wf_holder_at(pre.ctn_mp, pre.prc_mp, pre.pcid_cnt_mp, table, pcid, process);
                container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, process);
            };
    };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); reveal(container_cpu_set_wf); };
}

/// Retiring the container, which owns no thread, endpoint, or indirect thread, keeps the thread and endpoint links to
/// containers well formed.
pub(crate) proof fn kill_container_retire_eof_container_threads(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        container_endpoint_wf(post.ctn_mp, post.ep_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp),
        container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_cnt_mp),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, ctn_ptr);
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { reveal(container_endpoint_wf); broadcast use kill_container_retire_eof_no_endpoint; };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by {
        reveal(container_thread_endpoint_wf); reveal(container_thread_wf); reveal(container_endpoint_wf); reveal(thread_endpoint_ref_counter_wf);
        broadcast use kill_container_retire_eof_no_endpoint;
    };
    assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_thread_scheduler_wf); reveal(container_thread_wf); reveal(container_scheduler_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(container_thread_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_cnt_mp)) by {
        reveal(thread_pcid_counter_reservation_wf);
        let retired_allocator = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allocator;
        let retired_table = pcid_counters_ptr(retired_allocator);
        pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, retired_allocator);
        assert forall|thread: RwLockThreadPtr|
            post.thrd_mp.dom().contains(thread) && (#[trigger] post.thrd_mp.spec_index(thread).view().reserved_pcid).view() is Some implies {
                let t = post.thrd_mp.spec_index(thread).view();
                let pcid = t.reserved_pcid.view()->Some_0;
                let allocator = post.ctn_mp.spec_index(t.owning_container).view_rodata().view().pcid_allocator;
                let table = pcid_counters_ptr(allocator);
                &&& post.ctn_mp.dom().contains(t.owning_container)
                &&& post.pcid_allc_mp.dom().contains(allocator)
                &&& post.pcid_cnt_mp.dom().contains(table)
                &&& pcid_valid(pcid)
                &&& pcid != KERNEL_DEFAULT_PCID
                &&& post.pcid_allc_mp.spec_index(allocator).view_ghost().reserved.dom().contains(pcid)
                &&& post.pcid_allc_mp.spec_index(allocator).view_ghost().reserved[pcid] == thread
                &&& post.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().count == 0
            } by {
                thread_pcid_counter_reservation_wf_thread_at(pre.ctn_mp, pre.thrd_mp, pre.pcid_allc_mp, pre.pcid_cnt_mp, thread);
                container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, thread);
                let owner = pre.thrd_mp.spec_index(thread).view().owning_container;
                let allocator = pre.ctn_mp.spec_index(owner).view_rodata().view().pcid_allocator;
                assert(owner != ctn_ptr);
                container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, owner);
                pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, allocator);
                assert(pcid_counters_ptr(allocator) != retired_table);
            };
        assert forall|allocator: RwLockPcidAllocatorPtr, pcid: Pcid|
            post.pcid_allc_mp.dom().contains(allocator)
                && #[trigger] post.pcid_allc_mp.spec_index(allocator).view_ghost().reserved.dom().contains(pcid) implies {
                let object = post.pcid_allc_mp.spec_index(allocator);
                let table = pcid_counters_ptr(allocator);
                let thread = object.view_ghost().reserved[pcid];
                &&& pcid_valid(pcid)
                &&& pcid != KERNEL_DEFAULT_PCID
                &&& post.pcid_cnt_mp.dom().contains(table)
                &&& post.pcid_cnt_mp.spec_index(table).cells.spec_index(pcid).view().view().count == 0 ==> {
                    &&& post.thrd_mp.dom().contains(thread)
                    &&& post.thrd_mp.spec_index(thread).view().reserved_pcid.view() == Some(pcid)
                    &&& post.thrd_mp.spec_index(thread).view().owning_container == object.view().owning_container.view()
                }
            } by {
                pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_cnt_mp, allocator);
                assert(pcid_counters_ptr(allocator) != retired_table);
            };
    };
}

/// Retiring the container, which owns no process and holds no kill mark of a remaining container, process, or cpu set,
/// keeps the process links to containers and every kill mark well formed.
pub(crate) proof fn kill_container_retire_eof_container_processes(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        container_process_wf(post.ctn_mp, post.prc_mp),
        per_container_process_tree_wf(post.ctn_mp, post.prc_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        post.ctn_mp.spec_index(post.rt_ctn).view_ghost().owned_processes.view().contains(post.ctn_mp.spec_index(post.rt_ctn).view().root_process),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_perms_wf_at(pre.ctn_mp, ctn_ptr);
    assert(ctn_ptr != pre.rt_ctn && pre.ctn_mp.dom().contains(pre.rt_ctn)) by { reveal(container_root_wf); };
    container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(per_container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(per_container_process_tree_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); reveal(container_process_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); reveal(container_children_parent_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); reveal(container_cpu_set_wf); };
}

/// Retiring the container, which owns no cpu, keeps every cpu's dirty map and TLB well formed.
pub(crate) proof fn kill_container_retire_eof_tlb(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pt_mp, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    reveal(kill_container_retire_eof_transition_framing);
    assert(structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(structure_cache_wf); };
    assert(cpu_dirty_map_process_in_cpu_container(post.ctn_mp, post.cpu_set_mp, post.cpu_arr, post.pcid_needflush, post.cpu_tlb)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf); container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    };
}
} // verus!
