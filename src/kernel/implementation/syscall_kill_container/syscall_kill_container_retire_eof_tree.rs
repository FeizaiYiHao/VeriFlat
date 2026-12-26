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
    container_objects_wf_at(pre.ctn_mp, ctn_ptr);
    container_root_wf_at(pre.rt_ctn, pre.ctn_mp, pre.rt_ctn);
    assert(ctn_ptr != pre.rt_ctn && pre.ctn_mp.dom().contains(pre.rt_ctn)) by { reveal(container_root_wf); };
    container_linkedlist_wf_at(pre.rt_ctn, pre.ctn_mp, ctn_ptr); container_objects_wf_at(pre.ctn_mp, parent_ptr);
    assert(container_root_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_root_wf); };
    assert(container_children_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_children_parent_wf); no_duplicates_implies_remove_value_removes_only_that_value::<RwLockContainerPtr>(); };
    assert(container_linkedlist_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_linkedlist_wf); no_duplicates_implies_remove_value_removes_only_that_value::<RwLockContainerPtr>(); };
    assert(container_uppertree_seq_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_parent_wf); };
    assert(container_subtree_set_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_subtree_set_wf); };
    assert(container_uppertree_seq_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_wf); broadcast use kill_container_retire_eof_subtree_empty; };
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
        scheduler_objects_wf(post.sched_mp),
        cpu_set_objects_wf(post.cpu_set_mp),
        pcid_allocator_objects_wf(post.pcid_allc_mp),
        cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, ctn_ptr); container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    container_cpu_offline_flags_wf_container_at(pre.ctn_mp, pre.cpu_offline_mp, ctn_ptr); container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, ctn_ptr);
    assert(scheduler_objects_wf(post.sched_mp)) by { reveal(scheduler_objects_wf); };
    assert(cpu_set_objects_wf(post.cpu_set_mp)) by { reveal(cpu_set_objects_wf); };
    assert(pcid_allocator_objects_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_objects_wf); };
    assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { reveal(container_scheduler_wf); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); reveal(container_cpu_set_wf); };
}

/// Retiring the container together with its PCID allocator and counter table keeps the PCID allocator, counter, free-stack,
/// process-counter, and thread-reservation links well formed.
pub(crate) proof fn kill_container_retire_eof_pcid_counters(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        pcid_allocator_reservations_wf(post.pcid_allc_mp),
        pcid_counters_objects_wf(post.pcid_counters_mp),
        pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, ctn_ptr);
    assert(pcid_allocator_reservations_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_reservations_wf); };
    assert(pcid_counters_objects_wf(post.pcid_counters_mp)) by { reveal(pcid_counters_objects_wf); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    let retired_allocator = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr;
    pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_counters_mp, retired_allocator);
    assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); reveal(container_process_wf); reveal(container_pcid_allocator_wf); reveal(pcid_allocator_pcid_counters_wf); };
    kill_container_retire_eof_thread_pcid_reservations(pre, post, ctn_ptr, parent_ptr, owner_ptr);
}

/// Retiring the container keeps the reservations of every remaining PCID allocator.
proof fn kill_container_retire_eof_reservations_kept(pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr)
    requires kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p)]
            post.pcid_allc_mp.dom().contains(pa)
                ==> post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p) == pre.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p),
{
    reveal(kill_container_retire_eof_transition_framing);
}

/// Retiring the container, which owns no thread, together with its PCID allocator and counter table keeps the thread
/// reservations well formed.
proof fn kill_container_retire_eof_thread_pcid_reservations(
    pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr,
)
    requires
        pre.inv(),
        kill_container_retire_eof_transition_framing(pre, post, ctn_ptr, parent_ptr, owner_ptr),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, ctn_ptr);
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
        kill_container_retire_eof_reservations_kept(pre, post, ctn_ptr, parent_ptr, owner_ptr);
        reveal(thread_pcid_counter_reservation_wf); reveal(container_thread_wf); reveal(pcid_allocator_pcid_counters_wf);
    };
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
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, ctn_ptr);
    assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { reveal(container_endpoint_wf); broadcast use kill_container_retire_eof_no_endpoint; };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by {
        reveal(container_thread_endpoint_wf); reveal(container_thread_wf); reveal(container_endpoint_wf); reveal(thread_endpoint_descriptors_wf);
        broadcast use kill_container_retire_eof_no_endpoint;
    };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(thread_scheduler_wf); reveal(container_thread_wf); reveal(container_scheduler_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(container_thread_wf); };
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
        container_process_tree_wf(post.ctn_mp, post.prc_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
{
    reveal(kill_container_retire_eof_transition_framing);
    container_objects_wf_at(pre.ctn_mp, ctn_ptr);
    assert(ctn_ptr != pre.rt_ctn && pre.ctn_mp.dom().contains(pre.rt_ctn)) by { reveal(container_root_wf); };
    container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_tree_wf); };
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
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    reveal(kill_container_retire_eof_transition_framing);
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(cpu_dirty_map_process_in_cpu_container(post.ctn_mp, post.cpu_set_mp, post.cpu_arr, post.pcid_needflush, post.cpu_tlb)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf); container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    };
}
} // verus!
