use vstd::prelude::*;
use crate::*;
use super::*;

verus! {
/// EOF closure of `publish_staged_container_root`: every container's upper-tree sequence holds containers at their depths.
proof fn publish_staged_container_root_eof_container_uppertree_seq_positions(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        container_objects_wf(pre.ctn_mp),
        container_subtree_set_wf(pre.rt_ctn, pre.ctn_mp),
        container_uppertree_seq_wf(pre.rt_ctn, pre.ctn_mp),
        pre.ctn_mp.dom().contains(parent_ctn_ptr),
        !pre.ctn_mp.dom().contains(container_page),
        container_objects_wf(post.ctn_mp),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|c: RwLockContainerPtr, u: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c).view().uppertree_seq.view().contains(u)]
            post.ctn_mp.dom().contains(c) && post.ctn_mp.spec_index(c).view().uppertree_seq.view().contains(u) ==> {
                &&& post.ctn_mp.dom().contains(u)
                &&& post.ctn_mp.spec_index(c).view().uppertree_seq.view().spec_index(post.ctn_mp.spec_index(u).view_rodata().view().depth as int) == u
            },
{
    assert(container_tree_fields_wf(pre.ctn_mp)) by { reveal(container_objects_wf); };
    assert(container_tree_fields_wf(post.ctn_mp)) by { reveal(container_objects_wf); };
    assert(!pre.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().contains(parent_ctn_ptr)) by { container_uppertree_seq_not_self(pre.rt_ctn, pre.ctn_mp, parent_ctn_ptr); };
    reveal(publish_staged_container_root_eof_transition_framing); reveal(container_uppertree_seq_wf); reveal(container_tree_fields_wf); reveal(container_subtree_set_wf);
    seq_push_implies_contains::<RwLockContainerPtr>(); seq_push_absent_implies_no_duplicates_and_index_of::<RwLockContainerPtr>();
}

/// EOF closure of `publish_staged_container_root`: every container lies in its ancestors' subtrees and extends their upper-tree
/// sequences.
proof fn publish_staged_container_root_eof_container_uppertree_seq_prefixes(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        container_objects_wf(post.ctn_mp),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|c: RwLockContainerPtr, u: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c).view().uppertree_seq.view().contains(u)]
            post.ctn_mp.dom().contains(c) && post.ctn_mp.spec_index(c).view().uppertree_seq.view().contains(u) ==> {
                &&& post.ctn_mp.spec_index(u).view_ghost().subtree_set.view().contains(c)
                &&& post.ctn_mp.spec_index(u).view().uppertree_seq.view() =~= post.ctn_mp.spec_index(c).view().uppertree_seq.view().subrange(0, post.ctn_mp.spec_index(u).view_rodata().view().depth as int)
            },
{
    assert(container_tree_fields_wf(pre.ctn_mp)) by { reveal(container_objects_wf); };
    assert(container_tree_fields_wf(post.ctn_mp)) by { reveal(container_objects_wf); };
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions); reveal(container_uppertree_seq_wf); reveal(container_tree_fields_wf);
    reveal(container_subtree_set_wf); seq_push_implies_contains::<RwLockContainerPtr>(); seq_push_absent_implies_no_duplicates_and_index_of::<RwLockContainerPtr>();
}

pub(super) proof fn publish_staged_container_root_eof_container_tree_wf(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        container_tree_wf(post.rt_ctn, post.ctn_mp),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert(container_root_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_root_wf); };
    assert(container_children_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_children_parent_wf); seq_push_implies_contains::<RwLockContainerPtr>(); };
    assert(container_linkedlist_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_linkedlist_wf); reveal(container_children_parent_wf); reveal(container_root_wf); };
    assert(container_tree_fields_wf(pre.ctn_mp)) by { reveal(container_objects_wf); };
    assert(container_uppertree_seq_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_parent_wf); reveal(container_tree_fields_wf); seq_push_implies_contains::<RwLockContainerPtr>(); };
    assert(container_subtree_set_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_subtree_set_wf); reveal(container_uppertree_seq_wf); reveal(container_tree_fields_wf); seq_push_implies_contains::<RwLockContainerPtr>(); };
    assert(container_uppertree_seq_wf(post.rt_ctn, post.ctn_mp)) by {
        publish_staged_container_root_eof_container_uppertree_seq_positions(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        publish_staged_container_root_eof_container_uppertree_seq_prefixes(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(container_uppertree_seq_wf);
    };
}

/// The new container owns no endpoint and no thread holds a descriptor into it; every other endpoint relation is unchanged.
pub(super) proof fn publish_staged_container_root_eof_container_endpoint_relations_wf(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by {
        assert(forall|c: RwLockContainerPtr|
            #![trigger post.ctn_mp.spec_index(c).view_ghost().owned_edps]
            post.ctn_mp.dom().contains(c) && c != container_page ==> post.ctn_mp.spec_index(c).view_ghost().owned_edps == pre.ctn_mp.spec_index(c).view_ghost().owned_edps);
        assert(forall|e: RwLockEndpointPtr| #![trigger post.ctn_mp.spec_index(container_page).view_ghost().owned_edps.view().contains(e)] !post.ctn_mp.spec_index(container_page).view_ghost().owned_edps.view().contains(e));
        reveal(container_endpoint_wf);
    };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); reveal(container_endpoint_wf); reveal(container_thread_endpoint_wf); };
}

/// Publishing the new container keeps the threads of every existing process.
proof fn publish_staged_container_root_eof_owned_thrds_kept(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|p: RwLockProcessPtr, t: RwLockThreadPtr| #![trigger post.prc_mp.spec_index(p).view().owned_thrds.view().contains(t)]
            pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).view().owned_thrds.view().contains(t) == pre.prc_mp.spec_index(p).view().owned_thrds.view().contains(t),
{
    reveal(publish_staged_container_root_eof_transition_framing);
}

/// Publishing the new container keeps the free stack of every existing PCID allocator.
proof fn publish_staged_container_root_eof_pcid_free_stacks_kept(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa) ==> post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p) == pre.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p),
{
    reveal(publish_staged_container_root_eof_transition_framing);
}

/// Publishing the new container keeps the reservations of every existing PCID allocator.
proof fn publish_staged_container_root_eof_reservations_kept(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa)
                ==> post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p) == pre.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p),
{
    reveal(publish_staged_container_root_eof_transition_framing);
}

/// Publishing the new container keeps the holders of every existing PCID counter cell.
proof fn publish_staged_container_root_eof_pcid_holders_kept(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|table: RwLockPcidCountersPtr, c: Pcid, p: RwLockProcessPtr|
            #![trigger post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)]
            pre.pcid_counters_mp.dom().contains(table)
                ==> post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)
                    == pre.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p),
{
    reveal(publish_staged_container_root_eof_transition_framing);
}

/// Part of `publish_staged_container_root_eof_process_thread_wf`, in its own query: every thread a process owns after the
/// publish is in the thread map, names that process, and sits in its thread list.
proof fn publish_staged_container_root_eof_process_thread_owned(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|p_ptr: RwLockProcessPtr, t_ptr: RwLockThreadPtr| #![trigger post.prc_mp.spec_index(p_ptr).view().owned_thrds.view().contains(t_ptr)]
        post.prc_mp.dom().contains(p_ptr) && post.prc_mp.spec_index(p_ptr).view().owned_thrds.view().contains(t_ptr)
        ==> post.thrd_mp.dom().contains(t_ptr) && post.thrd_mp.spec_index(t_ptr).view().owning_prc == p_ptr
            && post.thrd_mp.spec_index(t_ptr).view().owning_ctn == post.prc_mp.spec_index(p_ptr).view_rodata().view().owning_ctn
            && post.thrd_mp.spec_index(t_ptr).view().prc_depth == post.prc_mp.spec_index(p_ptr).view_rodata().view().depth
            && post.thrd_mp.spec_index(t_ptr).view().prc_pt_ptr == post.prc_mp.spec_index(p_ptr).view().pt_ptr
            && post.prc_mp.spec_index(p_ptr).view().owned_thrds.map().dom().contains(post.thrd_mp.spec_index(t_ptr).view().prc_linkedlist_node.addr())
            && post.prc_mp.spec_index(p_ptr).view().owned_thrds.map().spec_index(post.thrd_mp.spec_index(t_ptr).view().prc_linkedlist_node.addr()) == t_ptr
            && !post.thrd_mp.spec_index(t_ptr).view().prc_linkedlist_node.is_init(),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert forall|p_ptr: RwLockProcessPtr, t_ptr: RwLockThreadPtr| #![trigger post.prc_mp.spec_index(p_ptr).view().owned_thrds.view().contains(t_ptr)]
        post.prc_mp.dom().contains(p_ptr) && post.prc_mp.spec_index(p_ptr).view().owned_thrds.view().contains(t_ptr)
        implies post.thrd_mp.dom().contains(t_ptr) && post.thrd_mp.spec_index(t_ptr).view().owning_prc == p_ptr
            && post.thrd_mp.spec_index(t_ptr).view().owning_ctn == post.prc_mp.spec_index(p_ptr).view_rodata().view().owning_ctn
            && post.thrd_mp.spec_index(t_ptr).view().prc_depth == post.prc_mp.spec_index(p_ptr).view_rodata().view().depth
            && post.thrd_mp.spec_index(t_ptr).view().prc_pt_ptr == post.prc_mp.spec_index(p_ptr).view().pt_ptr
            && post.prc_mp.spec_index(p_ptr).view().owned_thrds.map().dom().contains(post.thrd_mp.spec_index(t_ptr).view().prc_linkedlist_node.addr())
            && post.prc_mp.spec_index(p_ptr).view().owned_thrds.map().spec_index(post.thrd_mp.spec_index(t_ptr).view().prc_linkedlist_node.addr()) == t_ptr
            && !post.thrd_mp.spec_index(t_ptr).view().prc_linkedlist_node.is_init() by {
        publish_staged_container_root_eof_owned_thrds_kept(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(process_thread_wf);
    };
}

/// Part of `publish_staged_container_root_eof_process_thread_wf`, in its own query: a thread carrying a kill mark after the
/// publish is write-held, not waiting for a reply, and, unless dangling, its process carries the mark and is write-held by
/// the same thread.
proof fn publish_staged_container_root_eof_process_thread_killed(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|t_ptr: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t_ptr).being_killed()] post.thrd_mp.dom().contains(t_ptr) && post.thrd_mp.spec_index(t_ptr).being_killed() ==> {
        let process = post.prc_mp.spec_index(post.thrd_mp.spec_index(t_ptr).view().owning_prc);
        &&& post.thrd_mp.spec_index(t_ptr).locking_thread() is Write
        &&& !post.thrd_mp.spec_index(t_ptr).view().state.is_reply_waiting()
        &&& !thread_is_dangling(post.thrd_mp.spec_index(t_ptr)) ==> {
            &&& process.being_killed()
            &&& process.locking_thread() is Write
            &&& post.thrd_mp.spec_index(t_ptr).locking_thread()->Write_thrd_id == process.locking_thread()->Write_thrd_id
        }
    },
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert forall|t_ptr: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t_ptr).being_killed()] post.thrd_mp.dom().contains(t_ptr) && post.thrd_mp.spec_index(t_ptr).being_killed() implies {
        let process = post.prc_mp.spec_index(post.thrd_mp.spec_index(t_ptr).view().owning_prc);
        &&& post.thrd_mp.spec_index(t_ptr).locking_thread() is Write
        &&& !post.thrd_mp.spec_index(t_ptr).view().state.is_reply_waiting()
        &&& !thread_is_dangling(post.thrd_mp.spec_index(t_ptr)) ==> {
            &&& process.being_killed()
            &&& process.locking_thread() is Write
            &&& post.thrd_mp.spec_index(t_ptr).locking_thread()->Write_thrd_id == process.locking_thread()->Write_thrd_id
        }
    } by { reveal(process_thread_wf); };
}

/// The new process owns no thread and every other process keeps its threads.
pub(super) proof fn publish_staged_container_root_eof_process_thread_wf(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures process_thread_wf(post.prc_mp, post.thrd_mp),
{
    publish_staged_container_root_eof_process_thread_owned(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_process_thread_killed(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by {
        reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions); reveal(process_thread_wf);
    };
}

pub(super) proof fn publish_staged_container_root_eof_container_relations_wf(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(pcid_allocator_page),
        post.subsystems_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        container_process_wf(post.ctn_mp, post.prc_mp),
        container_process_tree_wf(post.ctn_mp, post.prc_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
        thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        process_thread_wf(post.prc_mp, post.thrd_mp),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { reveal(container_scheduler_wf); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); reveal(container_objects_wf); };
    assert(process_tree_wf(process_page, set![process_page], post.prc_mp,)) by {
        reveal(process_root_wf); reveal(process_children_parent_wf); reveal(process_linkedlist_wf); reveal(process_uppertree_seq_parent_wf); reveal(process_subtree_set_wf);
        reveal(process_uppertree_seq_wf);
    };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_tree_wf); reveal(container_process_wf); process_no_change_to_tree_fields_implies_wf_forall(); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by {
        publish_staged_container_root_eof_pcid_free_stacks_kept(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf);
    };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by {
        publish_staged_container_root_eof_pcid_holders_kept(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(process_pcid_counter_wf);
    };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
        publish_staged_container_root_eof_reservations_kept(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(thread_pcid_counter_reservation_wf);
    };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp,)) by { reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
    publish_staged_container_root_eof_container_endpoint_relations_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_process_thread_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
}

pub(super) proof fn publish_staged_container_root_eof_process_management_inv(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(pcid_allocator_page),
        post.subsystems_inv(),
        post.memory_management_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        post.process_management_inv(),
{
    reveal(publish_staged_container_root_eof_transition_framing);
    publish_staged_container_root_eof_container_tree_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_container_relations_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); reveal(container_thread_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); reveal(publish_staged_container_root_eof_preconditions); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); reveal(publish_staged_container_root_eof_preconditions); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); reveal(publish_staged_container_root_eof_preconditions); };
    assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
}

pub(super) proof fn publish_staged_container_root_eof_direct_invariants(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        post.memory_management_inv(),
        post.process_management_inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        cpu_interrupt_state_wf(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(cpu_dirty_map_process_in_cpu_container(post.ctn_mp, post.cpu_set_mp, post.cpu_arr, post.pcid_needflush, post.cpu_tlb,)) by { reveal(container_cpu_wf); reveal(cpu_dirty_map_process_in_cpu_container); };
    assert(cpu_dirty_map_process_pcid_match(post.prc_mp, post.cpu_arr, post.pcid_needflush, post.cpu_tlb,)) by { reveal(cpu_dirty_map_process_pcid_match); };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    structure_caches_dirty_maps_and_table_structures_unchanged_implies_cpu_structure_cache_wf(pre, post);
}

/// Publishing the new container keeps the PCI functions recorded in every existing page table.
proof fn publish_staged_container_root_eof_pci_functions_kept(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|pt: RwLockPageTableRoot, bdf: PciBdf| #![trigger post.pt_mp.spec_index(pt).view().higher.pci.view().dom().contains(bdf)]
            pre.pt_mp.dom().contains(pt)
                ==> post.pt_mp.spec_index(pt).view().higher.pci.view().dom().contains(bdf) == pre.pt_mp.spec_index(pt).view().higher.pci.view().dom().contains(bdf),
{
    reveal(publish_staged_container_root_eof_transition_framing);
}

pub(super) proof fn publish_staged_container_root_eof_iommu_invariants(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
        iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp),
        iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp),
        pending_dma_covered_by_iotlb(post.iommu_tlb),
{
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by {
        publish_staged_container_root_eof_pci_functions_kept(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(pci_function_ownership_wf);
    };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
}

pub(super) broadcast proof fn publish_staged_container_root_eof_container_page_owner_forward(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr, scheduler_page: PagePtr,
    cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr, funding_pages: Seq<PagePtr>,
    allocator_quota_4k: usize, process_quota_4k: usize, c_ptr: RwLockContainerPtr, pg_ptr: PagePtr,
)
    requires
        pre.memory_management_inv(),
        container_owned_pages_container2page_wf(pre.ctn_mp, pre.pg_arr),
        container_objects_wf(pre.ctn_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        post.ctn_mp.dom().contains(c_ptr),
        post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(pg_ptr),
    ensures
        #![trigger
            publish_staged_container_root_eof_transition_framing(
                pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
                allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
                funding_pages, allocator_quota_4k, process_quota_4k,
            ),
            post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(pg_ptr)
        ]
        {
            &&& page_ptr_valid(pg_ptr)
            &&& !post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().is_merged() ==> post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == c_ptr
        },
{
    reveal(container_objects_wf);
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    let moved_pages = new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).union(funding_pages.to_set());
    if c_ptr == container_page {
        assert(!post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().is_merged() ==> post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == c_ptr) by {
            if funding_pages.to_set().contains(pg_ptr) { } else {
                let container_head = page_ptr2page_index(container_page);
                let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
                reveal(new_container_moved_pages);
                if page_2m_all_ptrs(container_head).contains(pg_ptr) {
                    page_ptr_2m_valid_implies_page_index_2m_valid(container_page);
                    page_2m_ptr_prefix_member_bounds(container_head, 512, pg_ptr);
                    if page_ptr2page_index(pg_ptr) != container_head {
                        page_ptr_valid_implies_page_index_valid();
                        publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
                            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                            allocator_quota_4k, process_quota_4k, container_head, page_ptr2page_index(pg_ptr),
                        );
                    }
                } else if page_2m_all_ptrs(pcid_allocator_head).contains(pg_ptr) {
                    page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
                    page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, pg_ptr,);
                    if page_ptr2page_index(pg_ptr) != pcid_allocator_head {
                        page_ptr_valid_implies_page_index_valid();
                        publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
                            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                            allocator_quota_4k, process_quota_4k, pcid_allocator_head, page_ptr2page_index(pg_ptr),
                        );
                    }
                } else { reveal(new_container_bootstrap_4k_pages); }
            }
        };
    } else if c_ptr == parent_ctn_ptr {
        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
        publish_staged_container_root_eof_page_fields_eq_outside_moved_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, page_ptr2page_index(pg_ptr),
        );
    } else {
        assert(!moved_pages.contains(pg_ptr)) by {
            if moved_pages.contains(pg_ptr) {
                let container_head = page_ptr2page_index(container_page);
                let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
                reveal(publish_staged_container_root_eof_preconditions); reveal(new_container_moved_pages); reveal(container_owned_pages_wf); page_ptr_roundtrip();
                page_ptr_2m_valid_implies_page_index_2m_valid(container_page); page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
                page_2m_all_ptrs_contains_head(container_head); page_2m_all_ptrs_contains_head(pcid_allocator_head);
                if page_2m_all_ptrs(container_head).contains(pg_ptr) {
                    page_2m_ptr_prefix_member_bounds(container_head, 512, pg_ptr);
                } else if page_2m_all_ptrs(pcid_allocator_head).contains(pg_ptr) {
                    page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, pg_ptr);
                    if page_ptr2page_index(pg_ptr) != pcid_allocator_head {
                        assert(pre.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(pcid_allocator_head)));
                    }
                } else {
                    reveal(new_container_bootstrap_4k_pages); reveal(thread_staged_4k_pages_wf);
                }
            }
        };
        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
        publish_staged_container_root_eof_page_fields_eq_outside_moved_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, page_ptr2page_index(pg_ptr),
        );
    }
}

pub(super) broadcast proof fn publish_staged_container_root_eof_container_page_owner_backward(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr, scheduler_page: PagePtr,
    cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr, funding_pages: Seq<PagePtr>,
    allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        pre.memory_management_inv(),
        container_owned_pages_page2container_wf(pre.ctn_mp, pre.pg_arr),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        index_valid(NUM_PAGES, pg_idx),
        !post.pg_arr.spec_index(pg_idx).view().view().is_merged(),
    ensures
        #![trigger
            publish_staged_container_root_eof_transition_framing(
                pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
                allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
                funding_pages, allocator_quota_4k, process_quota_4k,
            ),
            post.pg_arr.spec_index(pg_idx).view().view().owning_ctn
        ]
        {
            let c_ptr = post.pg_arr.spec_index(pg_idx).view().view().owning_ctn;
            &&& post.ctn_mp.dom().contains(c_ptr)
            &&& post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(pg_idx))
        },
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    let pg_ptr = page_index2page_ptr(pg_idx);
    let moved_pages = new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).union(funding_pages.to_set());
    page_index_valid_implies_page_ptr_valid(); page_index_roundtrip();
    if moved_pages.contains(pg_ptr) {
        assert(post.pg_arr.spec_index(pg_idx).view().view().owning_ctn == container_page) by {
            if funding_pages.to_set().contains(pg_ptr) { } else {
                let container_head = page_ptr2page_index(container_page);
                let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
                reveal(new_container_moved_pages);
                if page_2m_all_ptrs(container_head).contains(pg_ptr) {
                    page_ptr_2m_valid_implies_page_index_2m_valid(container_page);
                    page_2m_ptr_prefix_member_bounds(container_head, 512, pg_ptr);
                    if pg_idx != container_head {
                        publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
                            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                            allocator_quota_4k, process_quota_4k, container_head, pg_idx,
                        );
                    }
                } else if page_2m_all_ptrs(pcid_allocator_head).contains(pg_ptr) {
                    page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
                    page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, pg_ptr,);
                    if pg_idx != pcid_allocator_head {
                        publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
                            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                            allocator_quota_4k, process_quota_4k, pcid_allocator_head, pg_idx,
                        );
                    }
                } else { reveal(new_container_bootstrap_4k_pages); }
            }
        };
    } else {
        publish_staged_container_root_eof_page_fields_eq_outside_moved_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
        let c_ptr = pre.pg_arr.spec_index(pg_idx).view().view().owning_ctn;
        if c_ptr == parent_ctn_ptr { } else { }
    }
}

/// After the publish, a container lists a tail of a 2M region exactly when it lists the region's head.
pub(super) broadcast proof fn publish_staged_container_root_eof_container_owned_pages_2m_region(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr, scheduler_page: PagePtr,
    cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr, funding_pages: Seq<PagePtr>,
    allocator_quota_4k: usize, process_quota_4k: usize, c_ptr: RwLockContainerPtr, p_i: PageIndex, p_j: PageIndex,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        post.ctn_mp.dom().contains(c_ptr),
        index_valid(NUM_PAGES, p_i),
        index_valid(NUM_PAGES, p_j),
        page_state_2m_head_or_tail(post.pg_arr.spec_index(p_i).view().view().state),
        !(post.pg_arr.spec_index(p_i).view().view().state is Merged2m),
        page_index_is_2m_tail_of(p_i, p_j),
    ensures
        #![trigger
            publish_staged_container_root_eof_transition_framing(
                pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
                allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
                funding_pages, allocator_quota_4k, process_quota_4k,
            ),
            post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(p_i)),
            page_index_is_2m_tail_of(p_i, p_j)
        ]
        post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(p_j)) <==> post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(p_i)),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions); reveal(container_owned_pages_wf);
    let container_head = page_ptr2page_index(container_page);
    let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
    let moved_pages = new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).union(funding_pages.to_set());
    let ptr_i = page_index2page_ptr(p_i);
    let ptr_j = page_index2page_ptr(p_j);
    page_index_valid_implies_page_ptr_valid(); page_index_roundtrip();
    page_ptr_2m_valid_implies_page_index_2m_valid(container_page); page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
    if p_i == container_head || p_i == pcid_allocator_head {
        page_2m_all_ptrs_contains_head(p_i); page_2m_all_ptrs_contains_index(p_i, p_j);
        assert(moved_pages.contains(ptr_i) && moved_pages.contains(ptr_j)) by { reveal(new_container_moved_pages); };
    } else {
        assert(!moved_pages.contains(ptr_i)) by {
            reveal(new_container_moved_pages);
            if page_2m_all_ptrs(container_head).contains(ptr_i) {
                page_2m_ptr_prefix_member_bounds(container_head, 512, ptr_i);
                publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
                    pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                    allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                    allocator_quota_4k, process_quota_4k, container_head, p_i,
                );
            }
            if page_2m_all_ptrs(pcid_allocator_head).contains(ptr_i) {
                page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, ptr_i);
                publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
                    pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                    allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                    allocator_quota_4k, process_quota_4k, pcid_allocator_head, p_i,
                );
            }
            if new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).contains(ptr_i) { reveal(Seq::contains); reveal(new_container_bootstrap_4k_pages); }
        };
        publish_staged_container_root_eof_page_fields_eq_outside_moved_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, p_i,
        );
        assert(page_index_2m_valid(p_i)) by { reveal(hugepage_2m_wf); };
        assert(pre.pg_arr.spec_index(p_j).view().view().state is Merged2m) by { reveal(hugepage_2m_wf); };
        distinct_2m_heads_have_disjoint_all_ptrs(p_i, container_head); distinct_2m_heads_have_disjoint_all_ptrs(p_i, pcid_allocator_head);
        page_2m_all_ptrs_contains_index(p_i, p_j);
        assert(!moved_pages.contains(ptr_j)) by {
            reveal(new_container_moved_pages);
            if funding_pages.to_set().contains(ptr_j) { reveal(thread_staged_4k_pages_wf); }
            if new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).contains(ptr_j) { reveal(thread_staged_4k_pages_wf); }
        };
    }
}

/// After the publish, a container lists a tail of a 1G region exactly when it lists the region's head.
pub(super) broadcast proof fn publish_staged_container_root_eof_container_owned_pages_1g_region(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr, scheduler_page: PagePtr,
    cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr, funding_pages: Seq<PagePtr>,
    allocator_quota_4k: usize, process_quota_4k: usize, c_ptr: RwLockContainerPtr, p_i: PageIndex, p_j: PageIndex,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        post.ctn_mp.dom().contains(c_ptr),
        index_valid(NUM_PAGES, p_i),
        index_valid(NUM_PAGES, p_j),
        page_state_1g_head_or_tail(post.pg_arr.spec_index(p_i).view().view().state),
        !(post.pg_arr.spec_index(p_i).view().view().state is Merged1g),
        page_index_is_1g_tail_of(p_i, p_j),
    ensures
        #![trigger
            publish_staged_container_root_eof_transition_framing(
                pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
                allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
                funding_pages, allocator_quota_4k, process_quota_4k,
            ),
            post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(p_i)),
            page_index_is_1g_tail_of(p_i, p_j)
        ]
        post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(p_j)) <==> post.ctn_mp.spec_index(c_ptr).view().owned_pgs.view().contains(page_index2page_ptr(p_i)),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing); reveal(container_owned_pages_wf);
    let moved_pages = new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).union(funding_pages.to_set());
    let ptr_i = page_index2page_ptr(p_i);
    let ptr_j = page_index2page_ptr(p_j);
    page_index_valid_implies_page_ptr_valid(); page_index_roundtrip();
    publish_staged_container_root_eof_unmodified_object_page_state_eq(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k, p_i,
    );
    assert(pre.pg_arr.spec_index(p_j).view().view().state is Merged1g) by { reveal(hugepage_1g_wf); };
    publish_staged_container_root_eof_unmodified_object_page_state_eq(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k, p_j,
    );
    assert(!moved_pages.contains(ptr_i) && !moved_pages.contains(ptr_j)) by {
        let container_head = page_ptr2page_index(container_page);
        let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
        reveal(publish_staged_container_root_eof_preconditions); reveal(new_container_moved_pages); reveal(hugepage_2m_wf); reveal(thread_staged_4k_pages_wf);
        page_ptr_2m_valid_implies_page_index_2m_valid(container_page); page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
        if page_2m_all_ptrs(container_head).contains(ptr_i) { page_2m_ptr_prefix_member_bounds(container_head, 512, ptr_i); }
        if page_2m_all_ptrs(pcid_allocator_head).contains(ptr_i) { page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, ptr_i); }
        if page_2m_all_ptrs(container_head).contains(ptr_j) { page_2m_ptr_prefix_member_bounds(container_head, 512, ptr_j); }
        if page_2m_all_ptrs(pcid_allocator_head).contains(ptr_j) { page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, ptr_j); }
    };
}

pub(super) proof fn publish_staged_container_root_eof_container_page_owner_wf(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
{
    assert(container_owned_pages_container2page_wf(pre.ctn_mp, pre.pg_arr)) by { reveal(container_owned_pages_wf); };
    assert(container_owned_pages_page2container_wf(pre.ctn_mp, pre.pg_arr)) by { reveal(container_owned_pages_wf); };
    assert(container_owned_pages_container2page_wf(post.ctn_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_container_page_owner_forward; };
    assert(container_owned_pages_page2container_wf(post.ctn_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_container_page_owner_backward; };
    assert(container_owned_pages_2m_region_wf(post.ctn_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_container_owned_pages_2m_region; };
    assert(container_owned_pages_1g_region_wf(post.ctn_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_container_owned_pages_1g_region; };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { reveal(container_owned_pages_wf); };
}

pub(super) proof fn publish_staged_container_root_eof_memory_management_inv(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        container_page != pcid_allocator_page,
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page,).len() == 8,
        !new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page,).contains(thread_page),
        funding_pages.no_duplicates(),
        !funding_pages.to_set().contains(thread_page),
        funding_pages.to_set().disjoint(new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page)),
        new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).disjoint(page_2m_all_ptrs(page_ptr2page_index(container_page))),
        new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).disjoint(page_2m_all_ptrs(page_ptr2page_index(pcid_allocator_page))),
        page_2m_all_ptrs(page_ptr2page_index(container_page)).disjoint(page_2m_all_ptrs(page_ptr2page_index(pcid_allocator_page))),
        forall|pg_ptr: PagePtr| #![trigger funding_pages.to_set().contains(pg_ptr)] funding_pages.to_set().contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        post.memory_management_inv(),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing);
    publish_staged_container_root_eof_container_page_owner_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
    publish_staged_container_root_eof_object_pages_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_hugepage_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_container_pages_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_thread_staged_pages_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
        broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; reveal(process_emptied_tables_wf);
    };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    publish_staged_container_root_eof_allocator_free_pages_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_allocator_quota_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_process_kernel_pages_owner_wf(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_page_object_owner_at; reveal(page_object_owner_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        reveal(publish_staged_container_root_eof_preconditions); reveal(container_kill_retire_wf); reveal(container_uppertree_seq_wf);
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    };
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { broadcast use publish_staged_container_root_eof_pci_bar_page_unavailable_at; reveal(pci_bar_pages_unavailable_wf); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by {
        broadcast use whole_pagetable_is_empty_implies_no_nonempty_4k, whole_pagetable_is_empty_implies_no_nonempty_2m, whole_pagetable_is_empty_implies_no_nonempty_1g;
        reveal(publish_staged_container_root_eof_transition_framing);
        reveal(pagetable_pci_mappings_wf);
    };
}

/// Page `pg_idx` of a BAR keeps its `Unavailable` state through the publish.
pub(super) broadcast proof fn publish_staged_container_root_eof_pci_bar_page_unavailable_at(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        container_page != pcid_allocator_page,
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page,).len() == 8,
        !new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page,).contains(thread_page),
        funding_pages.no_duplicates(),
        !funding_pages.to_set().contains(thread_page),
        funding_pages.to_set().disjoint(new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page)),
        new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).disjoint(page_2m_all_ptrs(page_ptr2page_index(container_page))),
        new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).disjoint(page_2m_all_ptrs(page_ptr2page_index(pcid_allocator_page))),
        page_2m_all_ptrs(page_ptr2page_index(container_page)).disjoint(page_2m_all_ptrs(page_ptr2page_index(pcid_allocator_page))),
        forall|pg_ptr: PagePtr| #![trigger funding_pages.to_set().contains(pg_ptr)] funding_pages.to_set().contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        #![trigger
            publish_staged_container_root_eof_transition_framing(
                pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
                allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
                allocator_quota_4k, process_quota_4k,
            ),
            post.pg_arr.spec_index(pg_idx).view().view().state
        ]
        index_valid(NUM_PAGES, pg_idx) && pci_bar_page(post.pci_bars.view(), page_index2page_ptr(pg_idx)) ==> post.pg_arr.spec_index(pg_idx).view().view().state is Unavailable,
{
    if index_valid(NUM_PAGES, pg_idx) && pci_bar_page(post.pci_bars.view(), page_index2page_ptr(pg_idx)) {
        assert(post.pci_bars.view() == pre.pci_bars.view()) by { reveal(publish_staged_container_root_eof_transition_framing); };
        pci_bar_pages_unavailable_wf_at(pre.pci_bars.view(), pre.pg_arr, pg_idx);
        publish_staged_container_root_eof_unmodified_object_page_state_eq(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
    }
}

/// The root process's object page, page-table root page, and L4 page belong to the new container; every other process
/// kernel page keeps its state, owner, and process.
pub(super) proof fn publish_staged_container_root_eof_process_kernel_pages_owner_wf(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing);
    broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq;
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
    reveal(process_object_pages_owner_wf); reveal(process_pages_wf); reveal(pagetable_pages_wf); reveal(iommu_table_pages_wf); reveal(process_pagetable_wf); reveal(process_iommu_table_wf);
}

pub(super) broadcast proof fn publish_staged_container_root_eof_page_object_owner_at(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        page_array_wf(post.pg_arr),
        index_valid(NUM_PAGES, pg_idx),
    ensures
        #![trigger
            publish_staged_container_root_eof_transition_framing(
                pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
                allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
                funding_pages, allocator_quota_4k, process_quota_4k,
            ),
            post.pg_arr.spec_index(pg_idx).view().view().owning_ctn
        ]
        ({
            let page = post.pg_arr.spec_index(pg_idx).view().view();
            let ptr = page_index2page_ptr(pg_idx);
            let container = post.ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container.view_ghost().owned_thrds.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container.view_ghost().owned_edps.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container.view_rodata().view().sched_ptr == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container.view_rodata().view().cpu_set == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container.view_rodata().view().allc_ptr_4k == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container.view_rodata().view().allc_ptr_2m == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container.view_rodata().view().allc_ptr_1g == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container.view_rodata().view().pcid_allc_ptr == ptr
            &&& page.state is Unavailable ==> container.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr } else if page.state is Owned2m { page.state->Owned2m_thrd_ptr } else { page.state->Owned1g_thrd_ptr };
                let thread = post.thrd_mp.spec_index(thrd_ptr);
                &&& page.owning_ctn == thread.view().owning_ctn || container.locking_thread() is Write && thread.locking_thread() is Write
                    && container.locking_thread()->Write_thrd_id == thread.locking_thread()->Write_thrd_id && !container.being_killed()
            }
        }),
{
    hide(Seq::contains);
    let pg_ptr = page_index2page_ptr(pg_idx);
    if funding_pages.to_set().contains(pg_ptr) {
        publish_staged_container_root_eof_page_object_owner_in_funding_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
    } else if pg_idx == page_ptr2page_index(container_page) || pg_idx == page_ptr2page_index(pcid_allocator_page) {
        publish_staged_container_root_eof_page_object_owner_at_moved_2m_heads(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
    } else if page_2m_all_ptrs(page_ptr2page_index(container_page)).contains(pg_ptr) || page_2m_all_ptrs(page_ptr2page_index(pcid_allocator_page)).contains(pg_ptr) {
        publish_staged_container_root_eof_page_object_owner_in_moved_2m_tails(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
    } else if new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).contains(pg_ptr) {
        assert(pg_ptr == allocator_4k_page || pg_ptr == allocator_2m_page || pg_ptr == allocator_1g_page || pg_ptr == scheduler_page || pg_ptr == cpu_set_page
            || pg_ptr == process_page || pg_ptr == pagetable_page || pg_ptr == l4_page) by { reveal(Seq::contains); reveal(new_container_bootstrap_4k_pages); };
        publish_staged_container_root_eof_page_object_owner_in_bootstrap_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
    } else {
        publish_staged_container_root_eof_not_in_moved_pages(
            container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page,
            pagetable_page, l4_page, pg_ptr,
        );
        publish_staged_container_root_eof_page_object_owner_outside_moved_pages(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pg_idx,
        );
    }
}

/// A funding page of the new container is a free 4K page, so it names no object.
proof fn publish_staged_container_root_eof_page_object_owner_in_funding_pages(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        index_valid(NUM_PAGES, pg_idx),
        funding_pages.to_set().contains(page_index2page_ptr(pg_idx)),
    ensures
        ({
            let page = post.pg_arr.spec_index(pg_idx).view().view();
            let ptr = page_index2page_ptr(pg_idx);
            let container = post.ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container.view_ghost().owned_thrds.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container.view_ghost().owned_edps.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container.view_rodata().view().sched_ptr == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container.view_rodata().view().cpu_set == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container.view_rodata().view().allc_ptr_4k == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container.view_rodata().view().allc_ptr_2m == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container.view_rodata().view().allc_ptr_1g == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container.view_rodata().view().pcid_allc_ptr == ptr
            &&& page.state is Unavailable ==> container.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr } else if page.state is Owned2m { page.state->Owned2m_thrd_ptr } else { page.state->Owned1g_thrd_ptr };
                let thread = post.thrd_mp.spec_index(thrd_ptr);
                &&& page.owning_ctn == thread.view().owning_ctn || container.locking_thread() is Write && thread.locking_thread() is Write
                    && container.locking_thread()->Write_thrd_id == thread.locking_thread()->Write_thrd_id && !container.being_killed()
            }
        }),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing);
    page_index_roundtrip();
}

/// The head of the published container or PCID allocator 2M region holds that object of the new container.
proof fn publish_staged_container_root_eof_page_object_owner_at_moved_2m_heads(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        pg_idx == page_ptr2page_index(container_page) || pg_idx == page_ptr2page_index(pcid_allocator_page),
    ensures
        ({
            let page = post.pg_arr.spec_index(pg_idx).view().view();
            let ptr = page_index2page_ptr(pg_idx);
            let container = post.ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container.view_ghost().owned_thrds.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container.view_ghost().owned_edps.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container.view_rodata().view().sched_ptr == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container.view_rodata().view().cpu_set == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container.view_rodata().view().allc_ptr_4k == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container.view_rodata().view().allc_ptr_2m == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container.view_rodata().view().allc_ptr_1g == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container.view_rodata().view().pcid_allc_ptr == ptr
            &&& page.state is Unavailable ==> container.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr } else if page.state is Owned2m { page.state->Owned2m_thrd_ptr } else { page.state->Owned1g_thrd_ptr };
                let thread = post.thrd_mp.spec_index(thrd_ptr);
                &&& page.owning_ctn == thread.view().owning_ctn || container.locking_thread() is Write && thread.locking_thread() is Write
                    && container.locking_thread()->Write_thrd_id == thread.locking_thread()->Write_thrd_id && !container.being_killed()
            }
        }),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing);
    assert(container_page == page_index2page_ptr(page_ptr2page_index(container_page))) by (nonlinear_arith) requires page_ptr_2m_valid(container_page);
    assert(pcid_allocator_page == page_index2page_ptr(page_ptr2page_index(pcid_allocator_page))) by (nonlinear_arith) requires page_ptr_2m_valid(pcid_allocator_page);
}

/// A tail of the published container or PCID allocator 2M region is a Merged2m page the publish leaves unchanged.
proof fn publish_staged_container_root_eof_page_object_owner_in_moved_2m_tails(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        pre.memory_management_inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        index_valid(NUM_PAGES, pg_idx),
        page_2m_all_ptrs(page_ptr2page_index(container_page)).contains(page_index2page_ptr(pg_idx))
            || page_2m_all_ptrs(page_ptr2page_index(pcid_allocator_page)).contains(page_index2page_ptr(pg_idx)),
        pg_idx != page_ptr2page_index(container_page),
        pg_idx != page_ptr2page_index(pcid_allocator_page),
    ensures
        ({
            let page = post.pg_arr.spec_index(pg_idx).view().view();
            let ptr = page_index2page_ptr(pg_idx);
            let container = post.ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container.view_ghost().owned_thrds.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container.view_ghost().owned_edps.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container.view_rodata().view().sched_ptr == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container.view_rodata().view().cpu_set == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container.view_rodata().view().allc_ptr_4k == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container.view_rodata().view().allc_ptr_2m == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container.view_rodata().view().allc_ptr_1g == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container.view_rodata().view().pcid_allc_ptr == ptr
            &&& page.state is Unavailable ==> container.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr } else if page.state is Owned2m { page.state->Owned2m_thrd_ptr } else { page.state->Owned1g_thrd_ptr };
                let thread = post.thrd_mp.spec_index(thrd_ptr);
                &&& page.owning_ctn == thread.view().owning_ctn || container.locking_thread() is Write && thread.locking_thread() is Write
                    && container.locking_thread()->Write_thrd_id == thread.locking_thread()->Write_thrd_id && !container.being_killed()
            }
        }),
{
    let pg_ptr = page_index2page_ptr(pg_idx);
    let container_head = page_ptr2page_index(container_page);
    let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
    page_index_roundtrip();
    if page_2m_all_ptrs(container_head).contains(pg_ptr) {
        page_ptr_2m_valid_implies_page_index_2m_valid(container_page); page_2m_ptr_prefix_member_bounds(container_head, 512, pg_ptr);
        publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, container_head, pg_idx,
        );
    } else {
        page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page); page_2m_ptr_prefix_member_bounds(pcid_allocator_head, 512, pg_ptr);
        publish_staged_container_root_eof_page_fields_eq_in_moved_2m_tails(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k, pcid_allocator_head, pg_idx,
        );
    }
}

/// A bootstrap 4K page holds the new container's object that the container names.
proof fn publish_staged_container_root_eof_page_object_owner_in_bootstrap_pages(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        page_array_wf(post.pg_arr),
        index_valid(NUM_PAGES, pg_idx),
        page_index2page_ptr(pg_idx) == allocator_4k_page || page_index2page_ptr(pg_idx) == allocator_2m_page || page_index2page_ptr(pg_idx) == allocator_1g_page
            || page_index2page_ptr(pg_idx) == scheduler_page || page_index2page_ptr(pg_idx) == cpu_set_page || page_index2page_ptr(pg_idx) == process_page
            || page_index2page_ptr(pg_idx) == pagetable_page || page_index2page_ptr(pg_idx) == l4_page,
    ensures
        ({
            let page = post.pg_arr.spec_index(pg_idx).view().view();
            let ptr = page_index2page_ptr(pg_idx);
            let container = post.ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container.view_ghost().owned_thrds.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container.view_ghost().owned_edps.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container.view_rodata().view().sched_ptr == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container.view_rodata().view().cpu_set == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container.view_rodata().view().allc_ptr_4k == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container.view_rodata().view().allc_ptr_2m == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container.view_rodata().view().allc_ptr_1g == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container.view_rodata().view().pcid_allc_ptr == ptr
            &&& page.state is Unavailable ==> container.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr } else if page.state is Owned2m { page.state->Owned2m_thrd_ptr } else { page.state->Owned1g_thrd_ptr };
                let thread = post.thrd_mp.spec_index(thrd_ptr);
                &&& page.owning_ctn == thread.view().owning_ctn || container.locking_thread() is Write && thread.locking_thread() is Write
                    && container.locking_thread()->Write_thrd_id == thread.locking_thread()->Write_thrd_id && !container.being_killed()
            }
        }),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing);
    let pg_ptr = page_index2page_ptr(pg_idx);
    assert(page_ptr2page_index(pg_ptr) == pg_idx) by (nonlinear_arith) requires pg_ptr == page_index2page_ptr(pg_idx), index_valid(NUM_PAGES, pg_idx);
}

/// A page outside the moved pages keeps its state and owner, and its owner keeps the objects it names.
proof fn publish_staged_container_root_eof_page_object_owner_outside_moved_pages(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, pg_idx: PageIndex,
)
    requires
        pre.inv(),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        page_array_wf(post.pg_arr),
        index_valid(NUM_PAGES, pg_idx),
        !funding_pages.to_set().contains(page_index2page_ptr(pg_idx)),
        !new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).contains(page_index2page_ptr(pg_idx)),
    ensures
        ({
            let page = post.pg_arr.spec_index(pg_idx).view().view();
            let ptr = page_index2page_ptr(pg_idx);
            let container = post.ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container.view_ghost().owned_thrds.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container.view_ghost().owned_edps.view().contains(ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container.view_rodata().view().sched_ptr == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container.view_rodata().view().cpu_set == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container.view_rodata().view().allc_ptr_4k == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container.view_rodata().view().allc_ptr_2m == ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container.view_rodata().view().allc_ptr_1g == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container.view_rodata().view().pcid_allc_ptr == ptr
            &&& page.state is Unavailable ==> container.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr } else if page.state is Owned2m { page.state->Owned2m_thrd_ptr } else { page.state->Owned1g_thrd_ptr };
                let thread = post.thrd_mp.spec_index(thrd_ptr);
                &&& page.owning_ctn == thread.view().owning_ctn || container.locking_thread() is Write && thread.locking_thread() is Write
                    && container.locking_thread()->Write_thrd_id == thread.locking_thread()->Write_thrd_id && !container.being_killed()
            }
        }),
{
    hide(Seq::contains); reveal(publish_staged_container_root_eof_transition_framing);
    publish_staged_container_root_eof_page_fields_eq_outside_moved_pages(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k, pg_idx,
    );
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, pg_idx); thread_staged_pages_wf_page_at(pre.thrd_mp, pre.pg_arr, pg_idx);
    if pre.pg_arr.spec_index(pg_idx).view().view().is_merged() { page_array_wf_at(post.pg_arr, pg_idx); } else { container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, pg_idx); }
    reveal(publish_staged_container_root_eof_preconditions);
}
}
