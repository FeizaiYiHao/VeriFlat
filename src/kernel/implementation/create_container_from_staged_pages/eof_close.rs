use vstd::prelude::*;
use crate::*;
use super::*;

verus! {
pub(super) proof fn publish_staged_container_root_eof_subsystems_inv(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        pre.ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH,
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
        post.pt_mp.perms_wf(),
        post.pt_mp.dom().contains(pagetable_page),
        post.pt_mp.spec_index(pagetable_page).inv(),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.dom().contains(parent_ctn_ptr),
        post.ctn_mp.dom().contains(container_page),
        post.ctn_mp.spec_index(parent_ctn_ptr).inv(),
        post.ctn_mp.spec_index(container_page).inv(),
        post.prc_mp.perms_wf(),
        post.prc_mp.dom().contains(process_page),
        post.prc_mp.spec_index(process_page).inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.dom().contains(current_thrd_ptr),
        post.thrd_mp.spec_index(current_thrd_ptr).inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.dom().contains(scheduler_page),
        post.sched_mp.spec_index(scheduler_page).inv(),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.dom().contains(cpu_set_page),
        post.cpu_set_mp.spec_index(cpu_set_page).inv(),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.dom().contains(pcid_allocator_page),
        post.pcid_allc_mp.spec_index(pcid_allocator_page).inv(),
        post.pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allocator_page)).inv(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.dom().contains(allocator_4k_page),
        post.allc_4k_mp.spec_index(allocator_4k_page).inv(),
        post.allc_2m_mp.perms_wf(),
        post.allc_2m_mp.dom().contains(allocator_2m_page),
        post.allc_2m_mp.spec_index(allocator_2m_page).inv(),
        post.allc_1g_mp.perms_wf(),
        post.allc_1g_mp.dom().contains(allocator_1g_page),
        post.allc_1g_mp.spec_index(allocator_1g_page).inv(),
    ensures
        post.subsystems_inv(),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    publish_staged_container_root_eof_pagetable_objects(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(container_tree_fields_wf(post.ctn_mp)) by {
        assert(container_tree_fields_wf(pre.ctn_mp)) by { reveal(container_objects_wf); };
        container_objects_wf_at(pre.ctn_mp, parent_ctn_ptr); reveal(container_tree_fields_wf);
        assert(!pre.ctn_mp.spec_index(parent_ctn_ptr).view().children.view().contains(container_page)) by { reveal(container_children_parent_wf); };
        assert(!pre.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().contains(parent_ctn_ptr)) by { container_uppertree_seq_not_self(pre.rt_ctn, pre.ctn_mp, parent_ctn_ptr); };
    };
    assert(container_objects_wf(post.ctn_mp)) by { reveal(container_objects_wf); };
    assert(process_objects_wf(post.prc_mp)) by { reveal(process_objects_wf); };
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked);
        reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(scheduler_objects_wf(post.sched_mp)) by { reveal(scheduler_objects_wf); };
    assert(cpu_set_objects_wf(post.cpu_set_mp)) by { reveal(cpu_set_objects_wf); };
    assert(pcid_allocator_objects_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_objects_wf); };
    assert(pcid_counters_objects_wf(post.pcid_counters_mp)) by { reveal(pcid_counters_objects_wf); };
    assert(pcid_allocator_reservations_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_reservations_wf); };
    assert(allocator_objects_wf(post.allc_4k_mp)) by { reveal(allocator_objects_wf); };
    assert(allocator_objects_wf(post.allc_2m_mp)) by { reveal(allocator_objects_wf); };
    assert(allocator_objects_wf(post.allc_1g_mp)) by { reveal(allocator_objects_wf); };
    assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
}

/// Publishing the new container keeps the window locks of every existing page table.
proof fn publish_staged_container_root_eof_window_locks_kept(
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
        forall|pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId|
            #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).window_locked_by_thread(l4i, l3i, l2i, thread_id)]
            pre.pt_mp.dom().contains(pt) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).window_locked_by_thread(l4i, l3i, l2i, thread_id)
                == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).window_locked_by_thread(l4i, l3i, l2i, thread_id),
{
    reveal(publish_staged_container_root_eof_transition_framing);
}

/// The page-table objects and their lock and stale-cpu records stay well formed with the new container's empty table.
proof fn publish_staged_container_root_eof_pagetable_objects(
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
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        post.pt_mp.perms_wf(),
        post.pt_mp.dom().contains(pagetable_page),
        post.pt_mp.spec_index(pagetable_page).inv(),
    ensures
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert(pagetable_objects_wf(post.pt_mp)) by { reveal(pagetable_objects_wf); };
    assert(pagetable_lower_wf(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_lower_wf); };
    publish_staged_container_root_eof_window_holders(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    assert(pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_hidden_leaves_only_when_locked); };
    assert(pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_hidden_l1_only_when_locked); };
    assert(pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_window_stale_cpus_only_when_locked); };
    assert(pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp)) by { reveal(pagetable_table_stale_cpus_only_when_wlocked); };
}

/// Every holder of a page-table window lock holds that page table; the new container's table has no window lock held.
proof fn publish_staged_container_root_eof_window_holders(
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
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        post.pt_mp.perms_wf(),
        post.pt_mp.dom().contains(pagetable_page),
        post.pt_mp.spec_index(pagetable_page).inv(),
    ensures pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
{
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert(pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view())) by {
        publish_staged_container_root_eof_window_locks_kept(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        );
        reveal(pagetable_window_holders_hold_pagetable);
    };
}

pub(super) proof fn publish_staged_container_root_eof_inv(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        pre.ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH,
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
        page_array_wf(post.pg_arr),
        post.pt_mp.perms_wf(),
        post.pt_mp.dom().contains(pagetable_page),
        post.pt_mp.spec_index(pagetable_page).inv(),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.dom().contains(parent_ctn_ptr),
        post.ctn_mp.dom().contains(container_page),
        post.ctn_mp.spec_index(parent_ctn_ptr).inv(),
        post.ctn_mp.spec_index(container_page).inv(),
        post.prc_mp.perms_wf(),
        post.prc_mp.dom().contains(process_page),
        post.prc_mp.spec_index(process_page).inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.dom().contains(current_thrd_ptr),
        post.thrd_mp.spec_index(current_thrd_ptr).inv(),
        post.sched_mp.perms_wf(),
        post.sched_mp.dom().contains(scheduler_page),
        post.sched_mp.spec_index(scheduler_page).inv(),
        post.cpu_set_mp.perms_wf(),
        post.cpu_set_mp.dom().contains(cpu_set_page),
        post.cpu_set_mp.spec_index(cpu_set_page).inv(),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.dom().contains(pcid_allocator_page),
        post.pcid_allc_mp.spec_index(pcid_allocator_page).inv(),
        post.pcid_counters_mp.spec_index(pcid_counters_ptr(pcid_allocator_page)).inv(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.dom().contains(allocator_4k_page),
        post.allc_4k_mp.spec_index(allocator_4k_page).inv(),
        post.allc_2m_mp.perms_wf(),
        post.allc_2m_mp.dom().contains(allocator_2m_page),
        post.allc_2m_mp.spec_index(allocator_2m_page).inv(),
        post.allc_1g_mp.perms_wf(),
        post.allc_1g_mp.dom().contains(allocator_1g_page),
        post.allc_1g_mp.spec_index(allocator_1g_page).inv(),
    ensures
        post.inv(),
{
    publish_staged_container_root_eof_subsystems_inv(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_memory_management_inv(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_process_management_inv(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_direct_invariants(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_iommu_invariants(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
}
}
