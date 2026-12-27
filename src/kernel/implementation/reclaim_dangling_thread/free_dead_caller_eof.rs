use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::free_dead_caller_spec::free_dead_caller_commit_eof_transition_framing;

verus! {
proof fn free_dead_caller_commit_eof_subsystems_inv(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(dangling_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        page_array_wf(post.pg_arr),
        container_objects_wf(post.ctn_mp),
        post.prc_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
    ensures post.subsystems_inv(),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
        reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf); reveal(thread_killed_only_when_wlocked);
    };
    assert(allocator_objects_wf(post.allc_4k_mp)) by { reveal(allocator_objects_wf); };
    reveal(process_objects_wf);
}

proof fn free_dead_caller_commit_eof_page_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(dangling_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        post.subsystems_inv(),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    let pg_idx = page_ptr2page_index(dangling_ptr);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip();
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { page_pagetable_wf_preserved_for_nonmapped_page_change(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr, pg_idx); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_pages_wf); page_ptr2page_index_injective(); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_free_page_ptrs_wf(post.allc_4k_mp)) by { reveal(allocator_free_page_ptrs_wf); };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        container_allocator_wf_preserved_for_owner_eq(pre.ctn_mp, post.ctn_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_1g_mp, post.allc_1g_mp);
    };
    assert(allocator_global_pool_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by { reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_4k_free_lists_wf); reveal(allocator_cpu_cache_4k_pages_wf); reveal(container_allocator_wf); reveal(allocator_free_page_ptrs_wf); reveal(page_array_wf);
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements; broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().insert_ensures(0, dangling_ptr);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, pg_idx); };
}

/// Dropping the freed thread and freeing its page keep page ownership by objects and every staged page.
proof fn free_dead_caller_commit_eof_thread_pages(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(dangling_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        post.subsystems_inv(),
    ensures
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
        thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    let dangling = pre.thrd_mp.spec_index(dangling_ptr).view();
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip();
    vstd::set_lib::lemma_set_empty_equivalency_len(dangling.temp_allc_cache_4k.view()); vstd::set_lib::lemma_set_empty_equivalency_len(dangling.temp_allc_cache_2m.view());
    vstd::set_lib::lemma_set_empty_equivalency_len(dangling.temp_allc_cache_1g.view());
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by {
        reveal(page_object_owner_wf); reveal(container_owned_pages_wf); reveal(page_array_wf); reveal(thread_staged_4k_pages_wf); reveal(thread_staged_2m_pages_wf); reveal(thread_staged_1g_pages_wf);
    };
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_4k_pages_wf); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_2m_pages_wf); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_1g_pages_wf); };
}

proof fn free_dead_caller_commit_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(owner),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_4k == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_2m == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_1g == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().free_quota_pending_empty(),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn),
    ensures container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    thread_objects_wf_at(pre.thrd_mp, dangling_ptr);
    zero_quota_thread_remove_implies_container_thread_quota_fold_sums_unchanged_forall(pre.rt_ctn, pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn, dangling_ptr);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
        reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_wf); reveal(container_process_wf);
        if let Some(killer_prc_ptr) = killer_prc_ptr {
            container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, killer_prc_ptr);
            one_member_changed_implies_process_effective_quota_4k_fold_sum_changed_by_forall(killer_prc_ptr, 1int);
        }
        unchanged_members_implies_process_effective_quota_4k_fold_sum_eq_forall();
    };
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by { reveal(container_allocator_quota_sum_2m_wf); reveal(container_process_wf); unchanged_members_implies_process_effective_quota_2m_fold_sum_eq_forall(); };
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by { reveal(container_allocator_quota_sum_1g_wf); reveal(container_process_wf); unchanged_members_implies_process_effective_quota_1g_fold_sum_eq_forall(); };
}

proof fn free_dead_caller_commit_eof_thread_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).view().prc_linkedlist_node.is_init(),
        pre.thrd_mp.spec_index(dangling_ptr).view().caller is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().callee == Some(holder_ptr),
        pre.thrd_mp.dom().contains(holder_ptr),
        pre.thrd_mp.spec_index(holder_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(holder_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(holder_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(holder_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn),
        post.subsystems_inv(),
    ensures
        container_tree_wf(post.rt_ctn, post.ctn_mp),
        container_process_wf(post.ctn_mp, post.prc_mp),
        container_process_tree_wf(post.ctn_mp, post.prc_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    let uppers = pre.ctn_mp.spec_index(pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn).view().uppertree_seq.view();
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); reveal(container_objects_wf); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by {
        assert(container_process_tree_wf(post.ctn_mp, pre.prc_mp)) by { reveal(container_process_tree_wf); };
        assert(container_process_wf(post.ctn_mp, pre.prc_mp)) by { reveal(container_process_wf); };
        container_process_tree_wf_preserved_for_process_fields_except_quota();
    };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_objects_wf); reveal(thread_endpoint_descriptors_wf); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_queue_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); reveal(container_endpoint_wf); reveal(container_thread_endpoint_wf); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); uppers.to_set_ensures(); };
    free_dead_caller_commit_eof_process_threads(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr) && thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); reveal(cpu_array_wf); reveal(thread_cpu_wf); };
}

/// The dangling caller leaves its process; every other process keeps its threads.
proof fn free_dead_caller_commit_eof_process_threads(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).view().prc_linkedlist_node.is_init(),
        pre.thrd_mp.spec_index(dangling_ptr).view().caller is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().callee == Some(holder_ptr),
        pre.thrd_mp.dom().contains(holder_ptr),
        pre.thrd_mp.spec_index(holder_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(holder_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(holder_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(holder_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn),
        post.subsystems_inv(),
    ensures
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); reveal(process_thread_wf); };
}

/// Everything of the kernel invariant but the caller and callee links holds after the commit, whatever the holder's state: the kill
/// cut, whose waiting holder becomes dangling later in its section, closes the links itself.
pub proof fn free_dead_caller_commit_eof_all_but_call_links(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(dangling_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).view().prc_linkedlist_node.is_init(),
        pre.thrd_mp.spec_index(dangling_ptr).view().caller is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().callee == Some(holder_ptr),
        pre.thrd_mp.dom().contains(holder_ptr),
        pre.thrd_mp.spec_index(holder_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(holder_ptr).view().state is KILLED
            || pre.thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY,
        pre.thrd_mp.spec_index(holder_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(holder_ptr).locking_thread() is Write,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_4k == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_2m == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_1g == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().free_quota_pending_empty(),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        page_array_wf(post.pg_arr),
        container_objects_wf(post.ctn_mp),
        post.prc_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
    ensures
        post.subsystems_inv(),
        post.memory_management_inv(),
        container_tree_wf(post.rt_ctn, post.ctn_mp),
        container_process_wf(post.ctn_mp, post.prc_mp),
        container_process_tree_wf(post.ctn_mp, post.prc_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        process_state_lock_wf(post.prc_mp),
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
        thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
        iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp),
        iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp),
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        cpu_interrupt_state_wf(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
        pending_dma_covered_by_iotlb(post.iommu_tlb),
{
    free_dead_caller_commit_eof_subsystems_inv(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    free_dead_caller_commit_eof_page_relations(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    free_dead_caller_commit_eof_thread_pages(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    free_dead_caller_commit_eof_allocator_quota_wf(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        let ctn_ptr = pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn;
        reveal(free_dead_caller_commit_eof_transition_framing); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
        page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, page_ptr2page_index(dangling_ptr));
        container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, dangling_ptr); pre.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().to_set_ensures();
        reveal(container_kill_retire_wf); reveal(container_allocator_wf); reveal(container_uppertree_seq_wf);
    };
    free_dead_caller_commit_eof_thread_relations(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    reveal(free_dead_caller_commit_eof_transition_framing);
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
    assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { process_iommu_root_table_wf_preserved_for_process_fields_except_quota(); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { iommu_tlb_wf_spec_preserved_for_process_fields_except_quota(); };
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
        reveal(container_cpu_wf);
    };
}

/// The caller and callee links stay closed when the holder is not waiting for a reply.
proof fn free_dead_caller_commit_eof_call_links(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.dom().contains(holder_ptr),
        pre.thrd_mp.spec_index(holder_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(holder_ptr).view().state is KILLED,
        pre.thrd_mp.spec_index(holder_ptr).view().caller == Some(dangling_ptr),
    ensures thread_caller_callee_wf(post.thrd_mp),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by {
        thread_objects_wf_at(pre.thrd_mp, dangling_ptr); thread_caller_callee_wf_at(pre.thrd_mp, holder_ptr); thread_caller_callee_wf_at(pre.thrd_mp, dangling_ptr); reveal(thread_caller_callee_wf);
    };
}

/// The holder without its dead caller, the freed dead thread and its page returned to the owner's allocator keep the kernel invariant.
pub(super) proof fn free_dead_caller_commit_eof(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(dangling_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(dangling_ptr).view().prc_linkedlist_node.is_init(),
        pre.thrd_mp.spec_index(dangling_ptr).view().caller is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().callee == Some(holder_ptr),
        pre.thrd_mp.dom().contains(holder_ptr),
        pre.thrd_mp.spec_index(holder_ptr).view().state is RUNNING || pre.thrd_mp.spec_index(holder_ptr).view().state is KILLED,
        pre.thrd_mp.spec_index(holder_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.spec_index(holder_ptr).locking_thread() is Write,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_4k == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_2m == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().quota_1g == 0,
        pre.thrd_mp.spec_index(dangling_ptr).view().free_quota_pending_empty(),
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(dangling_ptr).view().owning_ctn),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        page_array_wf(post.pg_arr),
        container_objects_wf(post.ctn_mp),
        post.prc_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
    ensures post.inv(),
{
    free_dead_caller_commit_eof_all_but_call_links(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    free_dead_caller_commit_eof_call_links(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    assert(cpu_own_container_write_owner_wf(post.ctn_mp, post.cpu_arr)) by {
        reveal(free_dead_caller_commit_eof_transition_framing); cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    };
    assert(idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(free_dead_caller_commit_eof_transition_framing); };
}

/// The commit's summary gives the dead-caller-freed fields.
pub(super) proof fn free_dead_caller_commit_eof_fields(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
)
    requires
        pre.inv(),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr) && !pre.prc_mp.spec_index(killer_prc_ptr).view().zombie,
        free_dead_caller_commit_eof_transition_framing(pre, post, cpu_id, holder_ptr, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        page_ptr_valid(dangling_ptr),
        pre.thrd_mp.dom().contains(dangling_ptr),
        pre.thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        pre.thrd_mp.spec_index(dangling_ptr).view().state is DANGLING,
        pre.thrd_mp.spec_index(holder_ptr).view().caller == Some(dangling_ptr),
        pre.thrd_mp.dom().contains(holder_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().owning_ctn == owner,
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
    ensures
        kernel_dead_caller_freed_fields(&pre, &post, holder_ptr, dangling_ptr, killer_prc_ptr),
{
    reveal(free_dead_caller_commit_eof_transition_framing);
    let pg_idx = page_ptr2page_index(dangling_ptr);
    thread_caller_callee_wf_at(pre.thrd_mp, holder_ptr); thread_objects_wf_at(pre.thrd_mp, dangling_ptr);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
    if let Some(killer_prc_ptr) = killer_prc_ptr {
        container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, killer_prc_ptr);
        process_objects_wf_at(pre.prc_mp, killer_prc_ptr);
        container_owned_pages_wf_at(pre.ctn_mp, pre.pg_arr, pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn, pg_idx);
    }
    reveal(container_owned_pages_wf); reveal(container_allocator_wf);
}
} // verus!
