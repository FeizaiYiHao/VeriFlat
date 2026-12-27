use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_destroy_spec::thread_exit_destroy_eof_transition_framing;

verus! {
proof fn thread_exit_destroy_eof_subsystems_inv(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        root == (pre.ctn_mp.spec_index(ctn_ptr).view().root_prc == prc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        progress_peer_of(pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()) is None,
        page_array_wf(post.pg_arr),
        post.cpu_arr.inv(),
        post.cpu_arr.spec_index(cpu_id).view().is_init(),
        post.cpu_arr.spec_index(cpu_id).view().view().wf(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
        post.cpu_tlb.inv(),
        post.ctn_mp.perms_wf(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).inv(),
        post.thrd_mp.perms_wf(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
        pcid_allocator_objects_wf(post.pcid_allc_mp),
        pcid_allocator_reservations_wf(post.pcid_allc_mp),
        pcid_counters_objects_wf(post.pcid_counters_mp),
    ensures post.subsystems_inv(),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    assert(cpu_array_wf(post.cpu_arr, post.dflt_pt.view())) by { reveal(cpu_array_wf); };
    assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
    assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by { reveal(cpu_trap_frame_wf); };
    assert(cpu_fp_wf(post.cpu_fp.view().view(), post.cpu_arr)) by { reveal(cpu_fp_wf); };
    assert(cpu_offline_flags_wf(post.cpu_offline_mp, post.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
    assert(container_objects_wf(post.ctn_mp)) by { reveal(container_objects_wf); reveal(container_tree_fields_wf); };
    assert(process_objects_wf(post.prc_mp)) by { reveal(process_objects_wf); };
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(allocator_objects_wf(post.allc_4k_mp)) by { reveal(allocator_objects_wf); };
}

proof fn thread_exit_destroy_eof_staged_pages(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
    ensures thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip();
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { vstd::set_lib::lemma_set_empty_equivalency_len(thread.temp_allc_cache_4k.view()); reveal(thread_staged_4k_pages_wf); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { vstd::set_lib::lemma_set_empty_equivalency_len(thread.temp_allc_cache_2m.view()); reveal(thread_staged_2m_pages_wf); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { vstd::set_lib::lemma_set_empty_equivalency_len(thread.temp_allc_cache_1g.view()); reveal(thread_staged_1g_pages_wf); };
}

proof fn thread_exit_destroy_eof_allocator_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().quota_4k + pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_2m + pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_1g + pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.pcid_allc_mp.dom().contains(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        post.subsystems_inv(),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip();
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(allocator_free_page_ptrs_wf(post.allc_4k_mp)) by { reveal(allocator_free_page_ptrs_wf); };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { container_allocator_wf_preserved_for_owner_eq(pre.ctn_mp, post.ctn_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_1g_mp, post.allc_1g_mp); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, page_ptr2page_index(thrd_ptr));
        container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, thrd_ptr); pre.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().to_set_ensures();
        reveal(container_kill_retire_wf); reveal(container_allocator_wf); reveal(container_uppertree_seq_wf);
    };
    assert(allocator_global_pool_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by { reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_4k_free_lists_wf); reveal(allocator_cpu_cache_4k_pages_wf); reveal(container_allocator_wf); reveal(allocator_free_page_ptrs_wf); reveal(page_array_wf);
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements; broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().insert_ensures(0, thrd_ptr);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(thrd_ptr)); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(thrd_ptr)); };
}

proof fn thread_exit_destroy_eof_page_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().quota_4k + pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_2m + pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_1g + pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.pcid_allc_mp.dom().contains(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        post.subsystems_inv(),
    ensures
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    let pg_idx = page_ptr2page_index(thrd_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip();
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { page_pagetable_wf_preserved_for_nonmapped_page_change(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr, pg_idx); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by {
        vstd::set_lib::lemma_set_empty_equivalency_len(thread.temp_allc_cache_4k.view()); vstd::set_lib::lemma_set_empty_equivalency_len(thread.temp_allc_cache_2m.view());
        vstd::set_lib::lemma_set_empty_equivalency_len(thread.temp_allc_cache_1g.view());
        reveal(page_object_owner_wf); reveal(container_owned_pages_wf); reveal(page_array_wf); reveal(thread_staged_4k_pages_wf); reveal(thread_staged_2m_pages_wf); reveal(thread_staged_1g_pages_wf);
    };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_pages_wf); page_ptr2page_index_injective(); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_match_preserved_for_process_fields_eq(pre.prc_mp, post.prc_mp, post.pt_mp); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
}

proof fn thread_exit_destroy_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().quota_4k + pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_2m + pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_1g + pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.pcid_allc_mp.dom().contains(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
    ensures container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    thread_objects_wf_at(pre.thrd_mp, thrd_ptr);
    process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, thrd_ptr);
    thread_quota_moved_to_process_implies_container_quota_fold_sums_unchanged_forall(pre.rt_ctn, pre.ctn_mp, post.ctn_mp, pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, ctn_ptr, thrd_ptr, prc_ptr);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by { reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_wf); };
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by { reveal(container_allocator_quota_sum_2m_wf); };
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by { reveal(container_allocator_quota_sum_1g_wf); };
}

/// `thread_exit` keeps every free stack but at the exiting process's PCID in its container's allocator.
proof fn thread_exit_destroy_eof_other_free_stacks_kept(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa) && !(pa == pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr && p == pre.prc_mp.spec_index(prc_ptr).view().pcid)
                ==> post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p) == pre.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(p),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
}

proof fn thread_exit_destroy_eof_process_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        root == (pre.ctn_mp.spec_index(ctn_ptr).view().root_prc == prc_ptr),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thrd_id) ==> u == thrd_ptr,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().quota_4k + pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_2m + pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_1g + pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.pcid_allc_mp.dom().contains(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        post.subsystems_inv(),
    ensures
        container_tree_wf(post.rt_ctn, post.ctn_mp),
        container_process_wf(post.ctn_mp, post.prc_mp),
        container_process_tree_wf(post.ctn_mp, post.prc_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        process_state_lock_wf(post.prc_mp),
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, thrd_ptr);
    process_objects_wf_at(pre.prc_mp, prc_ptr);
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); reveal(container_objects_wf); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by {
        container_process_tree_wf_preserved_for_tree_fields_eq(pre.ctn_mp, pre.prc_mp, post.prc_mp);
        reveal(container_process_tree_wf);
    };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by {
        thread_exit_destroy_eof_other_free_stacks_kept(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
        reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf); broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by {
        reveal(process_pcid_counter_wf); reveal(process_objects_wf);
        if post.prc_mp.spec_index(prc_ptr).view().zombie {
            pcid_allocator_reservations_wf_at(pre.pcid_allc_mp, pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr, pre.prc_mp.spec_index(prc_ptr).view().pcid);
        }
    };
}

proof fn thread_exit_destroy_eof_thread_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thrd_id) ==> u == thrd_ptr,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().quota_4k + pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_2m + pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_1g + pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.pcid_allc_mp.dom().contains(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        post.subsystems_inv(),
    ensures
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        thread_caller_callee_wf(post.thrd_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        process_thread_wf(post.prc_mp, post.thrd_mp),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    let uppers = pre.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view();
    process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, thrd_ptr);
    process_objects_wf_at(pre.prc_mp, prc_ptr);
    no_duplicates_implies_remove_value_removes_only_that_value::<RwLockThreadPtr>();
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by {
        reveal(process_emptied_threads_wf);
        assert forall|p_ptr: RwLockProcessPtr, t_ptr: RwLockThreadPtr| post.prc_mp.dom().contains(p_ptr) && post.prc_mp.spec_index(p_ptr).view().state.view() is TablesEmptied && #[trigger] post.prc_mp.spec_index(p_ptr).view().owned_thrds.view().contains(t_ptr)
            implies post.thrd_mp.dom().contains(t_ptr) && post.thrd_mp.spec_index(t_ptr).view().exited.view() by { process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, p_ptr, t_ptr); };
    };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_objects_wf); reveal(thread_endpoint_descriptors_wf); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_queue_wf); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { reveal(thread_caller_callee_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
        reveal(thread_pcid_counter_reservation_wf); reveal(pcid_allocator_reservations_wf); reveal(pcid_allocator_pcid_counters_wf);
    };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); reveal(container_endpoint_wf); reveal(container_thread_endpoint_wf); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_scheduler_wf); reveal(thread_scheduler_wf); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); uppers.to_set_ensures(); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by {
        reveal(process_thread_wf);
        assert forall|p_ptr: RwLockProcessPtr, t_ptr: RwLockThreadPtr| post.prc_mp.dom().contains(p_ptr) && #[trigger] post.prc_mp.spec_index(p_ptr).view().owned_thrds.view().contains(t_ptr) implies {
            let thread = post.thrd_mp.spec_index(t_ptr).view();
            let process = post.prc_mp.spec_index(p_ptr);
            &&& post.thrd_mp.dom().contains(t_ptr)
            &&& thread.owning_prc == p_ptr
            &&& thread.owning_ctn == process.view_rodata().view().owning_ctn
            &&& thread.prc_depth == process.view_rodata().view().depth
            &&& thread.prc_pt_ptr == process.view().pt_ptr
            &&& process.view().owned_thrds.map().dom().contains(thread.prc_linkedlist_node.addr())
            &&& process.view().owned_thrds.map().spec_index(thread.prc_linkedlist_node.addr()) == t_ptr
            &&& !thread.prc_linkedlist_node.is_init()
        } by { process_thread_wf_process_at(pre.prc_mp, pre.thrd_mp, p_ptr, t_ptr); };
    };
}

proof fn thread_exit_destroy_eof_cpu_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        post.subsystems_inv(),
    ensures
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    process_objects_wf_at(pre.prc_mp, prc_ptr);
    reveal(cpu_array_wf); reveal(thread_cpu_wf);
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(container_cpu_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); reveal(process_thread_wf); };
}

/// The destroyed exiting thread, its idle cpu, its zombie-marked process and container, and its page returned to the
/// owner's allocator keep the kernel invariant.
/// The exiting thread's process keeps its PCI functions and IOMMU tables, so every IOMMU relation survives the destroy step.
proof fn thread_exit_destroy_eof_iommu_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
    ensures
        process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
        iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp),
{
    reveal(thread_exit_destroy_eof_transition_framing);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
}

pub(super) proof fn thread_exit_destroy_eof(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
)
    requires
        pre.inv(),
        root == (pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        thread_exit_destroy_eof_transition_framing(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(pre.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_thrd_id) ==> u == thrd_ptr,
        forall|j: int| #![trigger pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        progress_peer_of(pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()) is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().quota_4k + pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_2m + pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        pre.prc_mp.spec_index(prc_ptr).view().quota_1g + pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !pre.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        pre.pcid_allc_mp.dom().contains(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        page_array_wf(post.pg_arr),
        post.cpu_arr.inv(),
        post.cpu_arr.spec_index(cpu_id).view().is_init(),
        post.cpu_arr.spec_index(cpu_id).view().view().wf(),
        pcid_needflush_wf(post.pcid_needflush),
        cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view()),
        post.cpu_tlb.inv(),
        post.ctn_mp.perms_wf(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(prc_ptr).inv(),
        post.thrd_mp.perms_wf(),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
        pcid_allocator_objects_wf(post.pcid_allc_mp),
        pcid_allocator_reservations_wf(post.pcid_allc_mp),
        pcid_counters_objects_wf(post.pcid_counters_mp),
    ensures post.inv(),
{
    assert(root == (pre.ctn_mp.spec_index(ctn_ptr).view().root_prc == prc_ptr) && pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)) by {
        process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, thrd_ptr); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, prc_ptr); container_process_tree_wf_at(pre.ctn_mp, pre.prc_mp, ctn_ptr);
        process_root_wf_at(pre.ctn_mp.spec_index(ctn_ptr).view().root_prc, pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view(), pre.prc_mp, prc_ptr);
    };
    thread_exit_destroy_eof_subsystems_inv(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_allocator_relations(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_page_relations(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_allocator_quota_wf(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_process_relations(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_thread_relations(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_cpu_relations(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    thread_exit_destroy_eof_iommu_relations(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    reveal(thread_exit_destroy_eof_transition_framing);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    thread_exit_destroy_eof_staged_pages(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_covers_nonempty_caches); reveal(cpu_dirty_map_process_pcid_match);
        reveal(container_cpu_wf);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); store_buffers_empty_in_step_or_off_at(pre.cpu_op.view(), cpu_id);
    };
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(thread_exit_destroy_eof_transition_framing); cpu_op_unchanged_implies_cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()); halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post); };
}

/// The destroy step, between the lock acquisitions that follow the step's start `start` and the releases that end the

/// The exit's K change with the cpu still held, followed by releasing the cpu (its kernel step ends Idle), is the exit's K change
/// with the cpu released.
pub(super) proof fn kernel_thread_exit_fields_cpu_released(start: &KernelK, held: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    flushed_default_pcid: bool)
    requires
        kernel_thread_exit_fields(start, held, cpu_id, thrd_ptr, flushed_default_pcid, true),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..*held }),
        post.cpu_op.view().view() == held.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(held.cpu_arr.spec_index(cpu_id).value.view().view().state)),
        post.cpu_arr.entries_unchanged_except(&held.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).value.view().view() == held.cpu_arr.spec_index(cpu_id).value.view().view(),
        post.cpu_arr.spec_index(cpu_id).value.killer_info() == held.cpu_arr.spec_index(cpu_id).value.killer_info(),
    ensures
        kernel_thread_exit_fields(start, post, cpu_id, thrd_ptr, flushed_default_pcid, false),
{
    reveal(kernel_thread_exit_fields);
    assert(post.cpu_op.view().view() =~= start.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle));
}

/// The exit's K change keeps the cpu's container `ctn_ptr` and changes the user view of the state the step starts from.
pub(super) proof fn kernel_thread_exit_fields_implies_container_kept_and_u_changed(start: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    flushed_default_pcid: bool, cpu_held: bool, ctn_ptr: RwLockContainerPtr)
    requires
        kernel_thread_exit_fields(start, post, cpu_id, thrd_ptr, flushed_default_pcid, cpu_held),
        start.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
    ensures
        post.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
        kernel_k_to_kernel_u(*start) != kernel_k_to_kernel_u(*post),
{
    reveal(kernel_thread_exit_fields);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(start); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
}
/// step, gives the thread-exit fields from `start`.
pub(super) proof fn thread_exit_destroy_eof_fields(
    start: KernelK, entry: KernelK, mid: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize, cpu_held: bool,
)
    requires
        entry.inv(),
        cpu_held ==> entry.cpu_op.view().view()[cpu_id as int] is InStep,
        ({
            let pcid = entry.prc_mp.spec_index(prc_ptr).view().pcid;
            let owner = entry.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn;
            let pcid_counters_table_ptr = pcid_counters_ptr(entry.ctn_mp.spec_index(owner).view_rodata().view().pcid_allc_ptr);
            entry.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count == start.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count
        }),
        root == (entry.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        entry == (KernelK { pg_arr: entry.pg_arr, allc_4k_mp: entry.allc_4k_mp, pcid_needflush: entry.pcid_needflush, pcid_allc_mp: entry.pcid_allc_mp, pcid_counters_mp: entry.pcid_counters_mp, ..start }),
        forall|c: CpuId, p: Pcid| #![trigger entry.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> entry.pcid_needflush.spec_index(c, p).view() == start.pcid_needflush.spec_index(c, p).view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&start, &KernelK { pcid_allc_mp: start.pcid_allc_mp, ..entry }),
        if entry.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 {
            let pcid_allc_ptr = entry.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr;
            &&& entry.pcid_allc_mp.unchanged_except(&start.pcid_allc_mp, pcid_allc_ptr)
            &&& entry.pcid_allc_mp.spec_index(pcid_allc_ptr).view() == start.pcid_allc_mp.spec_index(pcid_allc_ptr).view()
        } else { entry.pcid_allc_mp == start.pcid_allc_mp },
        thread_exit_destroy_eof_transition_framing(entry, mid, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr),
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(thrd_ptr),
        entry.thrd_mp.dom().contains(thrd_ptr),
        !entry.thrd_mp.spec_index(thrd_ptr).being_killed(),
        entry.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        entry.thrd_mp.spec_index(thrd_ptr).view().callee is None,
        forall|j: int| #![trigger entry.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> entry.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        entry.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        entry.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        entry.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == proc_node_addr,
        entry.prc_mp.dom().contains(prc_ptr),
        entry.prc_mp.spec_index(prc_ptr).view().quota_4k + entry.thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        entry.prc_mp.spec_index(prc_ptr).view().quota_2m + entry.thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        entry.prc_mp.spec_index(prc_ptr).view().quota_1g + entry.thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        entry.ctn_mp.dom().contains(ctn_ptr),
        entry.ctn_mp.dom().contains(owner),
        entry.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        entry.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        entry.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        entry.allc_4k_mp.dom().contains(allc_ptr),
        !entry.cpu_arr.spec_index(cpu_id).view().being_killed(),
        entry.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        entry.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(proc_node_addr),
        entry.prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(proc_node_addr) == thrd_ptr,
        !entry.prc_mp.spec_index(prc_ptr).being_killed(),
        entry.pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr() == cache_node_addr,
        !entry.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        entry.pcid_allc_mp.dom().contains(entry.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        post == (KernelK {
            cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, pcid_needflush: post.pcid_needflush, ctn_mp: post.ctn_mp, prc_mp: post.prc_mp, pg_arr: post.pg_arr,
            allc_4k_mp: post.allc_4k_mp, pcid_allc_mp: post.pcid_allc_mp, pcid_counters_mp: post.pcid_counters_mp, ..mid
        }),
        post.cpu_op.view().view() == mid.cpu_op.view().view().update(cpu_id as int,
            if cpu_held { CpuOpState::InStep } else { cpu_op_after_step(mid.cpu_arr.spec_index(cpu_id).view().view().view().state) }),
        forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> post.pcid_needflush.spec_index(c, p).view() == mid.pcid_needflush.spec_index(c, p).view(),
        post.cpu_arr.entries_unchanged_except(&mid.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == mid.cpu_arr.spec_index(cpu_id).view().view().view(),
        post.cpu_arr.spec_index(cpu_id).value.killer_info() == mid.cpu_arr.spec_index(cpu_id).value.killer_info(),
        post.ctn_mp.unchanged_except(&mid.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).view() == mid.ctn_mp.spec_index(ctn_ptr).view(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == mid.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == mid.ctn_mp.spec_index(ctn_ptr).view_ghost(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == mid.ctn_mp.spec_index(ctn_ptr).being_killed(),
        post.prc_mp.unchanged_except(&mid.prc_mp, prc_ptr),
        post.prc_mp.spec_index(prc_ptr).view() == mid.prc_mp.spec_index(prc_ptr).view(),
        post.prc_mp.spec_index(prc_ptr).view_rodata() == mid.prc_mp.spec_index(prc_ptr).view_rodata(),
        post.prc_mp.spec_index(prc_ptr).view_ghost() == mid.prc_mp.spec_index(prc_ptr).view_ghost(),
        post.prc_mp.spec_index(prc_ptr).being_killed() == mid.prc_mp.spec_index(prc_ptr).being_killed(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &KernelK { pcid_allc_mp: mid.pcid_allc_mp, ..post }),
        ({
            let allc = entry.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr;
            let pcid = entry.prc_mp.spec_index(prc_ptr).view().pcid;
            let cell = entry.pcid_counters_mp.spec_index(pcid_counters_ptr(allc)).cells.spec_index(pcid).view().view();
            if entry.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 && cell.count == 1 {
                post.pcid_allc_mp.unchanged_except(&mid.pcid_allc_mp, allc)
            } else { post.pcid_allc_mp == mid.pcid_allc_mp }
        }),
        post.pcid_allc_mp.spec_index(entry.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view() == mid.pcid_allc_mp.spec_index(entry.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view(),
    ensures kernel_thread_exit_fields(&start, &post, cpu_id, thrd_ptr, entry.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush, cpu_held),
{
    assert(root == (entry.ctn_mp.spec_index(ctn_ptr).view().root_prc == prc_ptr)) by {
        process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, thrd_ptr); container_process_wf_process_at(entry.ctn_mp, entry.prc_mp, prc_ptr); container_process_tree_wf_at(entry.ctn_mp, entry.prc_mp, ctn_ptr);
        process_root_wf_at(entry.ctn_mp.spec_index(ctn_ptr).view().root_prc, entry.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view(), entry.prc_mp, prc_ptr);
    };
    reveal(thread_exit_destroy_eof_transition_framing); reveal(kernel_thread_exit_fields); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, thrd_ptr);
    let masked_entry = KernelK { pcid_allc_mp: start.pcid_allc_mp, ..entry };
    let masked_post = KernelK { pcid_allc_mp: mid.pcid_allc_mp, ..post };
    assert(masked_entry.ctn_mp == entry.ctn_mp && masked_entry.sched_mp == entry.sched_mp && masked_entry.allc_4k_mp == entry.allc_4k_mp && masked_entry.allc_2m_mp == entry.allc_2m_mp
        && masked_entry.allc_1g_mp == entry.allc_1g_mp && masked_entry.cpu_set_mp == entry.cpu_set_mp && masked_entry.cpu_offline_mp == entry.cpu_offline_mp);
    assert(masked_post.ctn_mp == post.ctn_mp && masked_post.sched_mp == post.sched_mp && masked_post.allc_4k_mp == post.allc_4k_mp && masked_post.allc_2m_mp == post.allc_2m_mp
        && masked_post.allc_1g_mp == post.allc_1g_mp && masked_post.cpu_set_mp == post.cpu_set_mp && masked_post.cpu_offline_mp == post.cpu_offline_mp);
    page_ptr_roundtrip();
    reveal(container_owned_pages_wf); reveal(container_allocator_wf);
    let pcid_allc_ptr = entry.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr;
    let zombie = mid.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 0;
    let pcid = entry.prc_mp.spec_index(prc_ptr).view().pcid;
    assert(entry.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid) by { reveal(process_pagetable_wf); reveal(process_objects_wf); };
    assert forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        entry.ctn_mp.dom().contains(c) implies {
        let a = start.pcid_allc_mp.spec_index(start.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view();
        let process = start.prc_mp.spec_index(prc_ptr);
        post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
            == if zombie && c == ctn_ptr && start.pcid_counters_mp.spec_index(pcid_counters_ptr(start.ctn_mp.spec_index(process.view_rodata().view().owning_ctn).view_rodata().view().pcid_allc_ptr)).cells.spec_index(process.view().pcid).view().view().count == 1 { a.push(pcid) } else { a }
    } by {
        if c != ctn_ptr {
            assert(entry.pcid_allc_mp.dom().contains(entry.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr) && entry.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr != pcid_allc_ptr) by { reveal(container_pcid_allocator_wf); };
        }
    };
}
} // verus!
