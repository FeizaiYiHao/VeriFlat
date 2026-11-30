use vstd::prelude::*;
use crate::*;

verus! {
/// Complete kernel-state summary of `create_endpoint_from_staged_page`.
#[verifier::opaque]
pub(super) open spec fn create_endpoint_from_staged_page_eof_transition_framing(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
) -> bool {
    let pg_idx = page_ptr2page_index(pg_ptr);
    let pre_page = pre.pg_arr.spec_index(pg_idx).view();
    let post_page = post.pg_arr.spec_index(pg_idx).view();
    let pre_container = pre.ctn_mp.spec_index(ctn_ptr);
    let post_container = post.ctn_mp.spec_index(ctn_ptr);
    let pre_staging = pre.thrd_mp.spec_index(staging_thrd_ptr);
    let post_staging = post.thrd_mp.spec_index(staging_thrd_ptr);
    let endpoint = post.ep_mp.spec_index(pg_ptr);
    &&& post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, ..pre })
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& post_page.view() == (Page { state: PageState::Allocated4k { state: Allocated4KPageState::AsEndpoint }, perm_4k: post_page.view().perm_4k, ..pre_page.view() })
    &&& post_page.view().perm_4k.view().is_none()
    &&& post_page.view_rodata() == pre_page.view_rodata()
    &&& post_page.view_ghost() == pre_page.view_ghost()
    &&& post_page.locking_thread() == pre_page.locking_thread()
    &&& post_page.being_killed() == pre_page.being_killed()
    &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c).view_ghost().owned_threads.view()]
        pre.ctn_mp.dom().contains(c) ==> post.ctn_mp.spec_index(c).view_ghost().owned_threads.view() == pre.ctn_mp.spec_index(c).view_ghost().owned_threads.view()
    &&& post_container.view() == pre_container.view()
    &&& post_container.view_rodata() == pre_container.view_rodata()
    &&& post_container.view_ghost() == (ContainerGhost { owned_endpoints: Ghost(pre_container.view_ghost().owned_endpoints.view().insert(pg_ptr)), ..pre_container.view_ghost() })
    &&& post_container.locking_thread() == pre_container.locking_thread()
    &&& post_container.being_killed() == pre_container.being_killed()
    &&& post_container.killer_info() == pre_container.killer_info()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, staging_thrd_ptr)
    &&& post_staging.view() == (Thread {
        quota_4k: post_staging.view().quota_4k, temp_alloc_cache_4k: post_staging.view().temp_alloc_cache_4k,
        endpoint_descriptors: post_staging.view().endpoint_descriptors, ..pre_staging.view()
    })
    &&& post_staging.view().temp_alloc_cache_4k.view() == pre_staging.view().temp_alloc_cache_4k.view().remove(pg_ptr)
    &&& post_staging.view().quota_4k == pre_staging.view().quota_4k - 1
    &&& post_staging.view().endpoint_descriptors.view() == pre_staging.view().endpoint_descriptors.view().update(ep_idx as int, Some(pg_ptr))
    &&& post_staging.locking_thread() == pre_staging.locking_thread()
    &&& post_staging.being_killed() == pre_staging.being_killed()
    &&& post_staging.killer_info() == pre_staging.killer_info()
    &&& post_staging.view_ghost() == pre_staging.view_ghost()
    &&& post.ep_mp.dom() == pre.ep_mp.dom().insert(pg_ptr)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(e)] pre.ep_mp.dom().contains(e) ==> post.ep_mp.spec_index(e) == pre.ep_mp.spec_index(e)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(e).view().owning_threads.view()]
        pre.ep_mp.dom().contains(e) ==> post.ep_mp.spec_index(e).view().owning_threads.view() == pre.ep_mp.spec_index(e).view().owning_threads.view()
    &&& endpoint.is_init()
    &&& !endpoint.being_killed()
    &&& endpoint.view().queue.view() == Seq::<RwLockThreadPtr>::empty()
    &&& endpoint.view().queue_state == EndpointState::RECEIVE
    &&& endpoint.view().owning_threads.view() == set![(staging_thrd_ptr, ep_idx)]
    &&& endpoint.view().owning_container == ctn_ptr
}

proof fn create_endpoint_from_staged_page_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_alloc_cache_4k.view() =~= Set::<PagePtr>::empty().insert(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thread_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == ctn_ptr,
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
        page_array_wf(post.pg_arr),
        container_perms_wf(post.ctn_mp),
        thread_perms_wf(post.thrd_mp),
        endpoint_perms_wf(post.ep_mp),
    ensures
        container_process_allocator_quota_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(create_endpoint_from_staged_page_eof_transition_framing);
    assert(container_process_allocator_quota_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        assert(container_process_allocator_quota_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
            container_process_allocator_quota_4k_wf_preserved_for_thread_4k_fields(pre.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, pre.allc_4k_mp);
            container_process_allocator_quota_4k_wf_preserved_for_container_allocator_eq(pre.ctn_mp, post.ctn_mp, post.prc_mp, post.thrd_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp);
            reveal(container_thread_wf);
            unchanged_members_implies_thread_effective_quota_4k_fold_sum_eq_forall();
            unchanged_thread_pending_4k_implies_per_container_pending_4k_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_process_allocator_quota_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
            container_process_allocator_quota_2m_wf_preserved_for_thread_2m_fields(pre.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, pre.allc_2m_mp);
            container_process_allocator_quota_2m_wf_preserved_for_container_allocator_eq(pre.ctn_mp, post.ctn_mp, post.prc_mp, post.thrd_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_4k_mp, pre.allc_1g_mp);
            reveal(container_thread_wf);
            unchanged_members_implies_thread_effective_quota_2m_fold_sum_eq_forall();
            unchanged_thread_pending_2m_implies_per_container_pending_2m_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_process_allocator_quota_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
            reveal(container_process_allocator_quota_1g_wf); reveal(container_thread_wf);
            unchanged_members_implies_thread_effective_quota_1g_fold_sum_eq_forall();
            unchanged_thread_pending_1g_implies_per_container_pending_1g_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
    };
}

proof fn create_endpoint_from_staged_page_eof_page_object_owner_wf(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_alloc_cache_4k.view() =~= Set::<PagePtr>::empty().insert(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thread_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == ctn_ptr,
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
        page_array_wf(post.pg_arr),
        container_perms_wf(post.ctn_mp),
        thread_perms_wf(post.thrd_mp),
        endpoint_perms_wf(post.ep_mp),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
    ensures
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
{
    reveal(create_endpoint_from_staged_page_eof_transition_framing);
    reveal(page_object_owner_wf); reveal(container_owned_pages_wf); reveal(page_array_wf);
}

proof fn create_endpoint_from_staged_page_eof_object_pages_wf(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_alloc_cache_4k.view() =~= Set::<PagePtr>::empty().insert(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thread_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == ctn_ptr,
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
        page_array_wf(post.pg_arr),
        container_perms_wf(post.ctn_mp),
        thread_perms_wf(post.thrd_mp),
        endpoint_perms_wf(post.ep_mp),
    ensures
        thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr),
        endpoint_pages_wf(post.ep_mp, post.pg_arr),
{
    reveal(create_endpoint_from_staged_page_eof_transition_framing);
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_4k_pages_wf); };
    assert(endpoint_pages_wf(post.ep_mp, post.pg_arr)) by { reveal(endpoint_pages_wf); };
}

proof fn create_endpoint_from_staged_page_eof_memory_management_inv(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_alloc_cache_4k.view() =~= Set::<PagePtr>::empty().insert(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thread_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == ctn_ptr,
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
        page_array_wf(post.pg_arr),
        container_perms_wf(post.ctn_mp),
        thread_perms_wf(post.thrd_mp),
        endpoint_perms_wf(post.ep_mp),
    ensures
        post.memory_management_inv(),
{
    reveal(create_endpoint_from_staged_page_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    create_endpoint_from_staged_page_eof_page_object_owner_wf(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx);
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { page_pagetable_wf_preserved_for_nonmapped_page_change(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr, pg_idx); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by {
        page_iommu_table_wf_preserved_for_nonmapped_page_change(pre.ctn_mp, pre.prc_mp, pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr, pg_idx);
        reveal(page_iommu_table_wf);
    };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
        assert(post.pg_arr.spec_index(pg_idx).view().view().mappings() == pre.pg_arr.spec_index(pg_idx).view().view().mappings());
        reveal(process_emptied_tables_wf);
    };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { cpu_set_pages_wf_preserved_for_page_state_eq(pre.cpu_set_mp, post.cpu_set_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    create_endpoint_from_staged_page_eof_object_pages_wf(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx);
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    create_endpoint_from_staged_page_eof_allocator_quota_wf(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx);
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { container_allocator_wf_preserved_for_owner_depth_eq(pre.ctn_mp, post.ctn_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_1g_mp, post.allc_1g_mp); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(allocator_free_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by { container_allocator_free_4k_page_wf_preserved_for_nonfree_page_change(post.allc_4k_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_free_2m_pages_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_free_1g_pages_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
}

proof fn create_endpoint_from_staged_page_eof_ref_counter_wf(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        thread_endpoint_ref_counter_wf(pre.thrd_mp, pre.ep_mp),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().endpoint_descriptors.wf(),
        edp_idx_valid(ep_idx),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().endpoint_descriptors.view()[ep_idx as int] is None,
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
    ensures
        thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp),
{
    reveal(create_endpoint_from_staged_page_eof_transition_framing); reveal(thread_endpoint_ref_counter_wf);
}

proof fn create_endpoint_from_staged_page_eof_process_management_inv(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_container == ctn_ptr,
        edp_idx_valid(ep_idx),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().endpoint_descriptors.view()[ep_idx as int] is None,
        !pre.ep_mp.dom().contains(pg_ptr),
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
        container_perms_wf(post.ctn_mp),
        thread_perms_wf(post.thrd_mp),
        endpoint_perms_wf(post.ep_mp),
    ensures
        post.process_management_inv(),
{
    reveal(create_endpoint_from_staged_page_eof_transition_framing);
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert(post.ctn_mp.spec_index(post.rt_ctn).view_ghost().owned_processes.view().contains(post.ctn_mp.spec_index(post.rt_ctn).view().root_process)) by { reveal(container_root_wf); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(per_container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(per_container_process_tree_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { reveal(container_endpoint_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { container_cpu_wf_preserved_for_container_cpu_fields_eq(pre.ctn_mp, post.ctn_mp, post.cpu_set_mp, post.cpu_arr); };
    assert(thread_endpoint_ref_counter_wf(post.thrd_mp, post.ep_mp)) by {
        thread_perms_wf_at(pre.thrd_mp, staging_thrd_ptr); create_endpoint_from_staged_page_eof_ref_counter_wf(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx);
    };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.ep_mp)) by { reveal(thread_endpoint_queue_wf); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_call_link_eq(pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(container_thread_wf); };
    assert(thread_dangling_chain_end_wf(post.thrd_mp)) by { thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { reveal(container_endpoint_wf); reveal(thread_endpoint_ref_counter_wf); reveal(container_thread_endpoint_wf); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(process_pcid_allocator_wf(post.ctn_mp, post.prc_mp, post.pcid_allc_mp)) by { reveal(process_pcid_allocator_wf); };
    assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_thread_wf); container_thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_running_thread_eq(pre.thrd_mp, post.thrd_mp, pre.cpu_arr, post.cpu_arr); };
}

pub(super) proof fn create_endpoint_from_staged_page_eof_inv(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, ep_idx: EndpointIdx,
)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_container == ctn_ptr,
        edp_idx_valid(ep_idx),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().endpoint_descriptors.view()[ep_idx as int] is None,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_alloc_cache_4k.view() =~= Set::<PagePtr>::empty().insert(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thread_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == ctn_ptr,
        !pre.ep_mp.dom().contains(pg_ptr),
        create_endpoint_from_staged_page_eof_transition_framing(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx),
        page_array_wf(post.pg_arr),
        container_perms_wf(post.ctn_mp),
        thread_perms_wf(post.thrd_mp),
        endpoint_perms_wf(post.ep_mp),
    ensures
        post.inv(),
{
    create_endpoint_from_staged_page_eof_memory_management_inv(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx);
    create_endpoint_from_staged_page_eof_process_management_inv(pre, post, pg_ptr, ctn_ptr, staging_thrd_ptr, ep_idx);
    reveal(create_endpoint_from_staged_page_eof_transition_framing);
    assert(post.default_pagetable_wf()) by { reveal(KernelK::default_pagetable_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pt_mp, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf);
    };
}
}
