use vstd::prelude::*;
use crate::*;

verus! {
/// Kernel invariants read page payloads, never the current page lock owner.
pub open spec fn page_invariant_fields_unchanged(pre: PageLockedArray, post: PageLockedArray) -> bool {
    forall|pg_idx: PageIndex| #![trigger pre.spec_index(pg_idx)] #![trigger post.spec_index(pg_idx)] index_valid(NUM_PAGES, pg_idx) ==> post.spec_index(pg_idx).view().view() == pre.spec_index(pg_idx).view().view()
}

pub proof fn page_lock_op_implies_page_invariant_fields_unchanged(pre: PageLockedArray, post: PageLockedArray, changed: PageIndex)
    requires
        post.unchanged_except(&pre, changed),
    ensures
        page_invariant_fields_unchanged(pre, post),
{
}

pub proof fn memory_management_inv_preserved_for_page_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.memory_management_inv(),
        container_objects_wf(pre.ctn_mp),
        pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view()),
        iommu_table_objects_wf(pre.it_mp),
        page_invariant_fields_unchanged(pre.pg_arr, post.pg_arr),
        post.pci_bars.view() == pre.pci_bars.view(),
        post.pt_mp == pre.pt_mp,
        post.pt_lower == pre.pt_lower,
        post.it_mp == pre.it_mp,
        post.ctn_mp == pre.ctn_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.prc_mp == pre.prc_mp,
        post.thrd_mp == pre.thrd_mp,
        post.edp_mp == pre.edp_mp,
        post.allc_4k_mp == pre.allc_4k_mp,
        post.allc_2m_mp == pre.allc_2m_mp,
        post.allc_1g_mp == pre.allc_1g_mp,
    ensures
        post.memory_management_inv(),
{
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { reveal(container_objects_wf); reveal(container_owned_pages_wf); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); };
    assert(hugepage_2m_wf(post.pg_arr)) by { reveal(hugepage_2m_wf); };
    assert(hugepage_1g_wf(post.pg_arr)) by { reveal(hugepage_1g_wf); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(pagetable_lower_wf); reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(iommu_table_objects_wf); reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(pagetable_pages_wf); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { reveal(iommu_table_pages_wf); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_4k_pages_wf); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_1g_pages_wf); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_free_page_ptrs_wf);
        reveal(allocator_4k_free_lists_wf);
        reveal(allocator_global_pool_4k_pages_wf);
        reveal(allocator_cpu_cache_4k_pages_wf);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by {
        reveal(allocator_free_page_ptrs_wf);
        reveal(allocator_2m_free_lists_wf);
        reveal(allocator_global_pool_2m_pages_wf);
        reveal(allocator_cpu_cache_2m_pages_wf);
    };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by {
        reveal(allocator_free_page_ptrs_wf);
        reveal(allocator_1g_free_lists_wf);
        reveal(allocator_global_pool_1g_pages_wf);
        reveal(allocator_cpu_cache_1g_pages_wf);
    };
}

pub proof fn page_invariant_fields_unchanged_implies_memory_management_inv_preserved_forall()
    ensures
        forall|pre: KernelK, post: KernelK|
            #![trigger pre.memory_management_inv(), post.memory_management_inv()]
            pre.memory_management_inv() && container_objects_wf(pre.ctn_mp) && pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view())
                && iommu_table_objects_wf(pre.it_mp) && page_invariant_fields_unchanged(pre.pg_arr, post.pg_arr) && {
                &&& post.pci_bars.view() == pre.pci_bars.view()
                &&& post.pt_mp == pre.pt_mp
                &&& post.pt_lower == pre.pt_lower
                &&& post.it_mp == pre.it_mp
                &&& post.ctn_mp == pre.ctn_mp
                &&& post.sched_mp == pre.sched_mp
                &&& post.pcid_allc_mp == pre.pcid_allc_mp
                &&& post.cpu_set_mp == pre.cpu_set_mp
                &&& post.prc_mp == pre.prc_mp
                &&& post.thrd_mp == pre.thrd_mp
                &&& post.edp_mp == pre.edp_mp
                &&& post.allc_4k_mp == pre.allc_4k_mp
                &&& post.allc_2m_mp == pre.allc_2m_mp
                &&& post.allc_1g_mp == pre.allc_1g_mp
            } ==> post.memory_management_inv(),
{
    assert forall|pre: KernelK, post: KernelK| #![auto]
        pre.memory_management_inv() && container_objects_wf(pre.ctn_mp) && pagetable_lower_wf(pre.pt_mp, pre.pt_lower.view())
            && iommu_table_objects_wf(pre.it_mp) && page_invariant_fields_unchanged(pre.pg_arr, post.pg_arr) && {
            &&& post.pci_bars.view() == pre.pci_bars.view()
            &&& post.pt_mp == pre.pt_mp
            &&& post.pt_lower == pre.pt_lower
            &&& post.it_mp == pre.it_mp
            &&& post.ctn_mp == pre.ctn_mp
            &&& post.sched_mp == pre.sched_mp
            &&& post.pcid_allc_mp == pre.pcid_allc_mp
            &&& post.cpu_set_mp == pre.cpu_set_mp
            &&& post.prc_mp == pre.prc_mp
            &&& post.thrd_mp == pre.thrd_mp
            &&& post.edp_mp == pre.edp_mp
            &&& post.allc_4k_mp == pre.allc_4k_mp
            &&& post.allc_2m_mp == pre.allc_2m_mp
            &&& post.allc_1g_mp == pre.allc_1g_mp
        }
    implies post.memory_management_inv() by { memory_management_inv_preserved_for_page_invariant_fields(pre, post); };
}

pub proof fn lock_op_implies_page_array_wf_preserved_forall()
    ensures
        forall|pre: PageLockedArray, post: PageLockedArray, changed: PageIndex|
            #![trigger page_array_wf(pre), page_array_wf(post), post.spec_index(changed)]
            page_array_wf(pre) && index_valid(NUM_PAGES, changed) && post.inv() && post.unchanged_except(&pre, changed) && post.spec_index(changed).view().inv() ==> page_array_wf(post),
{ reveal(page_array_wf); }
}
