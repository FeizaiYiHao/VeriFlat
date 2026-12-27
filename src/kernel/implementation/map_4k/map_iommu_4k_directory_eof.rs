use vstd::prelude::*;
use crate::*;
use super::mmap_4k_build_structure::MissingPageTableLevel;
use super::mmap_4k_build_structure_spec::*;
use super::map_iommu_4k_spec::*;

verus! {
/// Retypes the staged page `pg_ptr` into a table page of the IOMMU table `iommu_table_ptr`, adds it to the table's page
/// closure, and charges it to `quota_thrd_ptr`; every other kernel field is unchanged.
#[verifier::opaque]
pub(super) open spec fn install_staged_4k_iommu_table_page_eof_transition_framing(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, iommu_table_ptr: RwLockPageTableRoot,
) -> bool {
    let pg_idx = page_ptr2page_index(pg_ptr);
    let old_it = pre.it_mp.spec_index(iommu_table_ptr);
    let new_it = post.it_mp.spec_index(iommu_table_ptr);
    let old_page = pre.pg_arr.spec_index(pg_idx).view();
    let new_page = post.pg_arr.spec_index(pg_idx).view();
    let old_thread = pre.thrd_mp.spec_index(quota_thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(quota_thrd_ptr);
    &&& post == (KernelK { it_mp: post.it_mp, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, ..pre })
    &&& post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr)
    &&& new_it.locking_thread() == old_it.locking_thread()
    &&& new_it.being_killed() == old_it.being_killed()
    &&& new_it.view().page_closure() == old_it.view().page_closure().insert(pg_ptr)
    &&& new_it.view().mapping_4k() == old_it.view().mapping_4k()
    &&& new_it.view().cr3 == old_it.view().cr3
    &&& new_it.view().prc_ptr == old_it.view().prc_ptr
    &&& new_it.view().did == old_it.view().did
    &&& forall|i: L4Index| #![trigger new_it.view().spec_resolve_mapping_l4(i)] pei_valid(i) && old_it.view().spec_resolve_mapping_l4(i) is Some ==> new_it.view().spec_resolve_mapping_l4(i) == old_it.view().spec_resolve_mapping_l4(i)
    &&& forall|i: L4Index, j: L3Index| #![trigger new_it.view().spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old_it.view().spec_resolve_mapping_l3(i, j) is Some
        ==> new_it.view().spec_resolve_mapping_l3(i, j) == old_it.view().spec_resolve_mapping_l3(i, j)
    &&& forall|i: L4Index, j: L3Index, k: L2Index| #![trigger new_it.view().spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
        && old_it.view().spec_resolve_mapping_l2(i, j, k) is Some ==> new_it.view().spec_resolve_mapping_l2(i, j, k) == old_it.view().spec_resolve_mapping_l2(i, j, k)
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& new_page.is_init()
    &&& new_page.locking_thread() == old_page.locking_thread()
    &&& new_page.being_killed() == old_page.being_killed()
    &&& new_page.view_rodata() == old_page.view_rodata()
    &&& new_page.view_ghost() == old_page.view_ghost()
    &&& new_page.view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: iommu_table_ptr, table_type: IOMMU_TYPE } })
    &&& new_page.view().perm_4k.view() is None
    &&& new_page.view().addr == old_page.view().addr
    &&& new_page.view().ref_count == old_page.view().ref_count
    &&& new_page.view().owning_ctn == old_page.view().owning_ctn
    &&& new_page.view().mappings.view() == old_page.view().mappings.view()
    &&& new_page.view().iommu_mappings.view() == old_page.view().iommu_mappings.view()
    &&& new_page.view().free_list_node_storage == old_page.view().free_list_node_storage
    &&& new_page.view().free_list == old_page.view().free_list
    &&& new_page.view().perm_2m.view() == old_page.view().perm_2m.view()
    &&& new_page.view().perm_1g.view() == old_page.view().perm_1g.view()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, quota_thrd_ptr)
    &&& new_thread.is_init()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.view() == (Thread {
        quota_4k: new_thread.view().quota_4k, temp_allc_cache_4k: new_thread.view().temp_allc_cache_4k, syscall_progress: new_thread.view().syscall_progress, ..old_thread.view()
    })
    &&& new_thread.view().temp_allc_cache_4k.view() == old_thread.view().temp_allc_cache_4k.view().remove(pg_ptr)
    &&& new_thread.view().quota_4k == old_thread.view().quota_4k - 1
    &&& new_thread.view().syscall_progress.view() == iommu_map_4k_progress_after_directory(old_thread.view().syscall_progress.view(), level)
}

proof fn install_staged_4k_iommu_table_page_eof_subsystems_inv(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
        iommu_table_objects_wf(post.it_mp),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread() is Write,
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(quota_thrd_ptr).locking_thread() is Write,
    ensures post.subsystems_inv(),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(page_array_wf(post.pg_arr)) by { reveal(page_array_wf); reveal(Page::mappings_va_valid); };
    assert(thread_objects_wf(post.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked);
        reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_ipc_transit_wf);
    };
}

proof fn install_staged_4k_iommu_table_page_eof_process_iommu_table(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        !pre.it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
    ensures process_iommu_table_wf(post.prc_mp, post.it_mp),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
}

proof fn install_staged_4k_iommu_table_page_eof_emptied_tables(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        !pre.it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
    ensures process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
        reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf);
    };
}

proof fn install_staged_4k_iommu_table_page_eof_page_iommu_mappings(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        !pre.it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
    ensures
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(iommu_table_objects_wf); };
    assert(container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by {
        reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf);
    };
}

proof fn install_staged_4k_iommu_table_page_eof_object_pages_owner(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        !pre.it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
    ensures process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { reveal(process_object_pages_owner_wf); reveal(process_iommu_table_wf); reveal(iommu_table_pages_wf); };
}

proof fn install_staged_4k_iommu_table_page_eof_iommu_table_pages(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        !pre.it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        post.subsystems_inv(),
    ensures iommu_table_pages_wf(post.it_mp, post.pg_arr),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(index_valid(NUM_PAGES, page_ptr2page_index(pg_ptr))) by { page_ptr_valid_implies_page_index_valid(); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { reveal(iommu_table_pages_wf); page_ptr_roundtrip(); };
}

proof fn install_staged_4k_iommu_table_page_eof_memory_management_inv(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
        post.subsystems_inv(),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
    ensures post.memory_management_inv(),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { cpu_set_pages_wf_preserved_for_page_state_eq(pre.cpu_set_mp, post.cpu_set_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        page_pagetable_wf_preserved_for_nonmapped_page_change(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr, pg_idx);
    };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
        assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_staged_4k_pages_wf); };
        assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
        container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
        container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
    };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by { container_allocator_free_4k_page_wf_preserved_for_nonfree_page_change(post.allc_4k_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, pg_idx); };
}

proof fn install_staged_4k_iommu_table_page_eof_process_management_inv(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_thread_process_management_fields(post.prc_mp, pre.thrd_mp, post.thrd_mp); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
}

pub(super) proof fn install_staged_4k_iommu_table_page_eof(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, pg_ptr: PagePtr, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        install_staged_4k_iommu_table_page_eof_transition_framing(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr),
        page_ptr_valid(pg_ptr),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        pre.it_mp.dom().contains(iommu_table_ptr),
        !pre.it_mp.spec_index(iommu_table_ptr).view().page_closure().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: quota_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k >= 1,
        iommu_table_objects_wf(post.it_mp),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread() is Write,
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(quota_thrd_ptr).locking_thread() is Write,
    ensures post.inv(),
{
    install_staged_4k_iommu_table_page_eof_subsystems_inv(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_process_iommu_table(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_emptied_tables(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_page_iommu_mappings(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_object_pages_owner(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_iommu_table_pages(pre, post, level, pg_ptr, quota_thrd_ptr, prc_ptr, ctn_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_memory_management_inv(pre, post, level, pg_ptr, quota_thrd_ptr, ctn_ptr, iommu_table_ptr);
    install_staged_4k_iommu_table_page_eof_process_management_inv(pre, post, level, pg_ptr, quota_thrd_ptr, iommu_table_ptr);
    reveal(install_staged_4k_iommu_table_page_eof_transition_framing);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
}
}
