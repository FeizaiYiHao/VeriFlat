use vstd::prelude::*;
use crate::*;

verus! {
/// The 4K quota return commit: the process loses `return_amount` 4K quota and the 4K allocator's quota gains it; nothing else changes.
#[verifier::opaque]
pub(super) open spec fn commit_return_quota_4k_eof_transition_framing(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, alloc_ptr_4k: RwLockPageAllocatorPtr, return_amount: usize) -> bool {
    let old_process = pre.prc_mp.spec_index(prc_ptr);
    let new_process = post.prc_mp.spec_index(prc_ptr);
    let old_alloc = pre.allc_4k_mp.spec_index(alloc_ptr_4k);
    let new_alloc = post.allc_4k_mp.spec_index(alloc_ptr_4k);
    &&& *post == (KernelK { prc_mp: post.prc_mp, allc_4k_mp: post.allc_4k_mp, ..*pre })
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& new_process.is_init() == old_process.is_init()
    &&& new_process.view_rodata() == old_process.view_rodata()
    &&& new_process.view_ghost() == old_process.view_ghost()
    &&& new_process.locking_thread() == old_process.locking_thread()
    &&& new_process.being_killed() == old_process.being_killed()
    &&& new_process.killer_info() == old_process.killer_info()
    &&& new_process.view() == (Process { quota_4k: new_process.view().quota_4k, ..old_process.view() })
    &&& new_process.view().quota_4k + return_amount == old_process.view().quota_4k
    &&& post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, alloc_ptr_4k)
    &&& new_alloc.quota.is_init() == old_alloc.quota.is_init()
    &&& new_alloc.quota.view_rodata() == old_alloc.quota.view_rodata()
    &&& new_alloc.quota.view_ghost() == old_alloc.quota.view_ghost()
    &&& new_alloc.quota.locking_thread() == old_alloc.quota.locking_thread()
    &&& new_alloc.quota.being_killed() == old_alloc.quota.being_killed()
    &&& new_alloc.cpu_caches == old_alloc.cpu_caches
    &&& new_alloc.global_pool == old_alloc.global_pool
    &&& new_alloc.owning_ctn == old_alloc.owning_ctn
    &&& new_alloc.total_free_pgs == old_alloc.total_free_pgs
    &&& new_alloc.quota.view() == (AllocatorQuota { value: new_alloc.quota.view().value, ..old_alloc.quota.view() })
    &&& new_alloc.quota.view().value == old_alloc.quota.view().value + return_amount
}

/// Closes every kernel invariant after the 4K quota return commit from the entry invariants, the summary, and the
/// permission maps the two borrows guarantee; also states each container's allocator quota change, which needs allocator-pointer injectivity.
pub(super) proof fn commit_return_quota_4k_eof(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, alloc_ptr_4k: RwLockPageAllocatorPtr, return_amount: usize)
    requires
        pre.inv(),
        commit_return_quota_4k_eof_transition_framing(pre, post, prc_ptr, alloc_ptr_4k, return_amount),
        pre.ctn_mp.dom().contains(ctn_ptr),
        !pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        post.prc_mp.perms_wf(),
        post.allc_4k_mp.perms_wf(),
    ensures
        post.inv(),
        forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
            pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int + if c == ctn_ptr { return_amount as int } else { 0 },
{
    reveal(commit_return_quota_4k_eof_transition_framing);
    assert(allocator_objects_wf(post.allc_4k_mp) && post.allc_4k_mp.spec_index(alloc_ptr_4k).wf()) by { reveal(allocator_objects_wf); };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); reveal(process_objects_wf); };
    assert(post.memory_management_inv()) by {
        assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by { allocator_pages_wf_preserved_for_allocator_fields_except_quota(); };
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { container_process_page_pagetable_wf_preserved_for_process_fields_except_quota(); };
        assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_process_fields_except_quota(); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(*pre, *post); };
        assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
            reveal(container_allocator_quota_sum_4k_wf); reveal(container_process_wf); reveal(container_allocator_wf);
            one_member_changed_implies_process_effective_quota_4k_fold_sum_changed_by_forall(prc_ptr, -(return_amount as int));
            unchanged_members_implies_process_effective_quota_4k_fold_sum_eq_forall();
        };
        assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by { container_allocator_quota_sum_2m_wf_preserved_for_process_2m_fields(post.ctn_mp, post.thrd_mp, post.allc_2m_mp, pre.prc_mp, post.prc_mp); };
        assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by { container_allocator_quota_sum_1g_wf_preserved_for_process_1g_fields(post.ctn_mp, post.thrd_mp, post.allc_1g_mp, pre.prc_mp, post.prc_mp); };
        assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { container_allocator_wf_preserved_for_allocator_fields_except_quota(); };
        assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); reveal(container_allocator_wf); };
        assert(allocator_free_page_ptrs_wf(post.allc_4k_mp)) by { global_pool_and_cpu_caches_unchanged_implies_allocator_free_page_ptrs_wf_preserved_forall::<ALLOCATOR_SIZE_4K>(); };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); reveal(process_pagetable_wf); };
        assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by { lock_op_implies_allocator_4k_free_lists_wf_preserved(*pre, *post); };
    };
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved(); };
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_process_fields_except_quota(); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_membership_fields_unchanged_implies_process_thread_wf_preserved_forall(); };
    };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_process_fields_except_quota(); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { process_iommu_root_table_wf_preserved_for_process_fields_except_quota(); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { iommu_tlb_wf_spec_preserved_for_process_fields_except_quota(); };
    reveal(container_allocator_wf);
}

/// The 2M quota return commit: the process loses `return_amount` 2M quota and the 2M allocator's quota gains it; nothing else changes.
#[verifier::opaque]
pub(super) open spec fn commit_return_quota_2m_eof_transition_framing(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, alloc_ptr_2m: RwLockPageAllocatorPtr, return_amount: usize) -> bool {
    let old_process = pre.prc_mp.spec_index(prc_ptr);
    let new_process = post.prc_mp.spec_index(prc_ptr);
    let old_alloc = pre.allc_2m_mp.spec_index(alloc_ptr_2m);
    let new_alloc = post.allc_2m_mp.spec_index(alloc_ptr_2m);
    &&& *post == (KernelK { prc_mp: post.prc_mp, allc_2m_mp: post.allc_2m_mp, ..*pre })
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& new_process.is_init() == old_process.is_init()
    &&& new_process.view_rodata() == old_process.view_rodata()
    &&& new_process.view_ghost() == old_process.view_ghost()
    &&& new_process.locking_thread() == old_process.locking_thread()
    &&& new_process.being_killed() == old_process.being_killed()
    &&& new_process.killer_info() == old_process.killer_info()
    &&& new_process.view() == (Process { quota_2m: new_process.view().quota_2m, ..old_process.view() })
    &&& new_process.view().quota_2m + return_amount == old_process.view().quota_2m
    &&& post.allc_2m_mp.unchanged_except(&pre.allc_2m_mp, alloc_ptr_2m)
    &&& new_alloc.quota.is_init() == old_alloc.quota.is_init()
    &&& new_alloc.quota.view_rodata() == old_alloc.quota.view_rodata()
    &&& new_alloc.quota.view_ghost() == old_alloc.quota.view_ghost()
    &&& new_alloc.quota.locking_thread() == old_alloc.quota.locking_thread()
    &&& new_alloc.quota.being_killed() == old_alloc.quota.being_killed()
    &&& new_alloc.cpu_caches == old_alloc.cpu_caches
    &&& new_alloc.global_pool == old_alloc.global_pool
    &&& new_alloc.owning_ctn == old_alloc.owning_ctn
    &&& new_alloc.total_free_pgs == old_alloc.total_free_pgs
    &&& new_alloc.quota.view() == (AllocatorQuota { value: new_alloc.quota.view().value, ..old_alloc.quota.view() })
    &&& new_alloc.quota.view().value == old_alloc.quota.view().value + return_amount
}

/// Closes every kernel invariant after the 2M quota return commit from the entry invariants, the summary, and the
/// permission maps the two borrows guarantee; also states each container's allocator quota change, which needs allocator-pointer injectivity.
pub(super) proof fn commit_return_quota_2m_eof(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, alloc_ptr_2m: RwLockPageAllocatorPtr, return_amount: usize)
    requires
        pre.inv(),
        commit_return_quota_2m_eof_transition_framing(pre, post, prc_ptr, alloc_ptr_2m, return_amount),
        pre.ctn_mp.dom().contains(ctn_ptr),
        !pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        post.prc_mp.perms_wf(),
        post.allc_2m_mp.perms_wf(),
    ensures
        post.inv(),
        forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
            pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int + if c == ctn_ptr { return_amount as int } else { 0 },
{
    reveal(commit_return_quota_2m_eof_transition_framing);
    assert(allocator_objects_wf(post.allc_2m_mp) && post.allc_2m_mp.spec_index(alloc_ptr_2m).wf()) by { reveal(allocator_objects_wf); };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); reveal(process_objects_wf); };
    assert(post.memory_management_inv()) by {
        assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by { allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr); };
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { container_process_page_pagetable_wf_preserved_for_process_fields_except_quota(); };
        assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_process_fields_except_quota(); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(*pre, *post); };
        assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by { container_allocator_quota_sum_4k_wf_preserved_for_process_4k_fields(post.ctn_mp, post.thrd_mp, post.allc_4k_mp, pre.prc_mp, post.prc_mp); };
        assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
            reveal(container_allocator_quota_sum_2m_wf); reveal(container_process_wf); reveal(container_allocator_wf);
            one_member_changed_implies_process_effective_quota_2m_fold_sum_changed_by_forall(prc_ptr, -(return_amount as int));
            unchanged_members_implies_process_effective_quota_2m_fold_sum_eq_forall();
        };
        assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by { container_allocator_quota_sum_1g_wf_preserved_for_process_1g_fields(post.ctn_mp, post.thrd_mp, post.allc_1g_mp, pre.prc_mp, post.prc_mp); };
        assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { container_allocator_wf_preserved_for_owner_depth_eq(pre.ctn_mp, post.ctn_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_1g_mp, post.allc_1g_mp); };
        assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); reveal(container_allocator_wf); };
        assert(allocator_free_page_ptrs_wf(post.allc_2m_mp)) by { global_pool_and_cpu_caches_unchanged_implies_allocator_free_page_ptrs_wf_preserved_forall::<ALLOCATOR_SIZE_2M>(); };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); reveal(process_pagetable_wf); };
        assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { lock_op_implies_allocator_2m_free_lists_wf_preserved(*pre, *post); };
    };
    assert(post.process_management_inv()) by {
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved(); };
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_process_fields_except_quota(); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_membership_fields_unchanged_implies_process_thread_wf_preserved_forall(); };
    };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_process_fields_except_quota(); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { process_iommu_root_table_wf_preserved_for_process_fields_except_quota(); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { iommu_tlb_wf_spec_preserved_for_process_fields_except_quota(); };
    reveal(container_allocator_wf);
}

/// The 4K thread-to-process return commit: the running thread loses `return_amount` 4K quota and its process gains it; nothing else changes.
#[verifier::opaque]
pub(super) open spec fn commit_return_thread_quota_4k_eof_transition_framing(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, return_amount: usize) -> bool {
    let old_process = pre.prc_mp.spec_index(prc_ptr);
    let new_process = post.prc_mp.spec_index(prc_ptr);
    let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    &&& *post == (KernelK { prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& new_process.is_init() == old_process.is_init()
    &&& new_process.view_rodata() == old_process.view_rodata()
    &&& new_process.view_ghost() == old_process.view_ghost()
    &&& new_process.locking_thread() == old_process.locking_thread()
    &&& new_process.being_killed() == old_process.being_killed()
    &&& new_process.killer_info() == old_process.killer_info()
    &&& new_process.view() == (Process { quota_4k: new_process.view().quota_4k, ..old_process.view() })
    &&& new_process.view().quota_4k == old_process.view().quota_4k + return_amount
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& new_thread.is_init() == old_thread.is_init()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view() == (Thread { quota_4k: new_thread.view().quota_4k, ..old_thread.view() })
    &&& new_thread.view().quota_4k + return_amount == old_thread.view().quota_4k
}

/// Closes every kernel invariant after the 4K thread-to-process return commit from the entry invariants, the summary,
/// and the permission maps the two borrows guarantee.
pub(super) proof fn commit_return_thread_quota_4k_eof(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, return_amount: usize)
    requires
        pre.inv(),
        commit_return_thread_quota_4k_eof_transition_framing(pre, post, prc_ptr, thrd_ptr, return_amount),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        post.prc_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
    ensures post.inv(),
{
    reveal(commit_return_thread_quota_4k_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        reveal(KernelK::default_pagetable_wf); reveal(process_objects_wf);
        reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(post.memory_management_inv()) by {
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { container_process_page_pagetable_wf_preserved_for_process_fields_except_quota(); };
        assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_process_fields_except_quota(); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(*pre, *post); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
            thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); reveal(process_pagetable_wf); };
        assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
            reveal(container_allocator_quota_sum_4k_wf); reveal(container_process_wf); reveal(container_thread_wf);
            one_member_changed_implies_process_effective_quota_4k_fold_sum_changed_by_forall(prc_ptr, return_amount as int);
            unchanged_members_implies_process_effective_quota_4k_fold_sum_eq_forall();
            one_member_changed_implies_thread_effective_quota_4k_fold_sum_changed_by_forall(thrd_ptr, -(return_amount as int));
            unchanged_members_implies_thread_effective_quota_4k_fold_sum_eq_forall();
            unchanged_thread_pending_4k_implies_per_container_pending_4k_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
            container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, pre.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
            container_allocator_quota_sum_2m_wf_preserved_for_process_2m_fields(post.ctn_mp, post.thrd_mp, post.allc_2m_mp, pre.prc_mp, post.prc_mp);
        };
        assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
            container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, pre.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
            container_allocator_quota_sum_1g_wf_preserved_for_process_1g_fields(post.ctn_mp, post.thrd_mp, post.allc_1g_mp, pre.prc_mp, post.prc_mp);
        };
    };
    assert(post.process_management_inv()) by {
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved(); };
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_process_fields_except_quota(); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by { thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_process_fields_except_quota(); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { process_iommu_root_table_wf_preserved_for_process_fields_except_quota(); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { iommu_tlb_wf_spec_preserved_for_process_fields_except_quota(); };
}

/// The 2M thread-to-process return commit: the running thread loses `return_amount` 2M quota and its process gains it; nothing else changes.
#[verifier::opaque]
pub(super) open spec fn commit_return_thread_quota_2m_eof_transition_framing(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, return_amount: usize) -> bool {
    let old_process = pre.prc_mp.spec_index(prc_ptr);
    let new_process = post.prc_mp.spec_index(prc_ptr);
    let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    &&& *post == (KernelK { prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& new_process.is_init() == old_process.is_init()
    &&& new_process.view_rodata() == old_process.view_rodata()
    &&& new_process.view_ghost() == old_process.view_ghost()
    &&& new_process.locking_thread() == old_process.locking_thread()
    &&& new_process.being_killed() == old_process.being_killed()
    &&& new_process.killer_info() == old_process.killer_info()
    &&& new_process.view() == (Process { quota_2m: new_process.view().quota_2m, ..old_process.view() })
    &&& new_process.view().quota_2m == old_process.view().quota_2m + return_amount
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& new_thread.is_init() == old_thread.is_init()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view() == (Thread { quota_2m: new_thread.view().quota_2m, ..old_thread.view() })
    &&& new_thread.view().quota_2m + return_amount == old_thread.view().quota_2m
}

/// Closes every kernel invariant after the 2M thread-to-process return commit from the entry invariants, the summary,
/// and the permission maps the two borrows guarantee.
pub(super) proof fn commit_return_thread_quota_2m_eof(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, return_amount: usize)
    requires
        pre.inv(),
        commit_return_thread_quota_2m_eof_transition_framing(pre, post, prc_ptr, thrd_ptr, return_amount),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        pre.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING,
        pre.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        post.prc_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
    ensures post.inv(),
{
    reveal(commit_return_thread_quota_2m_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        reveal(KernelK::default_pagetable_wf); reveal(process_objects_wf);
        reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(post.memory_management_inv()) by {
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { container_process_page_pagetable_wf_preserved_for_process_fields_except_quota(); };
        assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_process_fields_except_quota(); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(*pre, *post); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
        assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
            thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
            thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); reveal(process_pagetable_wf); };
        assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
            container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, pre.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
            container_allocator_quota_sum_4k_wf_preserved_for_process_4k_fields(post.ctn_mp, post.thrd_mp, post.allc_4k_mp, pre.prc_mp, post.prc_mp);
        };
        assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
            reveal(container_allocator_quota_sum_2m_wf); reveal(container_process_wf); reveal(container_thread_wf);
            one_member_changed_implies_process_effective_quota_2m_fold_sum_changed_by_forall(prc_ptr, return_amount as int);
            unchanged_members_implies_process_effective_quota_2m_fold_sum_eq_forall();
            one_member_changed_implies_thread_effective_quota_2m_fold_sum_changed_by_forall(thrd_ptr, -(return_amount as int));
            unchanged_members_implies_thread_effective_quota_2m_fold_sum_eq_forall();
            unchanged_thread_pending_2m_implies_per_container_pending_2m_fold_sums_eq_forall(post.ctn_mp, pre.thrd_mp, post.thrd_mp);
        };
        assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
            container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, pre.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
            container_allocator_quota_sum_1g_wf_preserved_for_process_1g_fields(post.ctn_mp, post.thrd_mp, post.allc_1g_mp, pre.prc_mp, post.prc_mp);
        };
    };
    assert(post.process_management_inv()) by {
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved(); };
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_process_fields_except_quota(); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
        assert(thread_dangling_chain_end_wf(post.thrd_mp)) by { thread_dangling_chain_end_wf_from_dangling_chain_fields_unchanged(pre.thrd_mp, post.thrd_mp); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_process_fields_except_quota(); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { process_iommu_root_table_wf_preserved_for_process_fields_except_quota(); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { iommu_tlb_wf_spec_preserved_for_process_fields_except_quota(); };
}
}
