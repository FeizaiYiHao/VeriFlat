use vstd::prelude::*;
use crate::*;
use crate::kernel::*;

verus! {
/// Process invariant fields other than the lifecycle state, which the lock-sensitive leaves read with the lock state.
pub open spec fn process_invariant_fields_unchanged(pre: ProcessLockedMap, post: ProcessLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|p_ptr: RwLockProcessPtr|
        #![trigger pre.spec_index(p_ptr)]
        #![trigger post.spec_index(p_ptr)]
        pre.dom().contains(p_ptr) ==> {
            &&& post.spec_index(p_ptr).view() == (Process { state: post.spec_index(p_ptr).view().state, ..pre.spec_index(p_ptr).view() })
            &&& post.spec_index(p_ptr).view_rodata() == pre.spec_index(p_ptr).view_rodata()
            &&& post.spec_index(p_ptr).view_ghost() == pre.spec_index(p_ptr).view_ghost()
        }
}

pub proof fn process_lock_op_implies_process_invariant_fields_unchanged(pre: ProcessLockedMap, post: ProcessLockedMap, changed: RwLockProcessPtr)
    requires
        post.unchanged_except(&pre, changed),
        post.spec_index(changed).view() == (Process { state: post.spec_index(changed).view().state, ..pre.spec_index(changed).view() }),
        post.spec_index(changed).view_rodata() == pre.spec_index(changed).view_rodata(),
        post.spec_index(changed).view_ghost() == pre.spec_index(changed).view_ghost(),
    ensures
        process_invariant_fields_unchanged(pre, post),
{
}

pub proof fn memory_management_inv_preserved_for_process_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.memory_management_inv(),
        container_process_wf(pre.ctn_mp, pre.prc_mp),
        process_invariant_fields_unchanged(pre.prc_mp, post.prc_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp),
        post.pt_mp == pre.pt_mp,
        post.pt_lower == pre.pt_lower,
        post.it_mp == pre.it_mp,
        post.pg_arr == pre.pg_arr,
        post.ctn_mp == pre.ctn_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.pcid_counters_mp == pre.pcid_counters_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.thrd_mp == pre.thrd_mp,
        post.edp_mp == pre.edp_mp,
        post.allc_4k_mp == pre.allc_4k_mp,
        post.allc_2m_mp == pre.allc_2m_mp,
        post.allc_1g_mp == pre.allc_1g_mp,
        post.pci_bars.view() == pre.pci_bars.view(),
    ensures
        post.memory_management_inv(),
{
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { container_process_page_pagetable_wf_preserved_for_process_fields_except_quota(); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { container_process_page_iommu_table_wf_preserved_for_process_fields_except_quota(); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
        reveal(container_allocator_quota_sum_4k_wf);
        reveal(container_process_wf);
        unchanged_members_implies_process_effective_quota_4k_fold_sum_eq_forall();
    };
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by { container_allocator_quota_sum_2m_wf_preserved_for_process_2m_fields(post.ctn_mp, post.thrd_mp, post.allc_2m_mp, pre.prc_mp, post.prc_mp); };
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by { container_allocator_quota_sum_1g_wf_preserved_for_process_1g_fields(post.ctn_mp, post.thrd_mp, post.allc_1g_mp, pre.prc_mp, post.prc_mp); };
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
}

pub proof fn process_management_inv_preserved_for_process_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.process_management_inv(),
        container_objects_wf(pre.ctn_mp),
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        process_state_lock_wf(post.prc_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        process_invariant_fields_unchanged(pre.prc_mp, post.prc_mp),
        post.cpu_arr == pre.cpu_arr,
        post.ctn_mp == pre.ctn_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.pcid_counters_mp == pre.pcid_counters_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.thrd_mp == pre.thrd_mp,
        post.edp_mp == pre.edp_mp,
        post.rt_ctn == pre.rt_ctn,
        post.cpu_offline_mp == pre.cpu_offline_mp,
    ensures
        post.process_management_inv(),
{
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved(); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_process_fields_except_quota(); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
}
}
