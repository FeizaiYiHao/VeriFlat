use vstd::prelude::*;
use crate::*;
use crate::kernel::*;

verus! {
/// Container invariant fields other than the empty-process write-lock guard.
pub open spec fn container_invariant_fields_unchanged(pre: ContainerLockedMap, post: ContainerLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|c_ptr: RwLockContainerPtr|
        #![trigger pre.spec_index(c_ptr)]
        #![trigger post.spec_index(c_ptr)]
        pre.dom().contains(c_ptr) ==> {
            &&& post.spec_index(c_ptr).view() == pre.spec_index(c_ptr).view()
            &&& post.spec_index(c_ptr).view().owned_pages.view() == pre.spec_index(c_ptr).view().owned_pages.view()
            &&& post.spec_index(c_ptr).view_rodata() == pre.spec_index(c_ptr).view_rodata()
            &&& post.spec_index(c_ptr).view_ghost() == pre.spec_index(c_ptr).view_ghost()
        }
}

/// Turn the pointwise postcondition of a container lock operation into the
/// projection used by invariant framing.
pub proof fn container_lock_op_implies_container_invariant_fields_unchanged(pre: ContainerLockedMap, post: ContainerLockedMap, changed: RwLockContainerPtr)
    requires
        post.unchanged_except(&pre, changed),
        post.spec_index(changed).view() == pre.spec_index(changed).view(),
        post.spec_index(changed).view_rodata() == pre.spec_index(changed).view_rodata(),
        post.spec_index(changed).view_ghost() == pre.spec_index(changed).view_ghost(),
    ensures
        container_invariant_fields_unchanged(pre, post),
{
}

pub proof fn memory_management_inv_preserved_for_container_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.memory_management_inv(),
        container_process_wf(pre.ctn_mp, pre.prc_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp),
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
        post.pt_mp == pre.pt_mp,
        post.pt_lower == pre.pt_lower,
        post.it_mp == pre.it_mp,
        post.pg_arr == pre.pg_arr,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.pcid_cnt_mp == pre.pcid_cnt_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.prc_mp == pre.prc_mp,
        post.thrd_mp == pre.thrd_mp,
        post.ep_mp == pre.ep_mp,
        post.allc_4k_mp == pre.allc_4k_mp,
        post.allc_2m_mp == pre.allc_2m_mp,
        post.allc_1g_mp == pre.allc_1g_mp,
        post.pci_bars.view() == pre.pci_bars.view(),
    ensures
        post.memory_management_inv(),
{
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { reveal(container_owned_pages_wf); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { container_invariant_fields_unchanged_implies_page_iommu_table_wf_preserved_forall(); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { reveal(container_pages_wf); };
    assert(container_process_allocator_quota_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        reveal(container_process_allocator_quota_4k_wf);
        reveal(container_process_allocator_quota_2m_wf);
        reveal(container_process_allocator_quota_1g_wf);
    };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_allocator_wf); };
}

pub proof fn process_management_inv_preserved_for_container_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.process_management_inv(),
        container_process_wf(post.ctn_mp, post.prc_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp),
        post.cpu_arr == pre.cpu_arr,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.pcid_cnt_mp == pre.pcid_cnt_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.prc_mp == pre.prc_mp,
        post.thrd_mp == pre.thrd_mp,
        post.ep_mp == pre.ep_mp,
        post.rt_ctn == pre.rt_ctn,
        post.cpu_offline_mp == pre.cpu_offline_mp,
    ensures
        post.process_management_inv(),
{
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { container_pcid_allocator_wf_preserved_for_container_fields(); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_cnt_mp)) by { container_invariant_fields_unchanged_implies_process_pcid_counter_wf_preserved_forall(); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_cnt_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert({
        &&& pre.ctn_mp.dom().contains(pre.rt_ctn)
        &&& post.ctn_mp.dom().contains(post.rt_ctn)
        &&& pre.ctn_mp.spec_index(pre.rt_ctn).view_ghost().owned_processes.view().contains(pre.ctn_mp.spec_index(pre.rt_ctn).view().root_process)
        &&& post.ctn_mp.spec_index(post.rt_ctn).view_ghost().owned_processes.view().contains(post.ctn_mp.spec_index(post.rt_ctn).view().root_process)
    }) by { reveal(container_root_wf); };
    assert(per_container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(per_container_process_tree_wf); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by { reveal(container_endpoint_wf); reveal(thread_endpoint_ref_counter_wf); reveal(container_thread_endpoint_wf); };
    assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_thread_wf); reveal(container_thread_scheduler_wf); };
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.ep_mp, post.ep_mp); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { reveal(container_scheduler_wf); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
}

pub proof fn cpu_dirty_map_wf_preserved_for_container_invariant_fields(pre: KernelK, post: KernelK)
    requires
        cpu_dirty_map_wf(pre.ctn_mp, pre.cpu_set_mp, pre.prc_mp, pre.cpu_arr, pre.cpu_tlb, pre.pt_mp, pre.pcid_needflush),
        container_cpu_wf(pre.ctn_mp, pre.cpu_set_mp, pre.cpu_arr),
        container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp),
        post.pt_mp == pre.pt_mp,
        post.cpu_arr == pre.cpu_arr,
        post.pcid_needflush == pre.pcid_needflush,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.prc_mp == pre.prc_mp,
        post.cpu_tlb == pre.cpu_tlb,
    ensures
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pt_mp, post.pcid_needflush),
{ reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf); }
}
