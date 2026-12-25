use vstd::prelude::*;
use crate::*;
use super::*;

verus! {
/// `process_pcid_counter_wf` after the child joins the calling process's PCID cell, which already counted the live parent.
proof fn create_process_sharing_pcid_from_staged_pages_eof_process_pcid_counter_wf(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        !pre.prc_mp.dom().contains(process_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        pre.prc_mp.spec_index(parent_ptr).view().pcid == pcid,
        !pre.prc_mp.spec_index(parent_ptr).view().zombie,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); reveal(container_process_wf); reveal(process_objects_wf); };
}

/// `process_management_inv` after the child joins the calling process's PCID cell: the PCID allocator and every reservation are
/// unchanged, and the cell already counted the live parent.
proof fn create_process_sharing_pcid_from_staged_pages_eof_process_management_inv(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        !pre.prc_mp.dom().contains(process_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().reserved_pcid.view() is None,
        pre.prc_mp.spec_index(parent_ptr).view().pcid == pcid,
        !pre.prc_mp.spec_index(parent_ptr).view().zombie,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.prc_mp.spec_index(process_pg_ptr).inv(),
        post.prc_mp.spec_index(parent_ptr).inv(),
        post.ctn_mp.spec_index(ctn_ptr).inv(),
        post.thrd_mp.spec_index(staging_thrd_ptr).inv(),
        post.pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
        post.subsystems_inv(),
    ensures
        post.process_management_inv(),
{
    hide(Seq::contains); reveal(create_process_from_staged_pages_eof_transition_framing);
    create_process_from_staged_pages_eof_process_tree_invariants(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by {
            container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp);
            reveal(container_endpoint_wf);
            reveal(thread_endpoint_descriptors_wf);
        };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
        assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
        assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
        assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
        process_pcid_counter_wf_process_at(pre.ctn_mp, pre.prc_mp, pre.pcid_counters_mp, parent_ptr);
        let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
        let old_cell = pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
        assert(old_cell.count > 0) by { pcid_counters_objects_wf_at(pre.pcid_counters_mp, pcid_counters_table_ptr); broadcast use vstd::set::lemma_set_contains_len; };
        assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by {
            pcid_free_stack_wf_at(pre.pcid_allc_mp, pre.pcid_counters_mp, pcid_allc_ptr, pcid);
            reveal(pcid_free_stack_wf);
            reveal(pcid_allocator_pcid_counters_wf);
        };
        create_process_sharing_pcid_from_staged_pages_eof_process_pcid_counter_wf(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
            reveal(thread_pcid_counter_reservation_wf); reveal(pcid_allocator_reservations_wf);
            reveal(container_pcid_allocator_wf);
            reveal(pcid_allocator_pcid_counters_wf);
        };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
            thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp);
            reveal(container_thread_wf);
        };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { container_kill_mark_wf_at(pre.ctn_mp, pre.prc_mp, ctn_ptr); reveal(container_kill_mark_wf); reveal(LockedMap::spec_index); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, parent_ptr); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(Seq::contains); reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    };
}

/// Every invariant after `create_process_sharing_pcid_from_staged_pages`; all closures but `process_management_inv` are those of
/// `create_process_from_staged_pages`.
pub(super) proof fn create_process_sharing_pcid_from_staged_pages_eof_inv(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k >= 3,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().reserved_pcid.view() is None,
        pre.prc_mp.spec_index(parent_ptr).view().pcid == pcid,
        !pre.prc_mp.spec_index(parent_ptr).view().zombie,
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().inv(),
        post.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().inv(),
        post.pt_mp.perms_wf(),
        post.pt_mp.spec_index(pagetable_pg_ptr).inv(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(process_pg_ptr).inv(),
        post.prc_mp.spec_index(parent_ptr).inv(),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.spec_index(ctn_ptr).inv(),
        post.thrd_mp.spec_index(staging_thrd_ptr).inv(),
        thread_objects_wf(post.thrd_mp),
        pcid_counters_objects_wf(post.pcid_counters_mp),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
    ensures
        post == (KernelK { pg_arr: post.pg_arr, prc_mp: post.prc_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pcid_counters_mp: post.pcid_counters_mp, ..pre }),
        post.prc_mp.dom() == pre.prc_mp.dom().insert(process_pg_ptr),
        post.prc_mp.spec_index(parent_ptr).view().owned_thrds == pre.prc_mp.spec_index(parent_ptr).view().owned_thrds,
        post.prc_mp.spec_index(parent_ptr).being_killed() == pre.prc_mp.spec_index(parent_ptr).being_killed(),
        !post.prc_mp.spec_index(process_pg_ptr).being_killed(),
        !post.prc_mp.spec_index(process_pg_ptr).view().zombie,
        post.prc_mp.spec_index(process_pg_ptr).view().state.view() is Creating,
        post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().pt_ptr == pagetable_pg_ptr,
        post.prc_mp.spec_index(process_pg_ptr).view().it_ptr == None,
        post.pt_mp.dom() == pre.pt_mp.dom().insert(pagetable_pg_ptr),
        forall|pt: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(pt)]
            pre.pt_mp.dom().contains(pt) ==> post.pt_mp.spec_index(pt) == pre.pt_mp.spec_index(pt),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).is_empty(),
        post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.prc_ptr == process_pg_ptr,
        post.prc_mp.spec_index(process_pg_ptr).view().pt_ptr == pagetable_pg_ptr,
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        post.ctn_mp.spec_index(ctn_ptr).killer_info() == pre.ctn_mp.spec_index(ctn_ptr).killer_info(),
        post.thrd_mp.dom() == pre.thrd_mp.dom(),
        post.thrd_mp.spec_index(staging_thrd_ptr).view() == (Thread {
            quota_4k: (pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k - 3) as usize,
            temp_allc_cache_4k: Ghost(Set::empty()), reserved_pcid: Ghost(None), ..pre.thrd_mp.spec_index(staging_thrd_ptr).view()
        }),
        post.thrd_mp.spec_index(staging_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(staging_thrd_ptr).being_killed(),
        post.pcid_allc_mp.dom() == pre.pcid_allc_mp.dom(),
        post.inv(),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    thread_pcid_counter_reservation_wf_thread_at(pre.ctn_mp, pre.thrd_mp, pre.pcid_allc_mp, pre.pcid_counters_mp, staging_thrd_ptr);
    create_process_from_staged_pages_eof_subsystems_inv(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_memory_management_inv(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_sharing_pcid_from_staged_pages_eof_process_management_inv(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); reveal(cpu_tlb_wf);
    };
    structure_caches_dirty_maps_and_table_structures_unchanged_implies_cpu_structure_cache_wf(pre, post);
}
}
