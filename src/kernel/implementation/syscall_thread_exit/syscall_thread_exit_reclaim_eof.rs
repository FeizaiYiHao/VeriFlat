use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_reclaim_spec::{thread_exit_tables_emptied_eof_transition_framing, thread_exit_detach_process_functions_eof_transition_framing};

verus! {
proof fn thread_exit_tables_emptied_eof_process(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        (KernelK { thrd_mp: post.thrd_mp, ..pre }).inv(),
        thread_exit_tables_emptied_eof_transition_framing(pre, post, prc_ptr, thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(thread_exit_tables_emptied_eof_transition_framing);
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); reveal(container_objects_wf); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_tree_fields_eq(pre.ctn_mp, pre.prc_mp, post.prc_mp); reveal(container_process_tree_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_thread_wf); };
    assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); reveal(process_thread_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
}

/// Marking the write-held, live exiting thread `thrd_ptr` as exited keeps the kernel invariant on the entry state with only the thread map replaced by its final one.
proof fn thread_exit_mark_exited_eof(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        pre.inv(),
        thread_exit_tables_emptied_eof_transition_framing(pre, post, prc_ptr, thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        !thread_is_dangling(pre.thrd_mp.spec_index(thrd_ptr)),
    ensures (KernelK { thrd_mp: post.thrd_mp, ..pre }).inv(),
{
    reveal(thread_exit_tables_emptied_eof_transition_framing);
    let mid = KernelK { thrd_mp: post.thrd_mp, ..pre };
    assert(thread_objects_wf(mid.thrd_mp)) by {
        reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
        reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
    };
    assert(thread_invariant_fields_unchanged(pre.thrd_mp, mid.thrd_mp)) by { reveal(thread_invariant_fields_unchanged); };
    assert(mid.memory_management_inv()) by { memory_management_inv_preserved_for_thread_invariant_fields(pre, mid); };
    assert(process_thread_wf(mid.prc_mp, mid.thrd_mp)) by {
        thread_invariant_fields_unchanged_implies_process_management_fields(pre.thrd_mp, mid.thrd_mp);
        process_thread_wf_preserved_for_thread_process_management_fields(mid.prc_mp, pre.thrd_mp, mid.thrd_mp);
    };
    assert(process_emptied_threads_wf(mid.prc_mp, mid.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(mid.process_management_inv()) by { process_management_inv_preserved_for_thread_invariant_fields(pre, mid); };
}

/// Marking the write-held exiting thread `thrd_ptr` as exited and its write-held process `prc_ptr`, whose tables map nothing,
/// whose page table holds no PCI function, and whose only thread is `thrd_ptr`, as having emptied its tables keeps the kernel
/// invariant.
pub(super) proof fn thread_exit_tables_emptied_eof(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot,
)
    requires
        pre.inv(),
        thread_exit_tables_emptied_eof_transition_framing(pre, post, prc_ptr, thrd_ptr),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1,
        pre.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        !thread_is_dangling(pre.thrd_mp.spec_index(thrd_ptr)),
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).no_user_l4_entry_resolves(),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i) is None,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr is Some ==> pre.it_mp.spec_index(pre.prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0).view().mapping_4k().dom() =~= Set::<VAddr>::empty(),
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
    ensures post.inv(),
{
    thread_exit_mark_exited_eof(pre, post, prc_ptr, thrd_ptr);
    reveal(thread_exit_tables_emptied_eof_transition_framing);
    let mid = KernelK { thrd_mp: post.thrd_mp, ..pre };
    process_objects_wf_at(pre.prc_mp, prc_ptr);
    assert(post.subsystems_inv()) by { reveal(process_objects_wf); };
    assert(post.memory_management_inv()) by {
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
        assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(mid, post); };
        assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_match_preserved_for_process_fields_eq(mid.prc_mp, post.prc_mp, post.pt_mp); };
        assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
            process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, prc_ptr); pre.default_pagetable_wf_at(pagetable); reveal(process_emptied_tables_wf);
        };
        assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
        container_allocator_quota_sum_4k_wf_preserved_for_process_4k_fields(post.ctn_mp, post.thrd_mp, post.allc_4k_mp, mid.prc_mp, post.prc_mp);
        container_allocator_quota_sum_2m_wf_preserved_for_process_2m_fields(post.ctn_mp, post.thrd_mp, post.allc_2m_mp, mid.prc_mp, post.prc_mp);
        container_allocator_quota_sum_1g_wf_preserved_for_process_1g_fields(post.ctn_mp, post.thrd_mp, post.allc_1g_mp, mid.prc_mp, post.prc_mp);
    };
    thread_exit_tables_emptied_eof_process(pre, post, prc_ptr, thrd_ptr);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { reveal(cpu_dirty_map_process_pcid_match); };
}

/// Detaching the IOMMU table `iommu_table` keeps the memory invariants: the table keeps its mappings, pages, and owner.
proof fn thread_exit_detach_process_functions_eof_memory(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, iommu_table: RwLockPageTableRoot)
    requires
        pre.inv(),
        thread_exit_detach_process_functions_eof_transition_framing(pre, post, pagetable, iommu_table),
        pre.it_mp.dom().contains(iommu_table),
    ensures post.memory_management_inv(),
{
    reveal(LockedMap::lock_id_by_key);
    assert({
        &&& post == (KernelK { irt: post.irt, iommu_tlb: post.iommu_tlb, it_mp: post.it_mp, ..pre })
        &&& post.it_mp.unchanged_except(&pre.it_mp, iommu_table)
        &&& post.it_mp.lock_id_by_key(iommu_table) == pre.it_mp.lock_id_by_key(iommu_table)
        &&& post.it_mp.spec_index(iommu_table).locking_thread() == pre.it_mp.spec_index(iommu_table).locking_thread()
        &&& post.it_mp.spec_index(iommu_table).being_killed() == pre.it_mp.spec_index(iommu_table).being_killed()
        &&& post.it_mp.spec_index(iommu_table).view() == (IommuTable { did: None, ..pre.it_mp.spec_index(iommu_table).view() })
        &&& post.it_mp.spec_index(iommu_table).view().mapping_4k() == pre.it_mp.spec_index(iommu_table).view().mapping_4k()
        &&& post.it_mp.spec_index(iommu_table).view().page_closure() == pre.it_mp.spec_index(iommu_table).view().page_closure()
        &&& post.it_mp.spec_index(iommu_table).view().prc_ptr == pre.it_mp.spec_index(iommu_table).view().prc_ptr
        &&& post.pci_bars.view() == pre.pci_bars.view()
    }) by { reveal(thread_exit_detach_process_functions_eof_transition_framing); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { reveal(iommu_table_pages_wf); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
    thread_exit_detach_process_functions_eof_process_tables(pre, post, pagetable, iommu_table);
}

/// Detaching the IOMMU table `iommu_table` keeps the emptied tables of every process and the owner of every page of its tables.
proof fn thread_exit_detach_process_functions_eof_process_tables(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, iommu_table: RwLockPageTableRoot)
    requires
        pre.inv(),
        thread_exit_detach_process_functions_eof_transition_framing(pre, post, pagetable, iommu_table),
        pre.it_mp.dom().contains(iommu_table),
    ensures
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
{
    reveal(thread_exit_detach_process_functions_eof_transition_framing);
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { reveal(process_object_pages_owner_wf); reveal(iommu_table_pages_wf); };
}

/// Detaching the IOMMU table `iommu_table` of the exiting process `prc_ptr` from every function of the PCI function array
/// of its page table `pagetable` keeps every invariant: only those slots lose their root and DID, the table drops its DID,
/// and that DID loses its B/D/F `pci_bdf_of_did(did)`, a function of the array, together with its IOTLB domain and cached contexts.
pub(super) proof fn thread_exit_detach_process_functions_eof(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, pagetable: RwLockPageTableRoot, iommu_table: RwLockPageTableRoot)
    requires
        pre.inv(),
        thread_exit_detach_process_functions_eof_transition_framing(pre, post, pagetable, iommu_table),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
        pre.it_mp.dom().contains(iommu_table),
        post.irt.inv(),
        post.iommu_tlb.inv(),
        iommu_table_objects_wf(post.it_mp),
    ensures
        post.inv(),
        pre.it_mp.spec_index(iommu_table).view().leaves_present() ==> post.it_mp.spec_index(iommu_table).view().leaves_present(),
{
    thread_exit_detach_process_functions_eof_memory(pre, post, pagetable, iommu_table);
    reveal(thread_exit_detach_process_functions_eof_transition_framing);
    // A function of the array is owned by the process; a function attached to its table is owned by it, hence in the array.
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by {
        reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); reveal(pci_function_ownership_wf); reveal(process_pagetable_wf);
    };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    // The DID's B/D/F `pci_bdf_of_did(did)` is a function of the array, so no cached context entry keeps it.
    if let Some(did) = pre.it_mp.spec_index(iommu_table).view().did {
        assert(post.iommu_tlb.context_cache() =~= Map::new(post.iommu_tlb.context_cache().dom().filter(|bdf: PciBdf| post.iommu_tlb.context_cache()[bdf].1 != did), |bdf: PciBdf| post.iommu_tlb.context_cache()[bdf]))
            by { broadcast use IommuRootTable::wf_context_entry_at; reveal(process_iommu_root_table_wf); reveal(pci_function_ownership_wf); reveal(process_iommu_table_wf); };
    }
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by {
        broadcast use IommuRootTable::wf_context_entry_at;
        reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); reveal(IommuTLB::inv); reveal(pci_function_ownership_wf); reveal(process_pagetable_wf);
    };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by {
        broadcast use IommuRootTable::wf_context_entry_at;
        reveal(iommu_structure_cache_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf);
    };
    assert(pending_dma_covered_by_iotlb(post.iommu_tlb)) by { reveal(pending_dma_covered_by_iotlb); };
    assert(post.inv()) by { reveal(default_pagetable_wf); };
}
} // verus!
