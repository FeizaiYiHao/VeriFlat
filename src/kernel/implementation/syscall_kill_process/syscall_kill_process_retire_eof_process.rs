use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_spec::*;

verus! {
/// Retiring the empty zombie `target` keeps the container tree and the container, endpoint, scheduler, cpu-set,
/// offline-flag, PCID-allocator, and thread relations.
pub(crate) proof fn kill_retire_eof_container_relations(
    pre: KernelK, post: KernelK, cpu_id: CpuId, target: RwLockProcessPtr, parent: Option<RwLockProcessPtr>, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        pre.inv(),
        kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr),
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        pre.prc_mp.spec_index(target).view_rodata().view().parent == parent,
        pre.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        parent is Some ==> {
            let parent_ptr = parent->Some_0;
            &&& pre.prc_mp.dom().contains(parent_ptr)
            &&& parent_ptr != target
            &&& pre.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr)
            &&& pre.prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr())
            &&& pre.prc_mp.spec_index(parent_ptr).view().children.map().spec_index(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()) == target
        },
        pre.ctn_mp.dom().contains(ctn_ptr),
    ensures
        container_tree_wf(post.rt_ctn, post.ctn_mp),
        container_endpoint_wf(post.ctn_mp, post.edp_mp),
        thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp),
        thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp),
        thread_caller_callee_wf(post.thrd_mp),
        thread_dangling_chain_end_wf(post.thrd_mp),
        thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp),
        thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp),
        container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp),
        container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp),
        thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp),
        container_thread_wf(post.ctn_mp, post.thrd_mp),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
{
    reveal(kill_retire_eof_transition_framing);
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp); };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); reveal(container_thread_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
}

/// Retiring the empty zombie `target` keeps the container-cpu relation and the process PCID, cpu, thread, kill-mark,
/// lock-state, and emptied-thread invariants.
pub(crate) proof fn kill_retire_eof_process_relations(
    pre: KernelK, post: KernelK, lctx: LocalContext, cpu_id: CpuId, target: RwLockProcessPtr, parent: Option<RwLockProcessPtr>, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        pre.inv(),
        kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr),
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        pre.prc_mp.spec_index(target).view_rodata().view().parent == parent,
        pre.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        parent is Some ==> {
            let parent_ptr = parent->Some_0;
            &&& pre.prc_mp.dom().contains(parent_ptr)
            &&& parent_ptr != target
            &&& pre.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr)
            &&& pre.prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr())
            &&& pre.prc_mp.spec_index(parent_ptr).view().children.map().spec_index(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()) == target
        },
        pre.pt_mp.dom().contains(pre.prc_mp.spec_index(target).view().pt_ptr),
        pre.pt_mp.spec_index(pre.prc_mp.spec_index(target).view().pt_ptr).locking_thread() is Write,
        kill_retire_tables_emptied(pre, target),
        pre.prc_mp.spec_index(target).view().it_ptr is Some ==> pre.it_mp.dom().contains(pre.prc_mp.spec_index(target).view().it_ptr->Some_0) && pre.it_mp.spec_index(pre.prc_mp.spec_index(target).view().it_ptr->Some_0).locking_thread() is Write,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        forall|d: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(d)] lctx.process_lock_map().dom().contains(d) && pre.prc_mp.spec_index(d).killer_info() is Some
            ==> pre.prc_mp.spec_index(d).killer_info()->Some_0.prc_ptr != target && pre.prc_mp.spec_index(d).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        forall|c: RwLockContainerPtr| #![trigger lctx.container_lock_map().dom().contains(c)] lctx.container_lock_map().dom().contains(c) && pre.ctn_mp.spec_index(c).killer_info() is Some ==> pre.ctn_mp.spec_index(c).killer_info()->Some_0.prc_ptr != target,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(lctx.thread_id()) ==> !pre.thrd_mp.spec_index(u).being_killed(),
    ensures
        container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr),
        process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp),
        process_cpu_wf(post.prc_mp, post.cpu_arr),
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_kill_mark_wf(post.ctn_mp, post.prc_mp),
        container_kill_mark_wf(post.ctn_mp, post.prc_mp),
        cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp),
        process_state_lock_wf(post.prc_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
{
    reveal(kill_retire_eof_transition_framing);
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_set_wf); reveal(cpu_set_objects_wf); reveal(container_cpu_wf); reveal(process_cpu_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); reveal(container_pcid_allocator_wf); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { pre.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), target); reveal(process_thread_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); reveal(LockedMap::typed_lock_map_aligned); reveal(container_process_wf); reveal(container_process_tree_wf); reveal(process_children_parent_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); reveal(LockedMap::typed_lock_map_aligned); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); reveal(container_kill_mark_wf); reveal(LockedMap::typed_lock_map_aligned); };
    assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
}

/// Retiring the empty zombie `target` keeps the IOMMU root-table, PCI-function ownership, IOTLB, and IOMMU-table lock
/// invariants.
pub(crate) proof fn kill_retire_eof_iommu(
    pre: KernelK, post: KernelK, cpu_id: CpuId, target: RwLockProcessPtr, parent: Option<RwLockProcessPtr>, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        pre.inv(),
        kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr),
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        pre.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        pre.pt_mp.dom().contains(pre.prc_mp.spec_index(target).view().pt_ptr),
        pre.pt_mp.spec_index(pre.prc_mp.spec_index(target).view().pt_ptr).locking_thread() is Write,
        kill_retire_tables_emptied(pre, target),
        pre.prc_mp.spec_index(target).view().it_ptr is Some ==> pre.it_mp.dom().contains(pre.prc_mp.spec_index(target).view().it_ptr->Some_0) && pre.it_mp.spec_index(pre.prc_mp.spec_index(target).view().it_ptr->Some_0).locking_thread() is Write,
        pre.ctn_mp.dom().contains(ctn_ptr),
    ensures
        process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
        iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp),
        iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp),
        pending_dma_covered_by_iotlb(post.iommu_tlb),
{
    reveal(kill_retire_eof_transition_framing);
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by {
        reveal(pci_function_ownership_wf); reveal(process_pagetable_wf); process_objects_wf_at(pre.prc_mp, target);
        process_emptied_tables_wf_at(pre.prc_mp, pre.pt_mp, pre.pt_lower.view(), pre.it_mp, pre.pg_arr, target);
    };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
}

/// A CPU/PCID association that the TLB, structure-cache and dirty-map invariants constrain belongs to neither the retired
/// target nor its page table: a current PCID belongs to a running process, which is no zombie, and a live TLB or
/// structure-cache entry for the target's page table would need a user root that resolves or a stale CPU, and the
/// zombie's table has neither.
broadcast proof fn kill_retire_eof_tlb_entry(
    pre: KernelK, post: KernelK, cpu_id: CpuId, target: RwLockProcessPtr, parent: Option<RwLockProcessPtr>, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, c: CpuId, p: Pcid,
)
    requires
        cpu_array_wf(pre.cpu_arr, pre.dflt_pt.view()),
        process_cpu_wf(pre.prc_mp, pre.cpu_arr),
        process_objects_wf(pre.prc_mp),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_emptied_tables_wf(pre.prc_mp, pre.pt_mp, pre.pt_lower.view(), pre.it_mp, pre.pg_arr),
        cpu_dirty_map_process_pcid_match(pre.prc_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb),
        cpu_dirty_map_covers_nonempty_caches(pre.cpu_arr, pre.cpu_tlb),
        cpu_tlb_wf(pre.cpu_tlb, pre.pt_mp, pre.pt_lower.view(), pre.cpu_arr, pre.pcid_needflush),
        cpu_structure_cache_wf(pre.cpu_tlb, pre.pt_mp, pre.pt_lower.view(), pre.cpu_arr, pre.pcid_needflush),
        kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr),
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        pre.pt_mp.dom().contains(pre.prc_mp.spec_index(target).view().pt_ptr),
        pre.pt_mp.spec_index(pre.prc_mp.spec_index(target).view().pt_ptr).locking_thread() is Write,
        kill_retire_tables_emptied(pre, target),
        index_valid(NUM_CPUS, c),
        pcid_valid(p),
        p != KERNEL_DEFAULT_PCID,
    ensures
        #![trigger kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr), post.cpu_tlb.spec_index((c, p))]
        #![trigger kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr), post.cpu_tlb.structure_cache((c, p))]
        #![trigger kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr), post.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(p)]
        ({
            let tlb = post.cpu_tlb.spec_index((c, p));
            let cache = post.cpu_tlb.structure_cache((c, p));
            let cpu = post.cpu_arr.spec_index(c).view().view();
            let dirty = cpu.tlb_dirty_map().spec_index(p);
            let pagetable = pre.prc_mp.spec_index(target).view().pt_ptr;
            let needflush = post.pcid_needflush.spec_index(c, p).view().needflush;
            &&& (!tlb.is_empty() || !cache.is_empty()) && (!needflush || cpu.view().current_pcid == p) ==> dirty is Some && dirty.unwrap().pt_ptr != pagetable
            &&& dirty is Some && ((!needflush && (!tlb.is_empty() || !cache.is_empty())) || cpu.view().current_pcid == p) ==> dirty.unwrap().prc_ptr != target && dirty.unwrap().pt_ptr != pagetable
        }),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(kill_retire_eof_transition_framing);
    let tlb = pre.cpu_tlb.spec_index((c, p));
    let cache = pre.cpu_tlb.structure_cache((c, p));
    let cpu = pre.cpu_arr.spec_index(c).view().view();
    let dirty = cpu.tlb_dirty_map().spec_index(p);
    let pagetable = pre.prc_mp.spec_index(target).view().pt_ptr;
    if cpu.view().current_pcid == p {
        cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), c); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, c);
        process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, target); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, cpu.view().current_prc.unwrap());
    } else if (!tlb.is_empty() || !cache.is_empty()) && !pre.pcid_needflush.spec_index(c, p).view().needflush {
        process_objects_wf_at(pre.prc_mp, target); process_emptied_tables_wf_at(pre.prc_mp, pre.pt_mp, pre.pt_lower.view(), pre.it_mp, pre.pg_arr, target);
        assert(dirty is Some) by { reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
        assert(dirty.unwrap().pt_ptr == pagetable
            ==> tlb.tlb_4k().dom() =~= Set::<VAddr>::empty() && tlb.tlb_2m().dom() =~= Set::<VAddr>::empty() && tlb.tlb_1g().dom() =~= Set::<VAddr>::empty()) by {
            reveal(cpu_tlb_wf); broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
        };
        assert(dirty.unwrap().pt_ptr == pagetable ==> cache.l4_entries.dom() =~= Set::<L4Index>::empty() && cache.l3_entries.dom() =~= Set::<(L4Index, L3Index)>::empty() && cache.l2_entries.dom() =~= Set::<(L4Index, L3Index, L2Index)>::empty()) by { reveal(cpu_structure_cache_wf); };
        assert(dirty.unwrap().prc_ptr != target) by { reveal(cpu_dirty_map_process_pcid_match); };
    }
}

/// Retiring the empty zombie `target` keeps the cpu dirty-map, TLB and structure-cache invariants.
pub(crate) proof fn kill_retire_eof_tlb(
    pre: KernelK, post: KernelK, cpu_id: CpuId, target: RwLockProcessPtr, parent: Option<RwLockProcessPtr>, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        pre.inv(),
        kill_retire_eof_transition_framing(pre, post, cpu_id, target, parent, ctn_ptr, allc_ptr),
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        pre.pt_mp.dom().contains(pre.prc_mp.spec_index(target).view().pt_ptr),
        pre.pt_mp.spec_index(pre.prc_mp.spec_index(target).view().pt_ptr).locking_thread() is Write,
        kill_retire_tables_emptied(pre, target),
    ensures
        cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush),
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(kill_retire_eof_transition_framing);
    assert(cpu_dirty_map_process_in_cpu_container(post.ctn_mp, post.cpu_set_mp, post.cpu_arr, post.pcid_needflush, post.cpu_tlb)) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf); broadcast use kill_retire_eof_tlb_entry; };
    assert(cpu_dirty_map_process_pcid_match(post.prc_mp, post.cpu_arr, post.pcid_needflush, post.cpu_tlb)) by { reveal(cpu_dirty_map_process_pcid_match); broadcast use kill_retire_eof_tlb_entry; };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_tlb_wf); broadcast use kill_retire_eof_tlb_entry; };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); broadcast use kill_retire_eof_tlb_entry; };
}
} // verus!
