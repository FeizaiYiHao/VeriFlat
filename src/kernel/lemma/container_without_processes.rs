// Module group: `container_without_processes`, `cached_translation_target`, `pending_writes_target`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;

// ---- container_without_processes.rs ----
verus! {
/// A live thread `t_ptr`, or one a killer holds, lies in a process its container owns.
proof fn container_thread_own_process_at(k: KernelK, t_ptr: RwLockThreadPtr)
    requires
        k.inv(),
        k.thrd_mp.dom().contains(t_ptr),
        !thread_is_dangling(k.thrd_mp.spec_index(t_ptr)) || k.thrd_mp.spec_index(t_ptr).being_killed(),
    ensures
        k.ctn_mp.spec_index(k.thrd_mp.spec_index(t_ptr).view().owning_ctn).view_ghost().owned_prcs.view().contains(k.thrd_mp.spec_index(t_ptr).view().owning_prc),
{
    let p_ptr = k.thrd_mp.spec_index(t_ptr).view().owning_prc;
    if thread_is_dangling(k.thrd_mp.spec_index(t_ptr)) {
        process_thread_wf_killed_thread_at(k.prc_mp, k.thrd_mp, t_ptr);
    } else {
        process_thread_wf_thread_at(k.prc_mp, k.thrd_mp, t_ptr);
        process_thread_wf_process_at(k.prc_mp, k.thrd_mp, p_ptr, t_ptr);
    }
    container_process_wf_process_at(k.ctn_mp, k.prc_mp, p_ptr);
}

/// Thread `t_ptr` of container `c_ptr` lies in a process `c_ptr` owns, or, when it is dangling and no killer holds it, its callee
/// does.
proof fn container_thread_anchor_process_at(k: KernelK, c_ptr: RwLockContainerPtr, t_ptr: RwLockThreadPtr)
    requires
        k.inv(),
        k.ctn_mp.dom().contains(c_ptr),
        k.ctn_mp.spec_index(c_ptr).view_ghost().owned_thrds.view().contains(t_ptr),
    ensures
        ({
            let thread = k.thrd_mp.spec_index(t_ptr);
            let anchor = if thread_is_dangling(thread) && !thread.being_killed() { thread.view().callee.unwrap() } else { t_ptr };
            k.ctn_mp.spec_index(c_ptr).view_ghost().owned_prcs.view().contains(k.thrd_mp.spec_index(anchor).view().owning_prc)
        }),
{
    container_thread_wf_owned_thread_at(k.ctn_mp, k.thrd_mp, c_ptr, t_ptr);
    if thread_is_dangling(k.thrd_mp.spec_index(t_ptr)) && !k.thrd_mp.spec_index(t_ptr).being_killed() {
        assert(k.thrd_mp.spec_index(t_ptr).view().state is DANGLING) by { reveal(process_thread_wf); };
        thread_objects_wf_at(k.thrd_mp, t_ptr); thread_caller_callee_wf_at(k.thrd_mp, t_ptr);
        thread_objects_wf_at(k.thrd_mp, k.thrd_mp.spec_index(t_ptr).view().callee.unwrap());
        container_thread_own_process_at(k, k.thrd_mp.spec_index(t_ptr).view().callee.unwrap());
    } else {
        container_thread_own_process_at(k, t_ptr);
    }
}

/// Every indirect thread `t_ptr` of container `c_ptr` lives in a container below one of `c_ptr`'s children.
proof fn container_indirect_thread_child_at(k: KernelK, c_ptr: RwLockContainerPtr, t_ptr: RwLockThreadPtr)
    requires
        k.inv(),
        k.ctn_mp.dom().contains(c_ptr),
        k.ctn_mp.spec_index(c_ptr).view_ghost().owned_indirect_thrds.view().contains(t_ptr),
    ensures
        0 < k.ctn_mp.spec_index(c_ptr).view().children.view().len(),
{
    container_thread_wf_indirect_thread_at(k.ctn_mp, k.thrd_mp, c_ptr, t_ptr);
    container_thread_wf_uppertree_at(k.ctn_mp, k.thrd_mp, t_ptr);
    let owner = k.thrd_mp.spec_index(t_ptr).view().owning_ctn;
    let uppers = k.ctn_mp.spec_index(owner).view().uppertree_seq.view();
    let depth = k.ctn_mp.spec_index(c_ptr).view_rodata().view().depth;
    container_uppertree_seq_wf_at(k.rt_ctn, k.ctn_mp, owner, c_ptr); container_uppertree_seq_wf_index_of_at(k.rt_ctn, k.ctn_mp, owner, c_ptr);
    container_objects_wf_at(k.ctn_mp, owner);
    container_objects_wf_at(k.ctn_mp, c_ptr);
    let child = if depth + 1 == uppers.len() { owner } else { uppers[depth + 1] };
    if depth + 1 < uppers.len() {
        container_uppertree_seq_wf_at(k.rt_ctn, k.ctn_mp, owner, child); container_uppertree_seq_wf_index_of_at(k.rt_ctn, k.ctn_mp, owner, child);
        container_objects_wf_at(k.ctn_mp, child);
    }
    container_root_wf_at(k.rt_ctn, k.ctn_mp, child);
    container_uppertree_seq_parent_wf_at(k.rt_ctn, k.ctn_mp, child);
    container_children_parent_wf_parent_at(k.rt_ctn, k.ctn_mp, child);
}

/// A container without children and processes owns no threads, directly or below it, and its scheduler queues no thread.
pub proof fn container_without_children_and_processes_owns_no_threads(k: KernelK, c: RwLockContainerPtr)
    requires
        k.inv(),
        k.ctn_mp.dom().contains(c),
        k.ctn_mp.spec_index(c).view().children.view().len() == 0,
        k.ctn_mp.spec_index(c).view_ghost().owned_prcs.view().is_empty(),
    ensures
        k.ctn_mp.spec_index(c).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        k.ctn_mp.spec_index(c).view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        forall|i: CpuId| #![trigger k.sched_mp.spec_index(k.ctn_mp.spec_index(c).view_rodata().view().sched_ptr).shards.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> k.sched_mp.spec_index(k.ctn_mp.spec_index(c).view_rodata().view().sched_ptr).shards.spec_index(i).view().view().queue.view().len() == 0,
{
    let container = k.ctn_mp.spec_index(c);
    assert forall|t: RwLockThreadPtr| !container.view_ghost().owned_thrds.view().contains(t) by {
        if container.view_ghost().owned_thrds.view().contains(t) {
            container_thread_anchor_process_at(k, c, t);
        }
    };
    assert(container.view_ghost().owned_thrds.view() =~= Set::<RwLockThreadPtr>::empty());
    assert forall|t: RwLockThreadPtr| !container.view_ghost().owned_indirect_thrds.view().contains(t) by {
        if container.view_ghost().owned_indirect_thrds.view().contains(t) {
            container_indirect_thread_child_at(k, c, t);
        }
    };
    assert(container.view_ghost().owned_indirect_thrds.view() =~= Set::<RwLockThreadPtr>::empty());
    let s_ptr = container.view_rodata().view().sched_ptr;
    container_scheduler_wf_container_at(k.ctn_mp, k.sched_mp, c);
    assert forall|i: CpuId| #![trigger k.sched_mp.spec_index(s_ptr).shards.spec_index(i)]
        index_valid(NUM_CPUS, i) implies k.sched_mp.spec_index(s_ptr).shards.spec_index(i).view().view().queue.view().len() == 0 by {
        let queue = k.sched_mp.spec_index(s_ptr).shards.spec_index(i).view().view().queue.view();
        if queue.len() > 0 {
            let t = queue[0];
            thread_scheduler_wf_shard_at(k.ctn_mp, k.thrd_mp, k.sched_mp, s_ptr, i, t);
            container_thread_wf_thread_at(k.ctn_mp, k.thrd_mp, t);
        }
    };
}
} // verus!

// ---- cached_translation_target.rs ----
verus! {
/// A 4K translation that cpu `cpu_id` caches under a user PCID that is current or not marked for flush is a non-empty leaf of the cpu's
/// dirty table for that PCID. A RAM leaf names the head of a `Mapped4k` page that records the leaf; an I/O leaf names a BAR page, which
/// is never a managed page.
pub proof fn kernel_inv_implies_cached_4k_translation_names_mapped_page_at(k: KernelK, cpu_id: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        !k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
    ensures
        ({
            let dirty = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
            let pt = dirty->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let tlb = k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k();
            let leaf = c.spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
            let idx = page_ptr2page_index(tlb[va].addr);
            tlb.dom().contains(va) ==> {
                &&& dirty is Some && k.pt_mp.dom().contains(pt) && leaf is Some && leaf->0.addr == tlb[va].addr
                &&& !leaf->0.perm.is_io ==> index_valid(NUM_PAGES, idx) && page_index2page_ptr(idx) == tlb[va].addr
                    && k.pg_arr.spec_index(idx).view().view().state == PageState::Mapped4k && k.pg_arr.spec_index(idx).view().view().mappings().contains((pt, va))
                &&& leaf->0.perm.is_io ==> pci_bar_page(k.pci_bars.view(), tlb[va].addr)
                    && (index_valid(NUM_PAGES, idx) ==> k.pg_arr.spec_index(idx).view().view().state is Unavailable)
            }
        }),
{
    let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
    let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    cpu_tlb_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid);
    cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
    if k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k().dom().contains(va) {
        let leaf = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0;
        let idx = page_ptr2page_index(leaf.addr);
        spec_va_4k_valid_index_roundtrip(va); mapped_4k_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i, l2i, l1i);
        pagetable_pci_mappings_wf_nonempty_4k_at(k.pci_bars.view(), k.pt_mp, k.pt_lower.view(), pt, l4i, l3i, l2i, l1i);
        if !leaf.perm.is_io {
            mapped_4k_page_pagetable_wf_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, idx, pt, va);
        } else if index_valid(NUM_PAGES, idx) {
            assert(page_index2page_ptr(idx) == leaf.addr) by {
                assert(leaf.addr % 0x1000 == 0) by { assert(PAGE_SZ_4K == 0x1000) by (compute); };
            };
            pci_bar_pages_unavailable_wf_at(k.pci_bars.view(), k.pg_arr, idx);
        }
    }
}

/// A 2M translation that cpu `cpu_id` caches under a user PCID that is current or not marked for flush is a non-empty leaf of the cpu's
/// dirty table for that PCID. A RAM leaf names the head of a `Mapped2m` page that records the leaf, and page `j` inside that 2M frame is
/// one of its `Merged2m` tails; an I/O leaf names a 2M page of one BAR.
pub proof fn kernel_inv_implies_cached_2m_translation_names_mapped_page_at(k: KernelK, cpu_id: CpuId, pcid: Pcid, va: VAddr, j: PageIndex)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        !k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
    ensures
        ({
            let dirty = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
            let pt = dirty->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let tlb = k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m();
            let leaf = c.spec_nonempty_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
            let idx = page_ptr2page_index(tlb[va].addr);
            tlb.dom().contains(va) ==> {
                &&& dirty is Some && k.pt_mp.dom().contains(pt) && leaf is Some && leaf->0.addr == tlb[va].addr
                &&& !leaf->0.perm.is_io ==> page_index_2m_valid(idx) && page_index2page_ptr(idx) == tlb[va].addr
                    && k.pg_arr.spec_index(idx).view().view().state == PageState::Mapped2m && k.pg_arr.spec_index(idx).view().view().mappings().contains((pt, va))
                    && (index_valid(NUM_PAGES, j) && page_index_is_2m_tail_of(idx, j) ==> k.pg_arr.spec_index(j).view().view().state is Merged2m)
                &&& leaf->0.perm.is_io ==> pci_bar_2m_page(k.pci_bars.view(), tlb[va].addr)
            }
        }),
{
    let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
    let (l4i, l3i, l2i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
    cpu_tlb_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid);
    cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
    if k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m().dom().contains(va) {
        let leaf = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).spec_nonempty_2m_l2(l4i, l3i, l2i)->0;
        let idx = page_ptr2page_index(leaf.addr);
        spec_va_2m_valid_index_roundtrip(va); mapped_2m_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i, l2i);
        pagetable_pci_mappings_wf_nonempty_2m_at(k.pci_bars.view(), k.pt_mp, k.pt_lower.view(), pt, l4i, l3i, l2i);
        if !leaf.perm.is_io {
            mapped_2m_page_pagetable_wf_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, idx, pt, va); hugepage_2m_wf_head_at(k.pg_arr, idx);
        }
        hugepage_2m_wf_tail_forward_at(k.pg_arr, idx, j);
    }
}

/// A 1G translation that cpu `cpu_id` caches under a user PCID that is current or not marked for flush is a non-empty leaf of the cpu's
/// dirty table for that PCID. It names the head of a `Mapped1g` page that records the leaf, and page `j` inside that 1G frame is one of
/// its `Merged1g` tails.
pub proof fn kernel_inv_implies_cached_1g_translation_names_mapped_page_at(k: KernelK, cpu_id: CpuId, pcid: Pcid, va: VAddr, j: PageIndex)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        !k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
    ensures
        ({
            let dirty = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
            let pt = dirty->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let tlb = k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g();
            let leaf = c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va));
            let idx = page_ptr2page_index(tlb[va].addr);
            tlb.dom().contains(va) ==> {
                &&& dirty is Some && k.pt_mp.dom().contains(pt) && leaf is Some && leaf->0.addr == tlb[va].addr
                &&& page_index_1g_valid(idx) && page_index2page_ptr(idx) == tlb[va].addr && k.pg_arr.spec_index(idx).view().view().state == PageState::Mapped1g
                &&& k.pg_arr.spec_index(idx).view().view().mappings().contains((pt, va))
                &&& index_valid(NUM_PAGES, j) && page_index_is_1g_tail_of(idx, j) ==> k.pg_arr.spec_index(j).view().view().state is Merged1g
            }
        }),
{
    let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
    let (l4i, l3i) = (spec_v2l4index(va), spec_v2l3index(va));
    cpu_tlb_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid);
    cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
    if k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g().dom().contains(va) {
        let idx = page_ptr2page_index(whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).spec_nonempty_1g_l3(l4i, l3i)->0.addr);
        spec_va_1g_valid_index_roundtrip(va); mapped_1g_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i);
        mapped_1g_page_pagetable_wf_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, idx, pt, va); hugepage_1g_wf_head_at(k.pg_arr, idx);
        hugepage_1g_wf_tail_forward_at(k.pg_arr, idx, j);
    }
}

/// An IOTLB translation of domain `did` at `iova` is a 4K leaf of the IOMMU table of the process that owns the B/D/F
/// `pci_bdf_of_did(did)` carrying `did`; that table carries `did`, and the frame is the head of a `Mapped4k` page that records the leaf.
pub proof fn kernel_inv_implies_iotlb_translation_names_mapped_4k_page_at(k: KernelK, did: VtdDomainId, iova: VAddr)
    requires
        k.inv(),
        vtd_domain_id_valid(did),
        k.iommu_tlb.spec_index(did).tlb_4k().dom().contains(iova),
    ensures
        ({
            let anchor = pci_bdf_of_did(did);
            let owner = k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2);
            let it = k.prc_mp.spec_index(owner->Some_0).view().it_ptr->Some_0;
            let frame = k.iommu_tlb.spec_index(did).tlb_4k()[iova].addr;
            let idx = page_ptr2page_index(frame);
            let page = k.pg_arr.spec_index(idx).view().view();
            &&& k.irt.view().spec_index_iommu_did(anchor.0, anchor.1, anchor.2) == Some(did)
            &&& owner is Some && k.prc_mp.dom().contains(owner->Some_0) && k.prc_mp.spec_index(owner->Some_0).view().it_ptr is Some
            &&& k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().did == Some(did)
            &&& k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) && k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == frame
            &&& index_valid(NUM_PAGES, idx) && page_index2page_ptr(idx) == frame
            &&& page.state == PageState::Mapped4k && page.iommu_mappings().contains((it, iova))
        }),
{
    assert(PCI_DEVFN_COUNT == 256 && PCI_FUNCTION_COUNT == 8) by (compute);
    let anchor = pci_bdf_of_did(did);
    let it = k.prc_mp.spec_index(k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
    assert(k.irt.view().spec_index_iommu_did(anchor.0, anchor.1, anchor.2) == Some(did)) by { reveal(iommu_tlb_wf); };
    k.irt.view().wf_context_entry_at(anchor.0, anchor.1, anchor.2);
    process_iommu_root_table_wf_function_at(k.irt.view(), k.prc_mp, k.it_mp, anchor.0, anchor.1, anchor.2);
    assert(k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) && k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == k.iommu_tlb.spec_index(did).tlb_4k()[iova].addr)
        by { reveal(iommu_tlb_wf); };
    page_mappings_iommu_table_wf_table_at(k.it_mp, k.pg_arr, it, iova);
    iommu_table_objects_wf_at(k.it_mp, it); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
}
}

// ---- pending_writes_target.rs ----
verus! {
/// The pending user store `s` of cpu `c` writes the page that its cpu's dirty table maps at the store's size, or a page of a
/// PCI BAR (a store through an IO leaf): a cpu with a pending store is outside a kernel step, so it runs its recorded PCID,
/// whose TLB keeps only non-empty leaves of that table.
pub broadcast proof fn kernel_inv_implies_pending_store_target_mapped_or_bar_page_at(k: KernelK, c: CpuId, s: PendingStore)
    requires
        k.inv(),
        index_valid(NUM_CPUS, c),
        #[trigger] k.cpu_op.view().store_buffer(c).contains(s),
    ensures
        ({
            let pg_idx = page_ptr2page_index(s.frame);
            ||| index_valid(NUM_PAGES, pg_idx) && k.pg_arr.spec_index(pg_idx).view().view().state
                == match s.size { PageSize::SZ4k => PageState::Mapped4k, PageSize::SZ2m => PageState::Mapped2m, PageSize::SZ1g => PageState::Mapped1g }
            ||| pci_bar_page(k.pci_bars.view(), s.frame)
        }),
{
    store_buffers_empty_in_step_or_off_at(k.cpu_op.view(), c);
    pending_stores_covered_by_tlb_at(k.cpu_op.view(), k.cpu_hw_cr3_pcid, k.cpu_tlb, c, s);
    cpu_hw_cr3_pcid_wf_at(k.cpu_hw_cr3_pcid, k.cpu_arr, k.pcid_needflush, k.cpu_op.view().view(), c);
    match s.size {
        PageSize::SZ4k => { kernel_inv_implies_cached_4k_translation_names_mapped_page_at(k, c, s.pcid, s.base_va); },
        PageSize::SZ2m => { kernel_inv_implies_cached_2m_translation_names_mapped_page_at(k, c, s.pcid, s.base_va, 0); },
        PageSize::SZ1g => { kernel_inv_implies_cached_1g_translation_names_mapped_page_at(k, c, s.pcid, s.base_va, 0); },
    }
}

/// The pending DMA request `r` reaches a Mapped4k page: its valid domain caches a translation, so the domain's B/D/F
/// `pci_bdf_of_did(did)` carries it and the domain's IOTLB keeps only 4K leaves of the IOMMU table of that function's owner.
pub broadcast proof fn kernel_inv_implies_pending_dma_target_mapped_4k_page_at(k: KernelK, r: PendingDma)
    requires
        k.inv(),
        #[trigger] k.iommu_tlb.pending_dma().contains(r),
    ensures index_valid(NUM_PAGES, page_ptr2page_index(r.frame)) && k.pg_arr.spec_index(page_ptr2page_index(r.frame)).view().view().state == PageState::Mapped4k,
{ pending_dma_covered_by_iotlb_at(k.iommu_tlb, r); kernel_inv_implies_iotlb_translation_names_mapped_4k_page_at(k, r.did, r.iova); }

/// Under the kernel invariant every pending write reaches a page the kernel hands to user space: (a) each pending user store
/// of a cpu writes a page in state Mapped of the store's size or a page of a PCI BAR, and (b) each pending DMA request reaches
/// a Mapped4k page. No caller by nature.
pub proof fn kernel_inv_implies_pending_writes_target_mapped_or_bar_pages(k: KernelK)
    requires k.inv(),
    ensures
        forall|c: CpuId, s: PendingStore| #![trigger k.cpu_op.view().store_buffer(c).contains(s)]
            index_valid(NUM_CPUS, c) && k.cpu_op.view().store_buffer(c).contains(s) ==> {
                let pg_idx = page_ptr2page_index(s.frame);
                ||| index_valid(NUM_PAGES, pg_idx) && k.pg_arr.spec_index(pg_idx).view().view().state
                    == match s.size { PageSize::SZ4k => PageState::Mapped4k, PageSize::SZ2m => PageState::Mapped2m, PageSize::SZ1g => PageState::Mapped1g }
                ||| pci_bar_page(k.pci_bars.view(), s.frame)
            },
        forall|r: PendingDma| #![trigger k.iommu_tlb.pending_dma().contains(r)]
            k.iommu_tlb.pending_dma().contains(r) ==> index_valid(NUM_PAGES, page_ptr2page_index(r.frame)) && k.pg_arr.spec_index(page_ptr2page_index(r.frame)).view().view().state == PageState::Mapped4k,
{ broadcast use kernel_inv_implies_pending_store_target_mapped_or_bar_page_at, kernel_inv_implies_pending_dma_target_mapped_4k_page_at; }
}
