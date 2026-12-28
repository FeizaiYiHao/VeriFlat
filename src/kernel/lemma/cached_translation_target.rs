use vstd::prelude::*;
use crate::*;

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
