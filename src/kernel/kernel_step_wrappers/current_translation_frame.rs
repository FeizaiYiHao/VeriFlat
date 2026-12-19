use vstd::prelude::*;
use crate::*;

verus! {
/// The `size` frame at `frame`, whose head page is `Owned4k`, `Owned2m` or `Owned1g` as `size` says, is named by no translation
/// a cpu may still use and by no IOTLB translation in the projection of `k`.
pub proof fn kernel_owned_page_implies_u_no_usable_translation_overlaps_frame(k: KernelK, size: PageSize, frame: PAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        ({
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            match size { PageSize::SZ4k => state is Owned4k, PageSize::SZ2m => state is Owned2m, PageSize::SZ1g => state is Owned1g }
        }),
    ensures kernel_u_no_usable_translation_overlaps_frame(kernel_k_to_kernel_u(k), size, frame),
{
    broadcast use kernel_owned_page_implies_u_usable_tlb_4k_entry_outside_frame_at, kernel_owned_page_implies_u_usable_tlb_2m_entry_outside_frame_at,
        kernel_owned_page_implies_u_usable_tlb_1g_entry_outside_frame_at, kernel_owned_page_implies_u_iotlb_4k_entry_outside_frame_at;
}

/// Point form of the CPU 4K clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one cpu, PCID and VA:
/// a shown key is current or unmarked, so `cpu_tlb_wf` makes the translation a leaf of the dirty table, naming a `Mapped4k` page or an
/// `Unavailable` BAR page, while the frame's pages are its owned head and merged tails; a marked non-current key shows nothing.
broadcast proof fn kernel_owned_page_implies_u_usable_tlb_4k_entry_outside_frame_at(k: KernelK, frame: PAddr, c: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).cpu_tlb[(c, pcid)].tlb_4k[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb[(c, pcid)].tlb_4k.dom().contains(va)
                ==> !(frame < u.cpu_tlb[(c, pcid)].tlb_4k[va].addr + 0x1000 && u.cpu_tlb[(c, pcid)].tlb_4k[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    if index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID {
        assert(k.cpu_tlb.view().dom().contains((c, pcid))) by { reveal(CpuTLB::inv); };
        kernel_cpu_tlb_projection_at(&k, (c, pcid));
        let shown = !k.pcid_needflush.spec_index(c, pcid).view().needflush || k.cpu_arr.spec_index(c).view().view().view().current_pcid == pcid;
        if shown && k.cpu_tlb.spec_index((c, pcid)).tlb_4k().dom().contains(va) {
            let idx = page_ptr2page_index(k.cpu_tlb.spec_index((c, pcid)).tlb_4k()[va].addr);
            kernel_inv_implies_cached_4k_translation_names_mapped_page_at(k, c, pcid, va);
            assert(PAGE_SZ_4K == 0x1000 && PAGE_SZ_2M == 0x200000 && PAGE_SZ_1G == 0x40000000) by (compute);
            hugepage_2m_wf_tail_forward_at(k.pg_arr, fidx, idx); hugepage_1g_wf_tail_forward_at(k.pg_arr, fidx, idx);
        }
    }
}

/// Point form of the CPU 2M clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one cpu, PCID and VA:
/// the translation names a 2M-aligned `Mapped2m` head with `Merged2m` tails or a 2M BAR page of `Unavailable` 4K pages.
broadcast proof fn kernel_owned_page_implies_u_usable_tlb_2m_entry_outside_frame_at(k: KernelK, frame: PAddr, c: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).cpu_tlb[(c, pcid)].tlb_2m[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb[(c, pcid)].tlb_2m.dom().contains(va)
                ==> !(frame < u.cpu_tlb[(c, pcid)].tlb_2m[va].addr + 0x200000 && u.cpu_tlb[(c, pcid)].tlb_2m[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    let state = k.pg_arr.spec_index(fidx).view().view().state;
    let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    if index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID {
        let pt = k.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
        assert(k.cpu_tlb.view().dom().contains((c, pcid))) by { reveal(CpuTLB::inv); };
        kernel_cpu_tlb_projection_at(&k, (c, pcid));
        let shown = !k.pcid_needflush.spec_index(c, pcid).view().needflush || k.cpu_arr.spec_index(c).view().view().view().current_pcid == pcid;
        if shown && k.cpu_tlb.spec_index((c, pcid)).tlb_2m().dom().contains(va) {
            let leaf = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).spec_nonempty_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va))->0;
            let idx = page_ptr2page_index(leaf.addr);
            kernel_inv_implies_cached_2m_translation_names_mapped_page_at(k, c, pcid, va, fidx);
            if leaf.perm.is_io {
                let bars = k.pci_bars.view();
                assert(PAGE_SZ_4K == 0x1000 && PAGE_SZ_2M == 0x200000 && PAGE_SZ_1G == 0x40000000) by (compute);
                if leaf.addr <= frame && frame < leaf.addr + 0x200000 {
                    assert(pci_bar_page(bars, frame)) by {
                        assert(bars[pci_bar_entry_of_page(bars, leaf.addr)->0].covering_4k_pages_contain(frame)) by { assert(PAGE_SZ_4K == 0x1000) by (compute); };
                    };
                    pci_bar_pages_unavailable_wf_at(bars, k.pg_arr, fidx);
                }
                if frame < leaf.addr && leaf.addr < end {
                    pci_bar_pages_unavailable_wf_at(bars, k.pg_arr, idx);
                }
            }
            hugepage_1g_wf_tail_forward_at(k.pg_arr, fidx, idx);
        }
    }
}

/// Point form of the CPU 1G clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one cpu, PCID and VA:
/// the translation names a 1G-aligned `Mapped1g` head with `Merged1g` tails.
broadcast proof fn kernel_owned_page_implies_u_usable_tlb_1g_entry_outside_frame_at(k: KernelK, frame: PAddr, c: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).cpu_tlb[(c, pcid)].tlb_1g[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb[(c, pcid)].tlb_1g.dom().contains(va)
                ==> !(frame < u.cpu_tlb[(c, pcid)].tlb_1g[va].addr + 0x40000000 && u.cpu_tlb[(c, pcid)].tlb_1g[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    if index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID {
        assert(k.cpu_tlb.view().dom().contains((c, pcid))) by { reveal(CpuTLB::inv); };
        kernel_cpu_tlb_projection_at(&k, (c, pcid));
        let shown = !k.pcid_needflush.spec_index(c, pcid).view().needflush || k.cpu_arr.spec_index(c).view().view().view().current_pcid == pcid;
        if shown && k.cpu_tlb.spec_index((c, pcid)).tlb_1g().dom().contains(va) {
            kernel_inv_implies_cached_1g_translation_names_mapped_page_at(k, c, pcid, va, fidx);
        }
    }
}

/// Point form of the IOTLB clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one domain and IOVA:
/// the translation names a `Mapped4k` page of the IOMMU table attached at the domain's B/D/F `pci_bdf_of_did(did)`.
broadcast proof fn kernel_owned_page_implies_u_iotlb_4k_entry_outside_frame_at(k: KernelK, frame: PAddr, did: VtdDomainId, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).iommu_tlb[did].tlb_4k[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(va) ==> !(frame < u.iommu_tlb[did].tlb_4k[va].addr + 0x1000 && u.iommu_tlb[did].tlb_4k[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&k);
    if k.iommu_tlb.view().dom().contains(did) && k.iommu_tlb.spec_index(did).tlb_4k().dom().contains(va) {
        let idx = page_ptr2page_index(k.iommu_tlb.spec_index(did).tlb_4k()[va].addr);
        assert(vtd_domain_id_valid(did)) by { reveal(IommuTLB::inv); };
        kernel_inv_implies_iotlb_translation_names_mapped_4k_page_at(k, did, va);
        hugepage_2m_wf_tail_forward_at(k.pg_arr, fidx, idx); hugepage_1g_wf_tail_forward_at(k.pg_arr, fidx, idx);
    }
}
}
