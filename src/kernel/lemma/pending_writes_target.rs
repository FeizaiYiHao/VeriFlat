use vstd::prelude::*;
use crate::*;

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
