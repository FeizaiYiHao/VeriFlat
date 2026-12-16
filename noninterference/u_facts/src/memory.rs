use vstd::prelude::*;
use veriflat_kernel_core::*;
use crate::*;

verus! {
/// Every 4K, 2M, and 1G page-table leaf and every 4K IOMMU-table leaf of a live process has an address aligned to its size.
#[verifier::opaque]
pub open spec fn kernel_u_leaf_addr_aligned_wf(u: KernelU) -> bool {
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_4k.dom().contains(va)
            ==> u.prc_mp[p].pt->Some_0.mapping_4k[va].addr % 0x1000 == 0
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_2m[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_2m.dom().contains(va)
            ==> u.prc_mp[p].pt->Some_0.mapping_2m[va].addr % 0x200000 == 0
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_1g[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_1g.dom().contains(va)
            ==> u.prc_mp[p].pt->Some_0.mapping_1g[va].addr % 0x40000000 == 0
    &&& forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].it->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].it is Some && u.prc_mp[p].it->Some_0.mapping_4k.dom().contains(va)
            ==> u.prc_mp[p].it->Some_0.mapping_4k[va].addr % 0x1000 == 0
}

/// The IO-leaf facts give every leaf an address aligned to its size: a RAM leaf names a valid page of its size, a 4K IO leaf
/// a BAR page, and a 2M IO leaf a 2M BAR chunk.
pub proof fn kernel_u_io_leaf_wf_implies_leaf_addr_aligned_wf(u: KernelU)
    requires kernel_u_io_leaf_wf(u),
    ensures kernel_u_leaf_addr_aligned_wf(u),
{
    reveal(kernel_u_io_leaf_wf);
    reveal(kernel_u_leaf_addr_aligned_wf);
    assert(PAGE_SZ_2M == 0x200000) by (compute);
    assert forall|p: RwLockProcessPtr, va: VAddr| #![trigger u.prc_mp[p].pt->Some_0.mapping_4k[va]]
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some && u.prc_mp[p].pt->Some_0.mapping_4k.dom().contains(va)
        implies u.prc_mp[p].pt->Some_0.mapping_4k[va].addr % 0x1000 == 0 by {
        let e = u.prc_mp[p].pt->Some_0.mapping_4k[va];
        if e.is_io { bar_page_implies_aligned(u.pci_bars, e.addr); }
    };
}

/// The user projection of a well-formed kernel satisfies `kernel_u_leaf_addr_aligned_wf`.
pub proof fn kernel_inv_implies_u_leaf_addr_aligned_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_leaf_addr_aligned_wf(kernel_k_to_kernel_u(*krnl)),
{
    kernel_wf_implies_u_ownership_wf(krnl);
    kernel_u_io_leaf_wf_implies_leaf_addr_aligned_wf(kernel_k_to_kernel_u(*krnl));
}

/// The IOTLB caches no 2M or 1G translation, and every domain `did` it caches a 4K translation for has its anchor B/D/F owned
/// by a live process whose IOMMU table, when it has one, carries `did`, and every 4K translation it caches at an IOVA where
/// that table has a present leaf names that leaf's frame, write and execute-disable bits.
#[verifier::opaque]
pub open spec fn kernel_u_iotlb_matches_present_wf(u: KernelU) -> bool {
    &&& forall|did: VtdDomainId| #![trigger u.iommu_tlb[did]] u.iommu_tlb.dom().contains(did) ==> u.iommu_tlb[did].tlb_2m.dom().is_empty() && u.iommu_tlb[did].tlb_1g.dom().is_empty()
    &&& forall|did: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(iova) ==> {
        let anchor = pci_bdf_of_did(did);
        let q = u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int];
        let t = u.prc_mp[q->Some_0].it;
        &&& q is Some && u.prc_mp.dom().contains(q->Some_0)
        &&& t is Some ==> t->Some_0.did == Some(did)
        &&& t is Some && t->Some_0.mapping_4k.dom().contains(iova) ==> spec_tlb_entry_equal_to_map_entry(u.iommu_tlb[did].tlb_4k[iova], t->Some_0.mapping_4k[iova])
    }
}

/// For a domain `did` the IOTLB holds in a well-formed kernel: its 2M and 1G maps are empty, and, when it caches a 4K
/// translation, the facts of `kernel_u_iotlb_matches_present_wf` at `did` hold.
pub proof fn kernel_inv_implies_u_iotlb_matches_present_at(krnl: &KernelK, did: VtdDomainId)
    requires krnl.inv(), kernel_k_to_kernel_u(*krnl).iommu_tlb.dom().contains(did),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let anchor = pci_bdf_of_did(did);
            let q = u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int];
            let t = u.prc_mp[q->Some_0].it;
            &&& u.iommu_tlb[did].tlb_2m.dom().is_empty() && u.iommu_tlb[did].tlb_1g.dom().is_empty()
            &&& forall|iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] u.iommu_tlb[did].tlb_4k.dom().contains(iova) ==> {
                &&& q is Some && u.prc_mp.dom().contains(q->Some_0)
                &&& t is Some ==> t->Some_0.did == Some(did)
                &&& t is Some && t->Some_0.mapping_4k.dom().contains(iova) ==> spec_tlb_entry_equal_to_map_entry(u.iommu_tlb[did].tlb_4k[iova], t->Some_0.mapping_4k[iova])
            }
        }),
{
    reveal(kernel_k_to_kernel_u);
    reveal(iommu_tlb_wf);
    reveal(process_iommu_root_table_wf);
    reveal(page_mappings_iommu_table_wf);
    reveal(IommuTLB::inv);
    krnl.irt.view().to_u_eq_owners_and_attached();
    let u = kernel_k_to_kernel_u(*krnl);
    let irt = krnl.irt.view();
    let anchor = pci_bdf_of_did(did);
    assert(vtd_domain_id_valid(did));
    assert(pci_bdf_valid(anchor.0, anchor.1, anchor.2)) by (nonlinear_arith) requires vtd_domain_id_valid(did), anchor == pci_bdf_of_did(did);
    irt.wf_context_entry_at(anchor.0, anchor.1, anchor.2);
    process_iommu_root_table_wf_function_at(irt, krnl.prc_mp, krnl.it_mp, anchor.0, anchor.1, anchor.2);
    let dtlb = krnl.iommu_tlb.spec_index(did);
    if irt.spec_index_iommu_did(anchor.0, anchor.1, anchor.2) != Some(did) {
        assert(dtlb.is_empty());
        assert forall|iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] !u.iommu_tlb[did].tlb_4k.dom().contains(iova) by { assert(!dtlb.tlb_4k().dom().contains(iova)); };
    } else {
        let owner = irt.spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0;
        let it = krnl.prc_mp.spec_index(owner).view().it_ptr->Some_0;
        assert(krnl.it_mp.spec_index(it).view().did == Some(did));
        assert(single_iotlb_subset_of_iommu_table(dtlb, krnl.it_mp.spec_index(it).view()));
        assert forall|iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] u.iommu_tlb[did].tlb_4k.dom().contains(iova) implies {
            let q = u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int];
            let t = u.prc_mp[q->Some_0].it;
            &&& q is Some && u.prc_mp.dom().contains(q->Some_0)
            &&& t is Some ==> t->Some_0.did == Some(did)
            &&& t is Some && t->Some_0.mapping_4k.dom().contains(iova) ==> spec_tlb_entry_equal_to_map_entry(u.iommu_tlb[did].tlb_4k[iova], t->Some_0.mapping_4k[iova])
        } by {
            assert(dtlb.tlb_4k().dom().contains(iova));
            assert(krnl.it_mp.spec_index(it).view().mapping_4k().contains_key(iova));
        };
    }
}

/// The user projection of a well-formed kernel satisfies `kernel_u_iotlb_matches_present_wf`.
pub proof fn kernel_inv_implies_u_iotlb_matches_present_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_iotlb_matches_present_wf(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    reveal(kernel_u_iotlb_matches_present_wf);
    assert forall|did: VtdDomainId| #![trigger u.iommu_tlb[did]] u.iommu_tlb.dom().contains(did) implies u.iommu_tlb[did].tlb_2m.dom().is_empty() && u.iommu_tlb[did].tlb_1g.dom().is_empty() by {
        kernel_inv_implies_u_iotlb_matches_present_at(krnl, did);
    };
    assert forall|did: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(iova) implies {
        let anchor = pci_bdf_of_did(did);
        let q = u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int];
        let t = u.prc_mp[q->Some_0].it;
        &&& q is Some && u.prc_mp.dom().contains(q->Some_0)
        &&& t is Some ==> t->Some_0.did == Some(did)
        &&& t is Some && t->Some_0.mapping_4k.dom().contains(iova) ==> spec_tlb_entry_equal_to_map_entry(u.iommu_tlb[did].tlb_4k[iova], t->Some_0.mapping_4k[iova])
    } by { kernel_inv_implies_u_iotlb_matches_present_at(krnl, did); assert(u.iommu_tlb[did].tlb_4k[iova] == u.iommu_tlb[did].tlb_4k[iova]); };
}

/// Every domain `did` the IOTLB caches a 4K translation for has its anchor B/D/F attached and owned by a live process, which,
/// unless it is a zombie, has an IOMMU table carrying `did`; and every such translation names a 4K-aligned frame that is no
/// BAR page. The IOTLB holds every valid domain.
#[verifier::opaque]
pub open spec fn kernel_u_iotlb_domain_attached_wf(u: KernelU) -> bool {
    &&& forall|did: VtdDomainId| #![trigger u.iommu_tlb.dom().contains(did)] vtd_domain_id_valid(did) ==> u.iommu_tlb.dom().contains(did)
    &&& forall|did: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(iova) ==> {
        let anchor = pci_bdf_of_did(did);
        let q = u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int];
        let frame = u.iommu_tlb[did].tlb_4k[iova].addr;
        &&& pci_bdf_valid(anchor.0, anchor.1, anchor.2) && u.iommu_root_table.attached[anchor.0 as int][anchor.1 as int][anchor.2 as int]
        &&& q is Some && u.prc_mp.dom().contains(q->Some_0)
        &&& u.prc_mp[q->Some_0].pt is Some ==> u.prc_mp[q->Some_0].it is Some && u.prc_mp[q->Some_0].it->Some_0.did == Some(did)
        &&& frame % 0x1000 == 0 && !pci_bar_page(u.pci_bars, frame)
    }
}

/// The user projection of a well-formed kernel satisfies `kernel_u_iotlb_domain_attached_wf`.
pub proof fn kernel_inv_implies_u_iotlb_domain_attached_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_iotlb_domain_attached_wf(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    reveal(kernel_u_iotlb_domain_attached_wf);
    assert forall|did: VtdDomainId| #![trigger u.iommu_tlb.dom().contains(did)] vtd_domain_id_valid(did) implies u.iommu_tlb.dom().contains(did) by {
        reveal(kernel_k_to_kernel_u); reveal(iommu_tlb_wf); reveal(IommuTLB::inv); assert(krnl.iommu_tlb.view().dom().contains(did));
    };
    assert forall|did: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k.dom().contains(iova)] u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(iova) implies {
        let anchor = pci_bdf_of_did(did);
        let q = u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int];
        let frame = u.iommu_tlb[did].tlb_4k[iova].addr;
        &&& pci_bdf_valid(anchor.0, anchor.1, anchor.2) && u.iommu_root_table.attached[anchor.0 as int][anchor.1 as int][anchor.2 as int]
        &&& q is Some && u.prc_mp.dom().contains(q->Some_0)
        &&& u.prc_mp[q->Some_0].pt is Some ==> u.prc_mp[q->Some_0].it is Some && u.prc_mp[q->Some_0].it->Some_0.did == Some(did)
        &&& frame % 0x1000 == 0 && !pci_bar_page(u.pci_bars, frame)
    } by {
        kernel_inv_implies_iotlb_entry_names_iommu_mapped_page(krnl, did, iova);
        kernel_inv_implies_u_iotlb_matches_present_at(krnl, did);
        reveal(kernel_k_to_kernel_u);
        reveal(process_iommu_root_table_wf);
        krnl.irt.view().to_u_eq_owners_and_attached();
        let anchor = pci_bdf_of_did(did);
        krnl.irt.view().wf_context_entry_at(anchor.0, anchor.1, anchor.2);
        let frame = u.iommu_tlb[did].tlb_4k[iova].addr;
        let pg = page_ptr2page_index(frame);
        page_not_unavailable_implies_not_bar_page(krnl, pg);
        page_index_valid_implies_page_ptr_valid();
    };
}
}
