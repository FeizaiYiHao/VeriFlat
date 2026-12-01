//! Domain invalidation at a checkpoint where the old DID anchor has already been cleared.
use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The empty refill allowed after clearing the anchor preserves every peer-held table's IOTLB guarantee.
pub fn invalidate_anchorless_domain_carries_holdings(
    Ghost(section_start): Ghost<KernelK>, krnl: &mut KernelK, did: VtdDomainId,
    Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        old(krnl).iommu_tlb.inv(),
        iommu_table_perms_wf(old(krnl).it_mp),
        vtd_domain_id_valid(did),
        !lctx.iommu_root_table_lock_map().dom().is_empty(),
        ({
            let anchor = pci_bdf_of_did(did);
            old(krnl).irt.view().spec_index_iommu_did(anchor.0, anchor.1, anchor.2) != Some(did)
        }),
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.iommu_tlb.invalidate_domain(did, Ghost(*krnl), Tracked(lctx));
    assert(krnl.iommu_tlb.spec_index(did).is_empty()) by {
        reveal(iommu_tlb_within_may_cache);
    };
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        assert(table_roots_kept(section_start, *krnl, lctx.thread_id())) by {
            reveal(iommu_table_tlb_entries_present);
        };
    };
}
/// The non-anchor detach retains the route to the actor's write-held table.
pub fn invalidate_retained_anchor_domain_carries_holdings(
    Ghost(section_start): Ghost<KernelK>, Ghost(before_detach): Ghost<KernelK>,
    krnl: &mut KernelK, did: VtdDomainId, target: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(table_perm): Tracked<&LockPerm>,
)
    requires
        before_detach.inv(),
        old(krnl).iommu_tlb.inv(),
        iommu_table_perms_wf(old(krnl).it_mp),
        vtd_domain_id_valid(did),
        !lctx.iommu_root_table_lock_map().dom().is_empty(),
        old(krnl).it_mp == before_detach.it_mp,
        old(krnl).prc_mp == before_detach.prc_mp,
        old(krnl).it_mp.dom().contains(target),
        old(krnl).it_mp.spec_index(target).view().did == Some(did),
        table_perm.state() is WriteLock,
        table_perm.thread_id() == lctx.thread_id(),
        table_perm.lock_id() == old(krnl).it_mp.spec_index(target).locking_thread()->Write_lock_id,
        ({
            let anchor = pci_bdf_of_did(did);
            &&& old(krnl).irt.view().spec_index_iommu_did(anchor.0, anchor.1, anchor.2) == Some(did)
            &&& old(krnl).irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)
                == before_detach.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)
        }),
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.iommu_tlb.invalidate_domain(did, Ghost(*krnl), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        assert(table_roots_kept(section_start, *krnl, lctx.thread_id())) by {
            reveal(iommu_table_tlb_entries_present);
            broadcast use iommu_root_table_process_wf_table_at, process_iommu_table_wf_table_at;
            iommu_root_table_process_wf_table_at(before_detach.irt.view(), before_detach.prc_mp, before_detach.it_mp, target);
            process_iommu_table_wf_table_at(before_detach.prc_mp, before_detach.it_mp, target);
        };
    };
}

}
