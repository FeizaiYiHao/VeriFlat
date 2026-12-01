#[cfg(verus_keep_ghost)]
use crate::kernel::{kernel_invariant_implies_other_threads_holdings_kept_reflexive, other_threads_holdings_kept};
use vstd::prelude::*;
use crate::*;

verus! {
/// Invalidating the IOTLB domain of IOMMU table `iommu_table`, which then holds at most what the unit may cache, or nothing
/// when it has no DID, keeps the context cache; every other kernel field is unchanged.
pub(super) proof fn flush_iommu_tlb_for_table_eof(pre: KernelK, post: KernelK, iommu_table: RwLockPageTableRoot, actor: LockThreadId)
    requires
        pre.inv(),
        pre.it_mp.dom().contains(iommu_table),
        post == (KernelK { iommu_tlb: post.iommu_tlb, ..pre }),
        post.iommu_tlb.inv(),
        post.iommu_tlb.context_cache() == pre.iommu_tlb.context_cache(),
        pre.it_mp.spec_index(iommu_table).view().did matches Some(did) ==> iommu_tlb_within_may_cache(pre, did, post.iommu_tlb.spec_index(did)),
        pre.it_mp.spec_index(iommu_table).view().did matches Some(did)
            ==> forall|x: VtdDomainId| #![trigger post.iommu_tlb.spec_index(x)] x != did ==> post.iommu_tlb.spec_index(x) == pre.iommu_tlb.spec_index(x),
        pre.it_mp.spec_index(iommu_table).view().did matches Some(did)
            ==> post.iommu_tlb.structure_caches() == pre.iommu_tlb.structure_caches().insert(did, post.iommu_tlb.structure_cache(did)),
        pre.it_mp.spec_index(iommu_table).view().did matches Some(did) ==> iommu_structure_cache_within_may_cache(pre, did, post.iommu_tlb.structure_cache(did)),
        pre.it_mp.spec_index(iommu_table).view().did matches Some(did) ==> post.iommu_tlb.pending_dma() =~= pre.iommu_tlb.pending_dma().filter(|r: PendingDma| r.did != did),
        pre.it_mp.spec_index(iommu_table).view().did is None ==> post.iommu_tlb == pre.iommu_tlb,
    ensures
        other_threads_holdings_kept(pre, post, actor),
        post.inv(),
        iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, iommu_table),
{
    reveal(iommu_tlb_wf);
    if let Some(did) = pre.it_mp.spec_index(iommu_table).view().did {
        let owner = pre.it_mp.spec_index(iommu_table).view().proc_ptr;
        assert(pre.prc_mp.dom().contains(owner) && pre.prc_mp.spec_index(owner).view().iommu_table == Some(iommu_table)) by { process_iommu_table_wf_table_at(pre.prc_mp, pre.it_mp, iommu_table); };
        iommu_root_table_process_wf_table_at(pre.irt.view(), pre.prc_mp, pre.it_mp, iommu_table);
        assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_root_table_process_wf); };
    }
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); reveal(iommu_root_table_process_wf); reveal(process_iommu_table_wf); };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
    assert(pending_dma_covered_by_iotlb(post.iommu_tlb)) by { reveal(pending_dma_covered_by_iotlb); };
    assert(iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, iommu_table)) by { reveal(iommu_table_tlb_entries_present); };
    assert(other_threads_holdings_kept(pre, post, actor)) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor);
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
        reveal(iommu_root_table_process_wf);
        reveal(process_iommu_table_wf);
    };
}
}
