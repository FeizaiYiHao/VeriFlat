use vstd::prelude::*;
use crate::*;

verus! {
/// The user view names owners and whether DMA translation is attached; the
/// physical second-level root behind a present context entry stays in K.
pub ghost struct IommuRootTableU {
    pub owners: PerBdf<Option<RwLockProcessPtr>>,
    pub attached: PerBdf<bool>,
}

pub open spec fn iommu_roots2attached(iommu_roots: PerBdf<Option<PageTableRoot>>) -> PerBdf<bool> {
    Seq::new(PCI_BUS_COUNT as nat, |bus: int| Seq::new(PCI_DEVICE_COUNT as nat, |device: int|
        Seq::new(PCI_FUNCTION_COUNT as nat, |function: int| iommu_roots.spec_index(bus).spec_index(device).spec_index(function) is Some)))
}

/// The DID of `owner_prc_ptr`'s IOMMU table, `old_did` before and `new_did` after `bdf` is detached and handed away, under the
/// owners `owners` and attached flags `attached` before the hand-off. Handing away the attached anchor of the table
/// (`old_did == Some(pci_bdf_did(bdf))`) re-anchors it at the candidate DID of another remaining attached B/D/F of
/// `owner_prc_ptr`, or leaves it without a DID when none remains; any other hand-off keeps `old_did`.
pub open spec fn pci_handoff_new_table_did_valid(
    owners: PerBdf<Option<RwLockProcessPtr>>, attached: PerBdf<bool>, owner_prc_ptr: RwLockProcessPtr, bdf: PciBdf, old_did: Option<VtdDomainId>, new_did: Option<VtdDomainId>,
) -> bool {
    if attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) && old_did == Some(pci_bdf_did(bdf.0, bdf.1, bdf.2)) {
        &&& new_did matches Some(did) ==> {
            let did_bdf = pci_bdf_of_did(did);
            &&& vtd_domain_id_valid(did)
            &&& did_bdf != bdf
            &&& owners.spec_index(did_bdf.0 as int).spec_index(did_bdf.1 as int).spec_index(did_bdf.2 as int) == Some(owner_prc_ptr)
            &&& attached.spec_index(did_bdf.0 as int).spec_index(did_bdf.1 as int).spec_index(did_bdf.2 as int)
        }
        &&& forall|b: usize, d: usize, f: usize|
            #![trigger owners.spec_index(b as int).spec_index(d as int).spec_index(f as int)]
            #![trigger attached.spec_index(b as int).spec_index(d as int).spec_index(f as int)]
            pci_bdf_valid(b, d, f) && (b, d, f) != bdf && owners.spec_index(b as int).spec_index(d as int).spec_index(f as int) == Some(owner_prc_ptr)
                && attached.spec_index(b as int).spec_index(d as int).spec_index(f as int)
                ==> new_did is Some && !pci_bdf_lt((b, d, f), pci_bdf_of_did(new_did->Some_0))
    } else { new_did == old_did }
}

/// The owners after every function in `functions` becomes unowned.
pub open spec fn pci_owners_released(owners: PerBdf<Option<RwLockProcessPtr>>, functions: Set<PciBdf>) -> PerBdf<Option<RwLockProcessPtr>> {
    Seq::new(PCI_BUS_COUNT as nat, |b: int| Seq::new(PCI_DEVICE_COUNT as nat, |d: int| Seq::new(PCI_FUNCTION_COUNT as nat,
        |f: int| if functions.contains((b as usize, d as usize, f as usize)) { None } else { owners.spec_index(b).spec_index(d).spec_index(f) })))
}

impl IommuRootTable {
    #[verifier::opaque]
    pub open spec fn user_view(&self) -> IommuRootTableU { IommuRootTableU { owners: self.owners(), attached: iommu_roots2attached(self.iommu_roots()) } }

    pub proof fn user_view_eq_owners_and_attached(&self)
        ensures self.user_view() == (IommuRootTableU { owners: self.owners(), attached: iommu_roots2attached(self.iommu_roots()) }),
    { reveal(IommuRootTable::user_view); }
}
}
