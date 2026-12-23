use vstd::prelude::*;

verus! {
use crate::*;

/// The IOMMU root table agrees with the process map and the IOMMU tables. A present
/// context entry belongs to an owned function and holds the root and the DID of its
/// owner's IOMMU table, and that DID is `Some`; so a table whose `did` is `None` has
/// no attached function, and all functions attached to one table share its DID. For
/// a table with DID `d`, the function `pci_bdf_of_did(d)` is owned by the table's
/// process and attached to the table with DID `d`. That the owner's table is in `it_mp` and points back to the owner is
/// `process_iommu_table_wf`; `process_iommu_root_table_wf_function_at` joins both.
// Proof dependency (confirmed): process_iommu_table_wf.
#[verifier::opaque]
pub open spec fn process_iommu_root_table_wf(irt: IommuRootTable, prc_mp: ProcessLockedMap, it_mp: IommuTableLockedMap) -> bool {
    // A present context entry names its owner's IOMMU table, its root, and its DID.
    &&& forall|bus: usize, device: usize, function: usize|
        #![trigger irt.spec_index_owner(bus, device, function)]
        #![trigger irt.spec_index_iommu_root(bus, device, function)]
        pci_bdf_valid(bus, device, function)
            && irt.spec_index_iommu_root(bus, device, function) is Some
            ==> {
                let prc_ptr = irt.spec_index_owner(bus, device, function)->Some_0;
                let it_ptr = prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0;
                &&& irt.spec_index_owner(bus, device, function) is Some
                &&& prc_mp.dom().contains(prc_ptr)
                &&& prc_mp.spec_index(prc_ptr).view().it_ptr is Some
                &&& irt.spec_index_iommu_root(bus, device, function)->Some_0 == it_mp.spec_index(it_ptr).view().cr3
                &&& it_mp.spec_index(it_ptr).view().did is Some
                &&& irt.spec_index_iommu_did(bus, device, function) == it_mp.spec_index(it_ptr).view().did
            }
    // The function `pci_bdf_of_did(did)` of a table's DID is owned by the table's process and attached to the table with that DID.
    &&& forall|it: RwLockPageTableRoot|
        #![trigger it_mp.spec_index(it).view().did]
        it_mp.dom().contains(it)
            && it_mp.spec_index(it).view().did is Some
            ==> {
                let table = it_mp.spec_index(it).view();
                let did = table.did->Some_0;
                let did_bdf = pci_bdf_of_did(did);
                &&& vtd_domain_id_valid(did)
                &&& irt.spec_index_owner(did_bdf.0, did_bdf.1, did_bdf.2) == Some(table.prc_ptr)
                &&& irt.spec_index_iommu_root(did_bdf.0, did_bdf.1, did_bdf.2) == Some(table.cr3)
                &&& irt.spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) == Some(did)
            }
}

/// The DID clause of `process_iommu_root_table_wf` at the IOMMU table `it_ptr`.
pub proof fn process_iommu_root_table_wf_table_at(irt: IommuRootTable, prc_mp: ProcessLockedMap, it_mp: IommuTableLockedMap, it_ptr: RwLockPageTableRoot)
    requires
        process_iommu_root_table_wf(irt, prc_mp, it_mp),
        it_mp.dom().contains(it_ptr),
    ensures
        it_mp.spec_index(it_ptr).view().did is Some ==> {
            let table = it_mp.spec_index(it_ptr).view();
            let did = table.did->Some_0;
            let did_bdf = pci_bdf_of_did(did);
            &&& vtd_domain_id_valid(did)
            &&& irt.spec_index_owner(did_bdf.0, did_bdf.1, did_bdf.2) == Some(table.prc_ptr)
            &&& irt.spec_index_iommu_root(did_bdf.0, did_bdf.1, did_bdf.2) == Some(table.cr3)
            &&& irt.spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) == Some(did)
        },
{ reveal(process_iommu_root_table_wf); }

/// `process_iommu_root_table_wf` at the B/D/F `(bus, device, function)`: a present context entry names its owner's IOMMU
/// table, its root, and its DID.
pub proof fn process_iommu_root_table_wf_function_at(irt: IommuRootTable, prc_mp: ProcessLockedMap, it_mp: IommuTableLockedMap, bus: usize, device: usize,
    function: usize)
    requires
        process_iommu_root_table_wf(irt, prc_mp, it_mp),
        process_iommu_table_wf(prc_mp, it_mp),
        pci_bdf_valid(bus, device, function),
    ensures
        irt.spec_index_iommu_root(bus, device, function) is Some ==> {
            let prc_ptr = irt.spec_index_owner(bus, device, function)->Some_0;
            let it_ptr = prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0;
            &&& irt.spec_index_owner(bus, device, function) is Some
            &&& prc_mp.dom().contains(prc_ptr)
            &&& prc_mp.spec_index(prc_ptr).view().it_ptr is Some
            &&& it_mp.dom().contains(it_ptr)
            &&& it_mp.spec_index(it_ptr).view().prc_ptr == prc_ptr
            &&& irt.spec_index_iommu_root(bus, device, function).unwrap() == it_mp.spec_index(it_ptr).view().cr3
            &&& it_mp.spec_index(it_ptr).view().did is Some
            &&& irt.spec_index_iommu_did(bus, device, function) == it_mp.spec_index(it_ptr).view().did
        },
{ reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); }
}
