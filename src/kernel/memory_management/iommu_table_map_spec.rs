use vstd::prelude::*;
use crate::*;

verus! {
/// The IOMMU table lock map is well-formed, every table lock satisfies inv(), and a table that hides leaves is write-locked.
#[verifier::opaque]
pub open spec fn iommu_table_objects_wf(it_mp: IommuTableLockedMap) -> bool {
    &&& it_mp.perms_wf()
    &&& pagetables_inv(it_mp)
    &&& iommu_table_hidden_leaves_only_when_wlocked(it_mp)
}

/// An IOMMU table with a leaf the device cannot see is write-locked: every path that clears a present bit (IOMMU unmap, table
/// teardown) reclaims the leaf before it releases the table.
#[verifier::opaque]
pub open spec fn iommu_table_hidden_leaves_only_when_wlocked(it_mp: IommuTableLockedMap) -> bool {
    forall|it: RwLockPageTableRoot|
        #![trigger it_mp.spec_index(it).locking_thread()]
        it_mp.dom().contains(it)
            && !it_mp.spec_index(it).view().leaves_present()
            ==>
            it_mp.spec_index(it).locking_thread() is Write
}

pub proof fn iommu_table_objects_wf_at(it_mp: IommuTableLockedMap, it_ptr: RwLockPageTableRoot)
    requires
        iommu_table_objects_wf(it_mp),
        it_mp.dom().contains(it_ptr),
    ensures
        it_mp.view().spec_index(it_ptr).is_init(),
        it_mp.view().spec_index(it_ptr).addr() == it_ptr,
        it_mp.spec_index(it_ptr).inv(),
        it_mp.spec_index(it_ptr).is_init(),
        it_mp.spec_index(it_ptr).view().inv(),
{ reveal(iommu_table_objects_wf); }

pub proof fn iommu_table_objects_wf_implies_map_perms_wf(it_mp: IommuTableLockedMap)
    requires iommu_table_objects_wf(it_mp)
    ensures it_mp.perms_wf()
{ reveal(iommu_table_objects_wf); }
}
