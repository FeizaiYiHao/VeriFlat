use vstd::prelude::*;
use crate::*;

verus! {
/// The PCID allocator map's permissions are well formed and every PCID allocator satisfies its own invariant.
#[verifier::opaque]
pub open spec fn pcid_allocator_objects_wf(pcid_allc_mp: PcidAllocatorLockedMap) -> bool {
    &&& pcid_allc_mp.perms_wf()
    &&& forall|pa: RwLockPcidAllocatorPtr|
        #![trigger pcid_allc_mp.dom().contains(pa)]
        pcid_allc_mp.dom().contains(pa) ==> pcid_allc_mp.spec_index(pa).inv()
}

pub proof fn pcid_allocator_objects_wf_implies_map_perms_wf(pcid_allc_mp: PcidAllocatorLockedMap)
    requires pcid_allocator_objects_wf(pcid_allc_mp)
    ensures pcid_allc_mp.perms_wf()
{ reveal(pcid_allocator_objects_wf); }

pub proof fn pcid_allocator_objects_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pcid_allocator_objects_wf(pcid_allc_mp),
        pcid_allc_mp.dom().contains(pcid_allc_ptr),
    ensures
        pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
{ reveal(pcid_allocator_objects_wf); }

/// A free PCID has no reservation. Holder/count consistency is checked separately
/// against the matching counter table.
#[verifier::opaque]
pub open spec fn pcid_allocator_reservations_wf(pcid_allc_mp: PcidAllocatorLockedMap) -> bool {
    forall|pa: RwLockPcidAllocatorPtr|
        #![trigger pcid_allc_mp.dom().contains(pa)]
        pcid_allc_mp.dom().contains(pa) ==> {
            &&& pcid_allc_mp.spec_index(pa).view_ghost().wf()
            &&& forall|pcid: Pcid|
                #![trigger pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid)]
                pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid) ==> !pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(pcid)
        }
}

/// pcid_allocator_reservations_wf at one allocator and PCID: the allocator's ghost is well formed and a free PCID is not reserved.
pub proof fn pcid_allocator_reservations_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid)
    requires
        pcid_allocator_reservations_wf(pcid_allc_mp),
        pcid_allc_mp.dom().contains(pcid_allc_ptr),
    ensures
        pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().wf(),
        pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(pcid) ==> !pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.dom().contains(pcid),
{ reveal(pcid_allocator_reservations_wf); }
}
