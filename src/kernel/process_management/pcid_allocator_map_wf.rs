use vstd::prelude::*;
use crate::*;

verus! {
/// The PCID allocator map's permissions are well formed and every PCID allocator satisfies its own invariant.
#[verifier::opaque]
pub open spec fn pcid_allocator_perms_wf(pcid_allc_mp: PcidAllocatorLockedMap) -> bool {
    &&& pcid_allc_mp.perms_wf()
    &&& forall|pa: RwLockPcidAllocatorPtr|
        #![trigger pcid_allc_mp.dom().contains(pa)]
        pcid_allc_mp.dom().contains(pa) ==> pcid_allc_mp.spec_index(pa).inv()
}

pub proof fn pcid_allocator_perms_wf_implies_map_perms_wf(pcid_allc_mp: PcidAllocatorLockedMap)
    requires pcid_allocator_perms_wf(pcid_allc_mp)
    ensures pcid_allc_mp.perms_wf()
{ reveal(pcid_allocator_perms_wf); }

pub proof fn pcid_allocator_perms_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pcid_allocator_perms_wf(pcid_allc_mp),
        pcid_allc_mp.dom().contains(pcid_allc_ptr),
    ensures
        pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
{ reveal(pcid_allocator_perms_wf); }

/// Each allocator's ghost part is well formed and its free stack holds exactly the nonzero PCIDs that have no holder and
/// no reservation.
#[verifier::opaque]
pub open spec fn pcid_allocator_free_stack_wf(pcid_allc_mp: PcidAllocatorLockedMap) -> bool {
    forall|pa: RwLockPcidAllocatorPtr|
        #![trigger pcid_allc_mp.dom().contains(pa)]
        pcid_allc_mp.dom().contains(pa) ==> {
            &&& pcid_allc_mp.spec_index(pa).view_ghost().wf()
            &&& forall|pcid: Pcid| #![trigger pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid)]
                pcid_valid(pcid) ==> (pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid) <==> {
                    &&& pcid != KERNEL_DEFAULT_PCID
                    &&& pcid_allc_mp.spec_index(pa).view_ghost().holders[pcid as int].is_empty()
                    &&& !pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(pcid)
                })
        }
}

/// Allocator `pcid_allc_ptr`'s ghost part is well formed and its free stack holds `pcid` exactly when `pcid` is free.
pub proof fn pcid_allocator_free_stack_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid)
    requires
        pcid_allocator_free_stack_wf(pcid_allc_mp),
        pcid_allc_mp.dom().contains(pcid_allc_ptr),
    ensures
        pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().wf(),
        pcid_valid(pcid) ==> (pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(pcid) <==> {
            &&& pcid != KERNEL_DEFAULT_PCID
            &&& pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().holders[pcid as int].is_empty()
            &&& !pcid_allc_mp.spec_index(pcid_allc_ptr).view_ghost().reserved.dom().contains(pcid)
        }),
{ reveal(pcid_allocator_free_stack_wf); }
}
