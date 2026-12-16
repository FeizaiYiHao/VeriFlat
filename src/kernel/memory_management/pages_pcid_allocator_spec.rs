use vstd::prelude::*;
use crate::*;

verus! {
/// Every PCID allocator sits on an AsPcidAllocator page. The converse follows from page_object_owner_wf (page_object_owner_wf_object_at).
#[verifier::opaque]
pub open spec fn pcid_allocator_pages_wf(pcid_allc_mp: PcidAllocatorLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|pa: RwLockPcidAllocatorPtr|
        #![trigger pcid_allc_mp.dom().contains(pa)]
        pcid_allc_mp.dom().contains(pa)
            ==>
            page_ptr_valid(pa)
            && (pg_arr.spec_index(page_ptr2page_index(pa)).view().view().state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator })
}

pub proof fn pcid_allocator_pages_wf_at(pcid_allc_mp: PcidAllocatorLockedMap, pg_arr: PageLockedArray, pcid_allc_ptr: RwLockPcidAllocatorPtr)
    requires pcid_allocator_pages_wf(pcid_allc_mp, pg_arr)
    ensures
        pcid_allc_mp.dom().contains(pcid_allc_ptr)
            ==> page_ptr_valid(pcid_allc_ptr) && (pg_arr.spec_index(page_ptr2page_index(pcid_allc_ptr)).view().view().state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }),
{ reveal(pcid_allocator_pages_wf); }
}
