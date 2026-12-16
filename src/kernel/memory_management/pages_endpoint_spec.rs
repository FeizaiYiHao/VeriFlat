use vstd::prelude::*;
use crate::*;

verus! {
/// Every endpoint sits on an AsEndpoint page. The converse follows from page_object_owner_wf (page_object_owner_wf_object_at).
#[verifier::opaque]
pub open spec fn endpoint_pages_wf(edp_mp: EndpointLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|e: RwLockEndpointPtr|
        #![trigger pg_arr.spec_index(page_ptr2page_index(e))]
        #![trigger edp_mp.dom().contains(e)]
        edp_mp.dom().contains(e)
            ==>
            page_ptr_valid(e)
            && (pg_arr.spec_index(page_ptr2page_index(e)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint })
}

/// Page `edp_ptr` is an endpoint only if it is a valid page marked as an endpoint page.
pub proof fn endpoint_pages_wf_page_at(ep_mp: EndpointLockedMap, pg_arr: PageLockedArray, edp_ptr: RwLockEndpointPtr)
    requires endpoint_pages_wf(ep_mp, pg_arr),
    ensures
        ep_mp.dom().contains(edp_ptr)
            ==> page_ptr_valid(edp_ptr)
            && (pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }),
{ reveal(endpoint_pages_wf); }
}
