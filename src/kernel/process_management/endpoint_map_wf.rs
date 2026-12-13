use vstd::prelude::*;
use crate::*;

verus! {
/// The endpoint map's permissions are well formed and every endpoint satisfies its own invariant.
#[verifier::opaque]
pub open spec fn endpoint_objects_wf(edp_mp: EndpointLockedMap) -> bool {
    &&& edp_mp.perms_wf()
    &&& forall|e: RwLockEndpointPtr|
        #![trigger edp_mp.dom().contains(e)]
        edp_mp.dom().contains(e) ==> edp_mp.spec_index(e).inv()
}

pub proof fn endpoint_objects_wf_at(ep_mp: EndpointLockedMap, edp_ptr: RwLockEndpointPtr)
    requires
        endpoint_objects_wf(ep_mp),
        ep_mp.dom().contains(edp_ptr),
    ensures
        ep_mp.view().spec_index(edp_ptr).is_init(),
        ep_mp.view().spec_index(edp_ptr).addr() == edp_ptr,
        ep_mp.spec_index(edp_ptr).inv(),
        ep_mp.spec_index(edp_ptr).is_init(),
        ep_mp.spec_index(edp_ptr).view().inv(),
{ reveal(endpoint_objects_wf); }

pub proof fn endpoint_objects_wf_implies_map_perms_wf(ep_mp: EndpointLockedMap)
    requires endpoint_objects_wf(ep_mp)
    ensures ep_mp.perms_wf()
{ reveal(endpoint_objects_wf); }
}
