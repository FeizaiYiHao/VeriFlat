use vstd::prelude::*;
use crate::*;

verus! {
/// Closes `inv()` after an endpoint write lock or unlock: only the target entry's lock state moved.
pub(super) proof fn endpoint_lock_op_eof(pre: KernelK, post: KernelK, edp_ptr: RwLockEndpointPtr)
    requires
        pre.inv(),
        pre.edp_mp.dom().contains(edp_ptr),
        post == (KernelK { edp_mp: post.edp_mp, ..pre }),
        post.edp_mp.perms_wf(),
        post.edp_mp.unchanged_except(&pre.edp_mp, edp_ptr),
        post.edp_mp.spec_index(edp_ptr).inv(),
        post.edp_mp.spec_index(edp_ptr).view() == pre.edp_mp.spec_index(edp_ptr).view(),
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); lock_op_implies_endpoint_objects_wf_preserved_forall(); };
    assert(post.memory_management_inv()) by { endpoint_invariant_fields_unchanged_implies_endpoint_pages_wf_preserved_forall(); };
    assert(post.process_management_inv()) by {
        endpoint_invariant_fields_unchanged_implies_container_endpoint_wf_preserved_forall();
        thread_endpoint_descriptors_wf_preserved_for_endpoint_fields();
        endpoint_invariant_fields_unchanged_implies_thread_endpoint_queue_wf_preserved_forall();
        container_thread_endpoint_wf_preserved_for_endpoint_fields();
    };
}
} // verus!
