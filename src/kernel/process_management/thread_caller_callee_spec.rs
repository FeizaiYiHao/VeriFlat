use vstd::prelude::*;
use crate::*;

verus! {
/// Every active synchronous call is represented twice: the waiting caller points to its callee, and the callee points back to that
/// caller. Call and reply stay in one container so reply can hand over the CPU directly. A callee is one call level below a live
/// caller and at a positive level below a dangling one.
#[verifier::opaque]
pub open spec fn thread_caller_callee_wf(thrd_mp: ThreadLockedMap) -> bool {
    // Caller -> callee.
    &&& forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).view().callee]
        thrd_mp.dom().contains(t)
            && thrd_mp.spec_index(t).view().callee is Some
            ==> {
                let callee_thrd_ptr = thrd_mp.spec_index(t).view().callee->Some_0;
                &&& thrd_mp.dom().contains(callee_thrd_ptr)
                &&& thrd_mp.spec_index(callee_thrd_ptr).view().caller == Some(t)
            }
    // Callee -> caller.
    &&& forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).view().caller]
        thrd_mp.dom().contains(t)
            && thrd_mp.spec_index(t).view().caller is Some
            ==> {
                let caller_thrd_ptr = thrd_mp.spec_index(t).view().caller->Some_0;
                let caller = thrd_mp.spec_index(caller_thrd_ptr).view();
                &&& thrd_mp.dom().contains(caller_thrd_ptr)
                &&& caller_thrd_ptr != t
                &&& caller.callee == Some(t)
                &&& caller.owning_ctn == thrd_mp.spec_index(t).view().owning_ctn
                &&& !(caller.state is DANGLING) ==> thrd_mp.spec_index(t).view().call_depth.view() == caller.call_depth.view() + 1
                &&& caller.state is DANGLING ==> thrd_mp.spec_index(t).view().call_depth.view() >= 1
            }
}

pub proof fn thread_caller_callee_wf_at(thrd_mp: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_caller_callee_wf(thrd_mp),
        thread_objects_wf(thrd_mp),
    ensures
        thrd_mp.dom().contains(thrd_ptr) && thrd_mp.spec_index(thrd_ptr).view().callee is Some ==> ({
            let callee_ptr = thrd_mp.spec_index(thrd_ptr).view().callee.unwrap();
            &&& thrd_mp.dom().contains(callee_ptr)
            &&& thrd_ptr != callee_ptr
            &&& thrd_mp.spec_index(thrd_ptr).view().state.is_reply_waiting()
            &&& thrd_mp.spec_index(callee_ptr).view().caller == Some(thrd_ptr)
            &&& thrd_mp.spec_index(thrd_ptr).view().owning_ctn == thrd_mp.spec_index(callee_ptr).view().owning_ctn
        }),
        thrd_mp.dom().contains(thrd_ptr) && thrd_mp.spec_index(thrd_ptr).view().caller is Some ==> ({
            let caller_ptr = thrd_mp.spec_index(thrd_ptr).view().caller.unwrap();
            let caller = thrd_mp.spec_index(caller_ptr).view();
            &&& thrd_mp.dom().contains(caller_ptr)
            &&& caller_ptr != thrd_ptr
            &&& caller.state.is_reply_waiting()
            &&& caller.callee == Some(thrd_ptr)
            &&& caller.owning_ctn == thrd_mp.spec_index(thrd_ptr).view().owning_ctn
            &&& !(caller.state is DANGLING) ==> thrd_mp.spec_index(thrd_ptr).view().call_depth.view() == caller.call_depth.view() + 1
            &&& caller.state is DANGLING ==> thrd_mp.spec_index(thrd_ptr).view().call_depth.view() >= 1
        }),
{ reveal(thread_caller_callee_wf); reveal(thread_objects_wf); }
} // verus!
