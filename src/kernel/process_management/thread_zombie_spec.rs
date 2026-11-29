use vstd::prelude::*;
use crate::*;

verus! {
// Proof dependencies (confirmed): process_thread_wf and container_thread_wf (a zombie's process and container are in their maps).
/// A zombie thread waits for the killer that reclaims it: its container is being killed when its process is the container's root
/// process, of depth 0, and its process is being killed otherwise.
#[verifier::opaque]
pub open spec fn thread_zombie_wf(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, thrd_mp: ThreadLockedMap) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t)]
        thrd_mp.dom().contains(t) && thrd_mp.spec_index(t).view().state is ZOMBIE ==> {
            let thread = thrd_mp.spec_index(t).view();
            if thread.process_depth == 0 { ctn_mp.spec_index(thread.owning_container).being_killed() } else { prc_mp.spec_index(thread.owning_proc).being_killed() }
        }
}
} // verus!
