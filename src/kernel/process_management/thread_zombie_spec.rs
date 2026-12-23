use vstd::prelude::*;
use crate::*;

verus! {
// Proof dependencies (confirmed): process_thread_wf and container_thread_wf where a thread becomes a zombie (their point lemmas) and
// where a container root is published or a process or container is retired.
/// A zombie thread waits for the killer that reclaims it: its container is being killed when its process is the container's root
/// process, of depth 0, and its process is being killed otherwise.
#[verifier::opaque]
pub open spec fn thread_zombie_wf(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, thrd_mp: ThreadLockedMap) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).view().state]
        thrd_mp.dom().contains(t)
            && thrd_mp.spec_index(t).view().state is ZOMBIE
            ==> {
                let thread = thrd_mp.spec_index(t).view();
                // Its container and its process are in their maps (container_thread_wf and process_thread_wf state it too).
                &&& ctn_mp.dom().contains(thread.owning_ctn)
                &&& prc_mp.dom().contains(thread.owning_prc)
                // Its container is being killed if its process is the root process (depth 0), else its process is.
                &&& if thread.prc_depth == 0 { ctn_mp.spec_index(thread.owning_ctn).being_killed() } else { prc_mp.spec_index(thread.owning_prc).being_killed() }
            }
}
} // verus!
