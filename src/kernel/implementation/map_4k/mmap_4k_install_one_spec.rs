use vstd::prelude::*;
use crate::*;

verus! {
/// The process invariants at a live thread: its process is present, not a zombie, and neither emptied nor in the Zombie state.
pub(super) proof fn install_one_thread_process_wf_at(krnl: KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        krnl.inv(),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        !thread_is_dangling(krnl.thrd_mp.spec_index(thrd_ptr)) && !krnl.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
    ensures
        ({
            let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
            &&& krnl.prc_mp.dom().contains(prc_ptr) && !krnl.prc_mp.spec_index(prc_ptr).view().zombie
            &&& !(krnl.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(krnl.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)
        }),
{
    let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
    process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
}

/// The page-table invariants at one present table: its object invariant and the whole table's well-formedness.
pub(super) proof fn install_one_pagetable_wf_at(krnl: KernelK, pt_ptr: RwLockPageTableRoot)
    requires
        krnl.inv(),
        krnl.pt_mp.dom().contains(pt_ptr),
    ensures
        krnl.pt_mp.spec_index(pt_ptr).inv() && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt_ptr).wf(),
{
    pagetable_objects_wf_at(krnl.pt_mp, pt_ptr); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt_ptr);
}
}
