use vstd::prelude::*;
use crate::*;

verus! {
/// Container `owner` at depth `depth > 0` of thread `thrd_ptr`'s ancestor chain has its parent, one level up, as the chain's previous entry.
pub(crate) proof fn refund_unmap_4k_quota_owner_at_depth_implies_parent_is_previous_chain_entry(krnl: KernelK, thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, depth: usize)
    requires
        krnl.inv(),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.ctn_mp.dom().contains(owner),
        krnl.ctn_mp.spec_index(owner).view_rodata().view().depth == depth,
        0 < depth <= krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth,
        if depth == krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth { owner == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn }
        else { krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth as int) == owner },
    ensures
        ({
            let parent = krnl.ctn_mp.spec_index(owner).view_rodata().view().parent;
            &&& parent is Some
            &&& krnl.ctn_mp.dom().contains(parent.unwrap())
            &&& krnl.ctn_mp.spec_index(parent.unwrap()).view_rodata().view().depth == depth - 1
            &&& krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth as int - 1) == parent.unwrap()
        }),
{
    let ctn_mp = krnl.ctn_mp;
    let thread_ctn = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
    let parent = ctn_mp.spec_index(owner).view_rodata().view().parent.unwrap();
    container_thread_wf_uppertree_at(ctn_mp, krnl.thrd_mp, thrd_ptr);
    container_thread_wf_thread_at(ctn_mp, krnl.thrd_mp, thrd_ptr);
    container_root_wf_at(krnl.rt_ctn, ctn_mp, owner);
    container_children_parent_wf_parent_at(krnl.rt_ctn, ctn_mp, owner);
    container_children_parent_wf_at(krnl.rt_ctn, ctn_mp, parent, owner);
    container_uppertree_seq_parent_wf_at(krnl.rt_ctn, ctn_mp, owner);
    if depth != krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth {
        container_objects_wf_at(ctn_mp, thread_ctn);
        container_uppertree_seq_wf_at(krnl.rt_ctn, ctn_mp, thread_ctn, owner);
    }
}
}
