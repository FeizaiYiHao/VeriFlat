use vstd::prelude::*;
use crate::*;

verus! {
/// Container owned_prcs and process owning_ctn agree; a non-empty container owns its root process.
#[verifier::opaque]
pub open spec fn container_process_wf(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap) -> bool {
    // Container -> processes.
    &&& forall|c: RwLockContainerPtr|
        #![trigger ctn_mp.spec_index(c).view().root_prc]
        #![trigger ctn_mp.spec_index(c).view_ghost().owned_prcs]
        ctn_mp.dom().contains(c) ==> {
            let owned = ctn_mp.spec_index(c).view_ghost().owned_prcs.view();
            let root_prc_ptr = ctn_mp.spec_index(c).view().root_prc;
            // a container that owns no process is write-held
            &&& owned.is_empty() ==> ctn_mp.spec_index(c).wlocked()
            &&& !owned.is_empty() ==> owned.contains(root_prc_ptr)
            // a container whose root process is not removed still has it
            &&& !ctn_mp.spec_index(c).view().root_prc_removed.view() ==> prc_mp.dom().contains(root_prc_ptr) && prc_mp.spec_index(root_prc_ptr).view_rodata().view().owning_ctn == c
            &&& owned.subset_of(prc_mp.dom())
            // a zombie container still owns its root, which is a zombie
            &&& ctn_mp.spec_index(c).view().zombie ==> owned.contains(root_prc_ptr) && prc_mp.spec_index(root_prc_ptr).view().zombie
        }
    &&& forall|c: RwLockContainerPtr, p: RwLockProcessPtr|
        #![trigger ctn_mp.spec_index(c).view_ghost().owned_prcs.view().contains(p)]
        ctn_mp.dom().contains(c)
            && ctn_mp.spec_index(c).view_ghost().owned_prcs.view().contains(p)
            ==>
            prc_mp.spec_index(p).view_rodata().view().owning_ctn == c
    // Process -> container.
    &&& forall|p: RwLockProcessPtr|
        #![trigger prc_mp.dom().contains(p), prc_mp.spec_index(p).view_rodata().view().owning_ctn]
        prc_mp.dom().contains(p) ==> {
            let ctn_ptr = prc_mp.spec_index(p).view_rodata().view().owning_ctn;
            &&& ctn_mp.dom().contains(ctn_ptr)
            &&& ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(p)
            &&& ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == prc_mp.spec_index(p).view_rodata().view().ctn_depth
            // a container that still has a process has not removed its root process
            &&& !ctn_mp.spec_index(ctn_ptr).view().root_prc_removed.view()
        }
}

pub proof fn container_process_wf_process_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, prc_ptr: RwLockProcessPtr)
    requires
        container_process_wf(ctn_mp, prc_mp),
    ensures
        prc_mp.dom().contains(prc_ptr) ==> ({
            let ctn_ptr = prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn;
            &&& ctn_mp.dom().contains(ctn_ptr)
            &&& ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)
            &&& ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == prc_mp.spec_index(prc_ptr).view_rodata().view().ctn_depth
            &&& !ctn_mp.spec_index(ctn_ptr).view().root_prc_removed.view()
        }),
{ reveal(container_process_wf); }

pub proof fn container_process_wf_container_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr)
    requires
        container_process_wf(ctn_mp, prc_mp),
    ensures
        ctn_mp.dom().contains(ctn_ptr) ==> ({
            &&& ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().subset_of(prc_mp.dom())
            &&& ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr) ==> prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr
        }),
{ reveal(container_process_wf); }

/// Container `ctn_ptr` owning a process owns its root process, which is in the process map.
pub proof fn container_process_wf_root_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, ctn_ptr: RwLockContainerPtr)
    requires
        container_process_wf(ctn_mp, prc_mp),
        ctn_mp.dom().contains(ctn_ptr),
    ensures
        !ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty() ==> {
            &&& prc_mp.dom().contains(ctn_mp.spec_index(ctn_ptr).view().root_prc)
            &&& ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(ctn_mp.spec_index(ctn_ptr).view().root_prc)
        },
        !ctn_mp.spec_index(ctn_ptr).view().root_prc_removed.view() ==> {
            &&& prc_mp.dom().contains(ctn_mp.spec_index(ctn_ptr).view().root_prc)
            &&& prc_mp.spec_index(ctn_mp.spec_index(ctn_ptr).view().root_prc).view_rodata().view().owning_ctn == ctn_ptr
        },
{ reveal(container_process_wf); }

/// The root container owns its root process: container_objects_wf and container_process_wf at the root container, which
/// container_root_wf, container_children_parent_wf and container_kill_mark_wf keep unmarked.
pub proof fn container_process_wf_root_container_at(rt_ctn: RwLockContainerPtr, ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap)
    requires
        container_objects_wf(ctn_mp),
        container_root_wf(rt_ctn, ctn_mp),
        container_children_parent_wf(rt_ctn, ctn_mp),
        container_kill_mark_wf(ctn_mp, prc_mp),
        container_process_wf(ctn_mp, prc_mp),
    ensures ctn_mp.spec_index(rt_ctn).view_ghost().owned_prcs.view().contains(ctn_mp.spec_index(rt_ctn).view().root_prc),
{
    reveal(container_root_wf); reveal(container_children_parent_wf); container_objects_wf_at(ctn_mp, rt_ctn); container_kill_mark_wf_at(ctn_mp, prc_mp, rt_ctn);
    container_process_wf_root_at(ctn_mp, prc_mp, rt_ctn); container_process_wf_process_at(ctn_mp, prc_mp, ctn_mp.spec_index(rt_ctn).view().root_prc);
}

/// Each container's processes are empty or a well-formed tree at its root process.
#[verifier::opaque]
pub open spec fn container_process_tree_wf(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap) -> bool
    recommends
        container_process_wf(ctn_mp, prc_mp),
{
    &&& forall|c: RwLockContainerPtr|
        #![trigger ctn_mp.spec_index(c).view().root_prc]
        #![trigger ctn_mp.spec_index(c).view_ghost().owned_prcs]
        ctn_mp.dom().contains(c)
            ==> ctn_mp.spec_index(c).view_ghost().owned_prcs.view().is_empty()
            || process_tree_wf(ctn_mp.spec_index(c).view().root_prc, ctn_mp.spec_index(c).view_ghost().owned_prcs.view(), prc_mp)
}

/// Container `ctn_ptr`'s process tree is empty or well formed.
pub proof fn container_process_tree_wf_at(ctn_mp: ContainerLockedMap, prc_mp: ProcessLockedMap, ctn_ptr: RwLockContainerPtr)
    requires
        container_process_tree_wf(ctn_mp, prc_mp),
        ctn_mp.dom().contains(ctn_ptr),
    ensures
        ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()
            || process_tree_wf(ctn_mp.spec_index(ctn_ptr).view().root_prc, ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view(), prc_mp),
{ reveal(container_process_tree_wf); }
} // verus!
