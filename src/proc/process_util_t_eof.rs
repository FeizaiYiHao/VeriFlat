use vstd::prelude::*;
verus! {
use crate::*;

/// EOF closure of `retype_page_to_process_and_insert`: inserting the write-held process `pg_ptr` keeps `process_objects_wf`.
pub(super) proof fn retype_page_to_process_and_insert_eof(pre: ProcessLockedMap, post: ProcessLockedMap, pg_ptr: RwLockProcessPtr, process_value: Process, rodata: ReadOnlyNode<ProcessRO>, process_ghost: ProcessGhost)
    requires
        process_value.inv(),
        process_value.children.view().no_duplicates(),
        !process_value.children.view().contains(pg_ptr),
        process_value.uppertree_seq.view().no_duplicates(),
        process_value.uppertree_seq.view().len() == rodata.view().depth,
        process_value.parent_linkedlist_node.addr() == process_parent_node_addr(pg_ptr),
        rodata.view().pt_ptr == process_value.pt_ptr,
        rodata.view().pcid == process_value.pcid,
        rodata.view().it_ptr == process_value.it_ptr,
        (process_value.it_ptr is Some) == (rodata.view().iommu_cr3 is Some),
        post.perms_wf(),
        post.dom() =~= pre.dom().insert(pg_ptr),
        forall|ptr: RwLockProcessPtr|
            #![trigger post.spec_index(ptr)]
            #![trigger pre.spec_index(ptr)]
            #![trigger pre.dom().contains(ptr)]
            #![trigger post.dom().contains(ptr)]
            pre.dom().contains(ptr) ==> post.spec_index(ptr) == pre.spec_index(ptr),
        post.spec_index(pg_ptr).is_init(),
        post.spec_index(pg_ptr).locking_thread() is Write,
        post.spec_index(pg_ptr).view() == process_value,
        post.spec_index(pg_ptr).view_rodata() == rodata,
        post.spec_index(pg_ptr).view_ghost() == process_ghost,
    ensures process_objects_wf(pre) ==> process_objects_wf(post),
{ reveal(process_objects_wf); }

/// EOF closure of `remove_process_and_reclaim_4k_page_perm`: removing process `prc_ptr` keeps `process_objects_wf`.
pub(super) proof fn remove_process_and_reclaim_4k_page_perm_eof(pre: ProcessLockedMap, post: ProcessLockedMap, prc_ptr: RwLockProcessPtr)
    requires
        post.perms_wf(),
        post.dom() =~= pre.dom().remove(prc_ptr),
        forall|p: RwLockProcessPtr| #![trigger post.spec_index(p)] post.dom().contains(p) ==> post.spec_index(p) == pre.spec_index(p),
    ensures process_objects_wf(pre) ==> process_objects_wf(post),
{ reveal(process_objects_wf); }
} // verus!
