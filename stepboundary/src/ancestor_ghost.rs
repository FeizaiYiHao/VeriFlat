//! Check the original held guarantees through the actual process and container tree updates.
use veriflat_kernel_core::*;
#[cfg(verus_keep_ghost)]
use veriflat_kernel_core::kernel::{container_insert_child_into_ancestor_subtree_sets, held_containers_unchanged, held_processes_unchanged};
use veriflat_kernel_core::kernel::process_map_link_new_child;
use vstd::prelude::*;

verus! {
pub fn process_link_preserves_observer_payload(
    prc_mp: &mut ProcessLockedMap, Ghost(observer): Ghost<LocalContext>, Ghost(ancestor): Ghost<RwLockProcessPtr>, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr,
    Ghost(ancestors): Ghost<Seq<RwLockProcessPtr>>, Tracked(lctx): Tracked<&LocalContext>,
    Tracked(parent_lock_perm): Tracked<&LockPerm>, Tracked(child_lock_perm): Tracked<&LockPerm>,
)
    requires
        process_perms_wf(*old(prc_mp)),
        old(prc_mp).dom().contains(parent_ptr),
        old(prc_mp).dom().contains(child_ptr),
        parent_ptr != child_ptr,
        old(prc_mp).typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.process_lock_map(), parent_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), child_ptr, TypedLockMode::Write),
        parent_lock_perm.state() is WriteLock,
        parent_lock_perm.thread_id() == lctx.thread_id(),
        parent_lock_perm.lock_id() == old(prc_mp).spec_index(parent_ptr).locking_thread()->Write_lock_id,
        child_lock_perm.state() is WriteLock,
        child_lock_perm.thread_id() == lctx.thread_id(),
        child_lock_perm.lock_id() == old(prc_mp).spec_index(child_ptr).locking_thread()->Write_lock_id,
        old(prc_mp).spec_index(child_ptr).view().parent_linkedlist_node.is_init(),
        !old(prc_mp).spec_index(parent_ptr).view().children.view().contains(child_ptr),
        old(prc_mp).spec_index(parent_ptr).view().children.view().len() < usize::MAX,
        ancestors == old(prc_mp).spec_index(child_ptr).view().uppertree_seq.view(),
        ancestors.to_set().subset_of(old(prc_mp).dom()),
        ancestors.no_duplicates(),
        !ancestors.to_set().contains(child_ptr),
        observer.thread_id() != lctx.thread_id(),
        old(prc_mp).typed_lock_map_aligned(observer.process_lock_map(), observer.thread_id()),
    ensures
        held_processes_unchanged(*old(prc_mp), *final(prc_mp), &observer),
        observer.process_lock_map().dom().contains(ancestor)
            && ancestors.to_set().contains(ancestor) && !old(prc_mp).spec_index(ancestor).view_ghost().subtree_set.view().contains(child_ptr)
            ==> final(prc_mp).spec_index(ancestor).view_ghost() != old(prc_mp).spec_index(ancestor).view_ghost(),
{
    process_map_link_new_child(prc_mp, parent_ptr, child_ptr, Ghost(ancestors), Tracked(lctx), Tracked(parent_lock_perm), Tracked(child_lock_perm));
    proof {
        assert(held_processes_unchanged(*old(prc_mp), *prc_mp, &observer)) by {
            reveal(LockedMap::typed_lock_map_aligned);
        };
    }
}

pub proof fn container_ancestor_insert_preserves_observer_payload(
    tracked ctn_mp: &mut ContainerLockedMap, ancestors: Seq<RwLockContainerPtr>, child: RwLockContainerPtr, ancestor: RwLockContainerPtr, actor: LocalContext, observer: LocalContext,
)
    requires
        old(ctn_mp).perms_wf(),
        ancestors.to_set().subset_of(old(ctn_mp).dom()),
        ancestors.no_duplicates(),
        !ancestors.to_set().contains(child),
        old(ctn_mp).typed_lock_map_aligned(actor.container_lock_map(), actor.thread_id()),
        old(ctn_mp).typed_lock_map_aligned(observer.container_lock_map(), observer.thread_id()),
        actor.thread_id() != observer.thread_id(),
    ensures
        held_containers_unchanged(*old(ctn_mp), *final(ctn_mp), &observer),
        observer.container_lock_map().dom().contains(ancestor)
            && ancestors.to_set().contains(ancestor) && !old(ctn_mp).spec_index(ancestor).view_ghost().subtree_set.view().contains(child)
            ==> final(ctn_mp).spec_index(ancestor).view_ghost() != old(ctn_mp).spec_index(ancestor).view_ghost(),
{
    container_insert_child_into_ancestor_subtree_sets(ctn_mp, ancestors, child, actor.container_lock_map(), actor.thread_id());
    assert(held_containers_unchanged(*old(ctn_mp), *ctn_mp, &observer)) by { reveal(LockedMap::typed_lock_map_aligned); };
}
}
