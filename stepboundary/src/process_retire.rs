#[cfg(verus_keep_ghost)]
use veriflat_kernel_core::kernel::step_boundary_holdings::{cpu_and_page_slots_kept, other_threads_holdings_kept, process_objects_kept};
use veriflat_kernel_core::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

/// If a distinct observer holds the process's page table when the raw removal runs, it loses the owner-rodata guarantee.
pub fn removing_a_process_whose_table_is_held_by_an_observer_breaks_owner_rodata(
    krnl: &mut KernelK, prc_ptr: RwLockProcessPtr, table: RwLockPageTableRoot, Tracked(observer): Tracked<&LocalContext>,
    Tracked(parent_node_perm): Tracked<PointsTo<Node<RwLockProcessPtr>>>, Tracked(lock_perm): Tracked<LockPerm>,
    Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().parent is None ==> typed_lock_map_contains_mode(old(lctx).container_lock_map(), old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container, TypedLockMode::Write),
        old(krnl).prc_mp.spec_index(prc_ptr).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_threads.view().len() == 0,
        parent_node_perm.is_init(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().parent_linkedlist_node.addr() == process_parent_node_addr(prc_ptr),
        parent_node_perm.addr() == old(krnl).prc_mp.spec_index(prc_ptr).view().parent_linkedlist_node.addr(),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        lock_perm.lock_id() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        old(lctx).kernel_view_locking_state() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        observer.thread_id() != old(lctx).thread_id(),
        table == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pagetable,
        typed_lock_maps_aligned(old(krnl), observer),
        typed_lock_map_contains_mode(observer.pagetable_lock_map(), table, TypedLockMode::Write),
    ensures
        !held_owner_rodata_unchanged(*old(krnl), *final(krnl), *observer),
        !other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.remove_process_and_reclaim_4k_page_perm(prc_ptr, Tracked(parent_node_perm), Tracked(lock_perm), Tracked(&mut *lctx));
    assert(!held_owner_rodata_unchanged(*old(krnl), *krnl, *observer)) by { reveal(held_owner_rodata_unchanged); };
    assert(!other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        assert(old(krnl).pt_mp.dom().contains(table)
            && old(krnl).pt_mp.spec_index(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pagetable).locked_by_thread(observer.thread_id())) by {
            old(krnl).pt_mp.typed_lock_map_aligned_write_at(observer.pagetable_lock_map(), observer.thread_id(), table);
        };
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// The final container detach owns every remaining object page and has no dependent process or thread.
pub fn retired_container_remove_with_perm_implies_other_threads_holdings_kept(
    krnl: &mut KernelK, key: RwLockContainerPtr, Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<Container, ReadOnlyNode<ContainerRO>, ContainerGhost, CONTAINER_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(*old(krnl), *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.spec_index(key).wlocked_by(lctx),
        old(krnl).ctn_mp.spec_index(key).view_ghost().owned_processes.view().is_empty(),
        old(krnl).ctn_mp.spec_index(key).view_ghost().owned_threads.view().is_empty(),
        old(krnl).ctn_mp.spec_index(key).view_ghost().owned_indirect_threads.view().is_empty(),
        container_process_wf(old(krnl).ctn_mp, old(krnl).prc_mp),
        container_thread_wf(old(krnl).ctn_mp, old(krnl).thrd_mp),
        forall|p: PageIndex| #![trigger old(krnl).pg_arr.spec_index(p).view().view().owning_container]
            index_valid(NUM_PAGES, p) && !old(krnl).pg_arr.spec_index(p).view().view().is_merged()
                && old(krnl).pg_arr.spec_index(p).view().view().owning_container == key
                ==> old(krnl).pg_arr.spec_index(p).view().wlocked_by_thread(lctx.thread_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    let ret = krnl.ctn_mp.remove_with_perm(key, Tracked(lctx));
    proof {
        let pre = *old(krnl);
        let actor = lctx.thread_id();
        assert(process_objects_kept(pre, *krnl, actor)) by {
            reveal(other_threads_holdings_kept);
            broadcast use container_process_wf_process_at;
            broadcast use container_thread_wf_thread_at;
            broadcast use container_thread_wf_indirect_thread_at;
            broadcast use Seq::lemma_index_contains;
        };
        assert(cpu_and_page_slots_kept(pre, *krnl, actor)) by { reveal(other_threads_holdings_kept); };
        assert(other_threads_holdings_kept(pre, *krnl, actor)) by { reveal(other_threads_holdings_kept); };
    }
    ret
}

}
