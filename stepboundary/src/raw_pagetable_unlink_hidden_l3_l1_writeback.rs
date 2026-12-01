//! Actual hidden L1 unlink below a hidden L3 link with the actor's whole-root write permission.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

/// Return the detached L1 permission, clear its L2 slot, and refresh the root backup.
#[verifier::opaque]
spec fn pagetable_map_unlink_hidden_l3_l1_page_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l2_p: PageMapPtr, l1_p: PageMapPtr, returned: PointsTo<PageMap>,
    actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == b.lower
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher == a.higher
    &&& b.page_closure() == a.page_closure().remove(l1_p)
    &&& b.lower.l1_rev_map == a.lower.l1_rev_map.remove(l1_p)
    &&& b.lower.l2_perms.dom() == a.lower.l2_perms.dom()
    &&& b.lower.l2_entry(l2_p, indices.2).is_empty()
    &&& b.lower.l2_page(l2_p).entry_lock(indices.2).l1() is None
    &&& returned.addr() == l1_p
    &&& returned.is_init()
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.spec_nonempty_l2(indices.0, indices.1, indices.2) is None
    &&& forall|p: PageMapPtr, i: L2Index| #![trigger b.lower.l2_entry(p, i)]
        (p, i) != (l2_p, indices.2) ==> b.lower.l2_entry(p, i) == a.lower.l2_entry(p, i)
    &&& forall|p: PageMapPtr, i: L2Index| #![trigger b.lower.l2_owner(p, i)]
        b.lower.l2_owner(p, i) == a.lower.l2_owner(p, i)
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.mapping_1g() == a.mapping_1g()
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            ==> b.window_locked_by_thread(l4i, l3i, l2i, t)
                == a.window_locked_by_thread(l4i, l3i, l2i, t)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger a.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && b.kernel_l4_end() <= l4i
            && b.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
}

proof fn pagetable_map_unlink_hidden_l3_l1_page_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l2_p: PageMapPtr, l1_p: PageMapPtr, returned: PointsTo<PageMap>,
    actor: LockThreadId,
)
    requires
        pagetable_map_unlink_hidden_l3_l1_page_holdings_eof_transition_framing(pre, post, root, indices, l2_p, l1_p, returned, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_unlink_hidden_l3_l1_page_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_unlink_hidden_l3_l1_page_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_unlink_hidden_l3_l1_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, l2_p: PageMapPtr, l1_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PointsTo<PageMap>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_typed_lock_map_aligned(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(lctx).pagetable_window_lock_map(), old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        pagetable_lower_backup_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_table_stale_cpus_only_when_write_locked(old(krnl).pt_mp),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        page_mappings_pagetable_wf(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(krnl).pg_arr),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i),
        pei_valid(l3i),
        pei_valid(l2i),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i)->0.addr == l2_p,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(l4i, l3i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page(l2_p).entry_lock(l2i).l1() is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry(l2_p, l2i).addr == l1_p,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(l2_p, l2i) is None,
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((l2_p, l2i)),
        forall|i1: L1Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_4k_l1(l4i, l3i, l2i, i1)] pei_valid(i1)
            ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_4k_l1(l4i, l3i, l2i, i1) is None,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = pagetable_map_unlink_hidden_l3_l1_page(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, l4i, l3i, l2i, l2_p, l1_p, &krnl.pg_arr, Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_unlink_hidden_l3_l1_page_holdings_eof_transition_framing(
            *old(krnl), *krnl, pagetable_ptr, (l4i, l3i, l2i), l2_p, l1_p, ret.view(), old(lctx).thread_id(),
        )) by {
            reveal(pagetable_map_unlink_hidden_l3_l1_page_holdings_eof_transition_framing);
        };
        pagetable_map_unlink_hidden_l3_l1_page_eof_implies_other_threads_holdings_kept(
            section_start, *old(krnl), *krnl, pagetable_ptr, (l4i, l3i, l2i), l2_p, l1_p, ret.view(), old(lctx).thread_id(),
        );
    }
    ret
}
}
