//! Actual L1 hide with the actor's whole-root write permission.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// Hide the selected L1 link while retaining the window lock and refreshing the root backup.
#[verifier::opaque]
spec fn pagetable_map_hide_l1_page_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr,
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
    &&& b.page_closure() == a.page_closure()
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.lower.l1_rev_map == a.lower.l1_rev_map
    &&& b.lower.l2_perms.dom() == a.lower.l2_perms.dom()
    &&& b.lower.l2_entry(target_l2_ptr, indices.2)
        == (PageEntry { addr: target_l1_ptr, perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: true } })
    &&& b.lower.l2_entry_hides_l1(target_l2_ptr, indices.2)
    &&& b.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is None
    &&& b.spec_nonempty_l2(indices.0, indices.1, indices.2)
        == Some(b.lower.l2_entry(target_l2_ptr, indices.2))
    &&& forall|p: PageMapPtr, i: L2Index| #![trigger b.lower.l2_page(p).entry_lock(i).l1()]
        a.lower.l2_perms.dom().contains(p) && (p, i) != (target_l2_ptr, indices.2)
            ==> b.lower.l2_page(p).entry_lock(i).l1() == a.lower.l2_page(p).entry_lock(i).l1()
    &&& forall|p: PageMapPtr, i: L2Index| #![trigger b.lower.l2_entry(p, i)]
        (p, i) != (target_l2_ptr, indices.2) ==> b.lower.l2_entry(p, i) == a.lower.l2_entry(p, i)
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

proof fn pagetable_map_hide_l1_page_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr,
    actor: LockThreadId,
)
    requires
        pagetable_map_hide_l1_page_holdings_eof_transition_framing(pre, post, root, indices, target_l2_ptr, target_l1_ptr, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_hide_l1_page_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_hide_l1_page_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_hide_l1_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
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
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        forall|l1i: L1Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(spec_index2va((indices.0, indices.1, indices.2, l1i)))]
            pei_valid(l1i) ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(spec_index2va((indices.0, indices.1, indices.2, l1i))),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_hide_l1_page(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_hide_l1_page_holdings_eof_transition_framing(
            *old(krnl), *krnl, pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, old(lctx).thread_id(),
        )) by {
            reveal(pagetable_map_hide_l1_page_holdings_eof_transition_framing);
        };
        pagetable_map_hide_l1_page_eof_implies_other_threads_holdings_kept(
            section_start, *old(krnl), *krnl, pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, old(lctx).thread_id(),
        );
    }
}

}
