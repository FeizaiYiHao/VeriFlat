//! The actual page-table producers in their original permissions.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

/// The borrowed root is written back with its updated window payload and backup.
#[verifier::opaque]
spec fn pagetable_map_insert_4k_wlocked_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, entry: MapEntry, actor: LockThreadId,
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
    &&& b.mapping_4k() == a.mapping_4k().insert(va, entry)
    &&& b.mapping_2m() == a.mapping_2m()
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger a.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && b.kernel_l4_end() <= l4i
            && b.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
}

proof fn pagetable_map_insert_4k_wlocked_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, entry: MapEntry, actor: LockThreadId,
)
    requires
        pagetable_map_insert_4k_wlocked_holdings_eof_transition_framing(pre, post, root, va, entry, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_insert_4k_wlocked_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_insert_4k_wlocked_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_insert_4k_wlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, target_entry: &MapEntry, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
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
        pei_valid(indices.3),
        va_4k_valid(spec_index2va(indices)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_4k_l1(indices.0, indices.1, indices.2, indices.3) is None
            || !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(spec_index2va(indices)),
        mapping_4k_target_valid(target_entry.addr, target_entry.is_io),
        target_entry.present,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_insert_4k_wlocked(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, target_entry, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_insert_4k_wlocked_holdings_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, spec_index2va(indices), *target_entry, old(lctx).thread_id())) by {
            reveal(pagetable_map_insert_4k_wlocked_holdings_eof_transition_framing);
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
            pagetable_map_insert_4k_wlocked_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, spec_index2va(indices), *target_entry, old(lctx).thread_id());
        };
    }
}
/// The borrowed root is written back with its updated window payload and backup.
#[verifier::opaque]
spec fn pagetable_map_insert_2m_wlocked_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, entry: MapEntry, actor: LockThreadId,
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
    &&& b.mapping_2m() == a.mapping_2m().insert(va, entry)
    &&& b.mapping_4k() == a.mapping_4k()
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger a.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && b.kernel_l4_end() <= l4i
            && b.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
}

proof fn pagetable_map_insert_2m_wlocked_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, entry: MapEntry, actor: LockThreadId,
)
    requires
        pagetable_map_insert_2m_wlocked_holdings_eof_transition_framing(pre, post, root, va, entry, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_insert_2m_wlocked_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_insert_2m_wlocked_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_insert_2m_wlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_entry: &MapEntry, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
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
        va_2m_valid(spec_index2va((indices.0, indices.1, indices.2, 0))),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page(target_l2_ptr).entry_lock(indices.2).l1() is None,
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((target_l2_ptr, indices.2)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_2m_l2(indices.0, indices.1, indices.2) is None
            || !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0))),
        mapping_2m_target_valid(target_entry.addr, target_entry.is_io),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).page_closure().contains(target_entry.addr),
        target_entry.present,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_insert_2m_wlocked(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_entry, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_insert_2m_wlocked_holdings_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, spec_index2va((indices.0, indices.1, indices.2, 0)), *target_entry, old(lctx).thread_id())) by {
            reveal(pagetable_map_insert_2m_wlocked_holdings_eof_transition_framing);
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
            pagetable_map_insert_2m_wlocked_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, spec_index2va((indices.0, indices.1, indices.2, 0)), *target_entry, old(lctx).thread_id());
        };
    }
}

}
