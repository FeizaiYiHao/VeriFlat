//! Complete writeback summaries and closure before the exclusive actor refreshes its lower backup.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

#[verifier::opaque]
pub(super) open spec fn raw_pagetable_hide_l1_page_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l1: PageMapPtr, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_mp.spec_index(root).view().lower_backup.view()
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) && peer != root ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher == a.higher
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.lower.l2_entry_hides_l1(b.window_l2_page(indices.0, indices.1), indices.2) && b.lower.l2_entry(b.window_l2_page(indices.0, indices.1), indices.2).addr == l1
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(i4, i3, i2, t)]
        #![trigger b.window_locked_by_thread(i4, i3, i2, t)]
        a.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2)
            ==> b.window_locked_by_thread(i4, i3, i2, t) == (a.window_locked_by_thread(i4, i3, i2, t))
}

pub(super) proof fn raw_pagetable_hide_l1_page_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l1: PageMapPtr, actor: LockThreadId,
)
    requires
        raw_pagetable_hide_l1_page_eof_transition_framing(pre, post, root, indices, l1, actor),
        pagetable_window_holders_hold_pagetable(pre.pt_mp, pre.pt_lower.view()),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
        pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
            && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
            ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_hide_l1_page_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use pagetable_window_holders_hold_pagetable_at;
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_hide_l1_page_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
    assert(pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
        && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
        ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by {
        reveal(raw_pagetable_hide_l1_page_eof_transition_framing);
        if pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()) {
            pagetable_lower_backup_wf_at(post.pt_mp, post.pt_lower.view(), root);
        }
    };
}

#[verifier::opaque]
pub(super) open spec fn raw_pagetable_hide_l4_entry_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, l4i: L4Index, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_mp.spec_index(root).view().lower_backup.view()
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) && peer != root ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher.kernel_l4_end == a.higher.kernel_l4_end
    &&& b.higher.proc_ptr == a.higher.proc_ptr
    &&& b.higher.cr3 == a.higher.cr3
    &&& b.higher.pcid == a.higher.pcid
    &&& b.mapping_4k() == a.mapping_4k().remove_keys(a.mapping_4k().dom().filter(|va: VAddr| spec_v2l4index(va) == l4i))
    &&& b.mapping_2m() == a.mapping_2m().remove_keys(a.mapping_2m().dom().filter(|va: VAddr| spec_v2l4index(va) == l4i))
    &&& b.mapping_1g() == a.mapping_1g().remove_keys(a.mapping_1g().dom().filter(|va: VAddr| spec_v2l4index(va) == l4i))
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks.remove_keys(a.lower.pagetable_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) == l4i))
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.spec_resolve_mapping_l4(l4i) is None
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(i4, i3, i2, t)]
        #![trigger b.window_locked_by_thread(i4, i3, i2, t)]
        a.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2)
            ==> b.window_locked_by_thread(i4, i3, i2, t) == (a.window_locked_by_thread(i4, i3, i2, t) && i4 != l4i)
}

pub(super) proof fn raw_pagetable_hide_l4_entry_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, l4i: L4Index, actor: LockThreadId,
)
    requires
        raw_pagetable_hide_l4_entry_eof_transition_framing(pre, post, root, l4i, actor),
        pagetable_window_holders_hold_pagetable(pre.pt_mp, pre.pt_lower.view()),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
        pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
            && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
            ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
{
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_hide_l4_entry_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use pagetable_window_holders_hold_pagetable_at;
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
        && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
        ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by {
        reveal(raw_pagetable_hide_l4_entry_eof_transition_framing);
        if pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()) {
            pagetable_lower_backup_wf_at(post.pt_mp, post.pt_lower.view(), root);
        }
    };
}

#[verifier::opaque]
pub(super) open spec fn raw_pagetable_unlink_hidden_l1_page_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l1: PageMapPtr, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_mp.spec_index(root).view().lower_backup.view()
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) && peer != root ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher == a.higher
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.page_closure() =~= a.page_closure().remove(l1)
    &&& b.spec_nonempty_l2(indices.0, indices.1, indices.2) is None
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(i4, i3, i2, t)]
        #![trigger b.window_locked_by_thread(i4, i3, i2, t)]
        a.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2)
            ==> b.window_locked_by_thread(i4, i3, i2, t) == (a.window_locked_by_thread(i4, i3, i2, t))
}

pub(super) proof fn raw_pagetable_unlink_hidden_l1_page_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l1: PageMapPtr, actor: LockThreadId,
)
    requires
        raw_pagetable_unlink_hidden_l1_page_eof_transition_framing(pre, post, root, indices, l1, actor),
        pagetable_window_holders_hold_pagetable(pre.pt_mp, pre.pt_lower.view()),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
        pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
            && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
            ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
{
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_unlink_hidden_l1_page_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use pagetable_window_holders_hold_pagetable_at;
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
        && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
        ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by {
        reveal(raw_pagetable_unlink_hidden_l1_page_eof_transition_framing);
        if pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()) {
            pagetable_lower_backup_wf_at(post.pt_mp, post.pt_lower.view(), root);
        }
    };
}

#[verifier::opaque]
pub(super) open spec fn raw_pagetable_unlink_unresolvable_l1_page_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l1: PageMapPtr, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_mp.spec_index(root).view().lower_backup.view()
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) && peer != root ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher == a.higher
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.page_closure() =~= a.page_closure().remove(l1)
    &&& b.spec_nonempty_l2(indices.0, indices.1, indices.2) is None
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(i4, i3, i2, t)]
        #![trigger b.window_locked_by_thread(i4, i3, i2, t)]
        a.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2)
            ==> b.window_locked_by_thread(i4, i3, i2, t) == (a.window_locked_by_thread(i4, i3, i2, t))
}

pub(super) proof fn raw_pagetable_unlink_unresolvable_l1_page_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l1: PageMapPtr, actor: LockThreadId,
)
    requires
        raw_pagetable_unlink_unresolvable_l1_page_eof_transition_framing(pre, post, root, indices, l1, actor),
        pagetable_window_holders_hold_pagetable(pre.pt_mp, pre.pt_lower.view()),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
        pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
            && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
            ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
{
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_unlink_unresolvable_l1_page_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use pagetable_window_holders_hold_pagetable_at;
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
        && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
        ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by {
        reveal(raw_pagetable_unlink_unresolvable_l1_page_eof_transition_framing);
        if pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()) {
            pagetable_lower_backup_wf_at(post.pt_mp, post.pt_lower.view(), root);
        }
    };
}

#[verifier::opaque]
pub(super) open spec fn raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_mp.spec_index(root).view().lower_backup.view()
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) && peer != root ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher == a.higher
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.spec_nonempty_4k_l1(indices.0, indices.1, indices.2, indices.3) is None
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(i4, i3, i2, t)]
        #![trigger b.window_locked_by_thread(i4, i3, i2, t)]
        a.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2)
            ==> b.window_locked_by_thread(i4, i3, i2, t) == (a.window_locked_by_thread(i4, i3, i2, t))
}

pub(super) proof fn raw_pagetable_clear_nonempty_4k_leaf_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), actor: LockThreadId,
)
    requires
        raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing(pre, post, root, indices, actor),
        pagetable_window_holders_hold_pagetable(pre.pt_mp, pre.pt_lower.view()),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
        pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
            && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
            ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use pagetable_window_holders_hold_pagetable_at;
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
    assert(pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
        && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
        ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by {
        reveal(raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing);
        if pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()) {
            pagetable_lower_backup_wf_at(post.pt_mp, post.pt_lower.view(), root);
        }
    };
}

#[verifier::opaque]
pub(super) open spec fn raw_pagetable_clear_nonempty_2m_leaf_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_mp.spec_index(root).view().lower_backup.view()
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) && peer != root ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.higher == a.higher
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.spec_nonempty_2m_l2(indices.0, indices.1, indices.2) is None
    &&& forall|i4: L4Index, i3: L3Index, i2: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(i4, i3, i2, t)]
        #![trigger b.window_locked_by_thread(i4, i3, i2, t)]
        a.kernel_l4_end() <= i4 && pei_valid(i4) && pei_valid(i3) && pei_valid(i2)
            ==> b.window_locked_by_thread(i4, i3, i2, t) == (a.window_locked_by_thread(i4, i3, i2, t))
}

pub(super) proof fn raw_pagetable_clear_nonempty_2m_leaf_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), actor: LockThreadId,
)
    requires
        raw_pagetable_clear_nonempty_2m_leaf_eof_transition_framing(pre, post, root, indices, actor),
        pagetable_window_holders_hold_pagetable(pre.pt_mp, pre.pt_lower.view()),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
        pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
            && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
            ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
{
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(raw_pagetable_clear_nonempty_2m_leaf_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use pagetable_window_holders_hold_pagetable_at;
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(pre.pt_mp.spec_index(root).view().lower_backup.view() == pre.pt_lower.view().spec_index(root)
        && post.pt_lower.view().spec_index(root) != pre.pt_lower.view().spec_index(root)
        ==> !pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view())) by {
        reveal(raw_pagetable_clear_nonempty_2m_leaf_eof_transition_framing);
        if pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()) {
            pagetable_lower_backup_wf_at(post.pt_mp, post.pt_lower.view(), root);
        }
    };
}

} // verus!
