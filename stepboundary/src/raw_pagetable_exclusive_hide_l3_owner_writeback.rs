//! The exclusive-root hide L3 writeback at its verified return.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The selected L3 link becomes hidden and the corresponding window entries leave the lower map.
#[verifier::opaque]
spec fn pagetable_map_hide_l3_entry_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index),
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
    &&& b.page_closure() == a.page_closure()
    &&& b.kernel_l4_end() == a.kernel_l4_end()
    &&& b.spec_resolve_mapping_l3(indices.0, indices.1) is None
    &&& b.spec_nonempty_l3(indices.0, indices.1)
        == Some(PageEntry { addr: a.spec_resolve_mapping_l3(indices.0, indices.1)->0.addr,
            perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: true } })
    &&& b.lower.l2_perms == a.lower.l2_perms
    &&& b.lower.l1_rev_map == a.lower.l1_rev_map
    &&& b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks.remove_keys(
        a.lower.pagetable_window_locks.dom().filter(|w: WindowVa|
            spec_v2l4index(w.va) == indices.0 && spec_v2l3index(w.va) == indices.1))
    &&& b.higher.kernel_entries == a.higher.kernel_entries
    &&& b.higher.cr3 == a.higher.cr3
    &&& b.higher.pcid == a.higher.pcid
    &&& b.higher.proc_ptr == a.higher.proc_ptr
    &&& b.higher.table_stale_cpus == a.higher.table_stale_cpus
    &&& b.higher.pci == a.higher.pci
    &&& b.higher.l3_rev_map == a.higher.l3_rev_map
    &&& b.higher.l2_rev_map == a.higher.l2_rev_map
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

proof fn pagetable_map_hide_l3_entry_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index),
    actor: LockThreadId,
)
    requires
        pagetable_map_hide_l3_entry_holdings_eof_transition_framing(pre, post, root, indices, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_hide_l3_entry_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_hide_l3_entry_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_hide_l3_entry_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index), Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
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
        pagetable_table_stale_cpus_only_when_write_locked(old(krnl).pt_mp),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        forall|i: L2Index| #![trigger old(krnl).pt_lower.view().spec_index(pagetable_ptr).l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr, i)]
            pei_valid(i) ==> old(krnl).pt_lower.view().spec_index(pagetable_ptr).l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr, i) is None,
        forall|i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_2m_l2(indices.0, indices.1, i)]
            pei_valid(i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_2m_l2(indices.0, indices.1, i) is None,
        forall|i: L2Index, j: L1Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_4k_l1(indices.0, indices.1, i, j)]
            pei_valid(i) && pei_valid(j) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_4k_l1(indices.0, indices.1, i, j) is None,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.table_stale_cpus.view() == Set::range(0, NUM_CPUS),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_hide_l3_entry(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_hide_l3_entry_holdings_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, indices, old(lctx).thread_id())) by {
            reveal(pagetable_map_hide_l3_entry_holdings_eof_transition_framing);
        };
        pagetable_map_hide_l3_entry_eof_implies_other_threads_holdings_kept(
            section_start, *old(krnl), *krnl, pagetable_ptr, indices, old(lctx).thread_id(),
        );
    }
}

}
