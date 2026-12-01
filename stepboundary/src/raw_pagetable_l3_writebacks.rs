//! Actual L3 directory creation and retirement with the actor's whole-root write permission.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The whole-root borrow retains its actor while one directory page changes.
#[verifier::opaque]
spec fn pagetable_map_create_entry_l3_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, page: PageMapPtr, indices: (L4Index, L3Index), lo: L2Index, hi: L2Index,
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
    &&& b.page_closure() == a.page_closure().insert(page)
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.mapping_1g() == a.mapping_1g()
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            ==> b.window_locked_by_thread(l4i, l3i, l2i, t)
                == (a.window_locked_by_thread(l4i, l3i, l2i, t) || (l4i == indices.0 && l3i == indices.1 && lo <= l2i <= hi && t == actor))
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger a.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && b.kernel_l4_end() <= l4i
            && b.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
}

proof fn pagetable_map_create_entry_l3_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, page: PageMapPtr, indices: (L4Index, L3Index), lo: L2Index, hi: L2Index,
    actor: LockThreadId,
)
    requires
        pagetable_map_create_entry_l3_holdings_eof_transition_framing(pre, post, root, page, indices, lo, hi, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_create_entry_l3_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_create_entry_l3_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_create_entry_l3_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l3_ptr: PageMapPtr, page_map_ptr: PageMapPtr, Tracked(page_perm): Tracked<PagePerm4k>, lo: L2Index, hi: L2Index, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<Map<L2Index, LockPerm>>)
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
        KERNEL_MEM_END_L4INDEX <= indices.0,
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(lo) && pei_valid(hi) && lo <= hi,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(indices.0) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(indices.0)->0.addr == target_l3_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(indices.0, indices.1) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_1g_l3(indices.0, indices.1) is None,
        page_ptr_valid(page_map_ptr),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).page_closure().contains(page_map_ptr),
        page_perm.addr() == page_map_ptr,
        page_perm.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = pagetable_map_create_entry_l3(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l3_ptr, page_map_ptr, Tracked(page_perm), lo, hi, Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_create_entry_l3_holdings_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, page_map_ptr, (indices.0, indices.1), lo, hi, old(lctx).thread_id())) by {
            reveal(pagetable_map_create_entry_l3_holdings_eof_transition_framing);
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
            pagetable_map_create_entry_l3_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, page_map_ptr, (indices.0, indices.1), lo, hi, old(lctx).thread_id());
        };
    }
    ret
}

/// The whole-root borrow retains its actor while one directory page changes.
#[verifier::opaque]
spec fn pagetable_map_remove_l3_entry_holdings_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, page: PageMapPtr, actor: LockThreadId,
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
    &&& b.page_closure() == a.page_closure().remove(page)
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.mapping_1g() == a.mapping_1g()
    &&& b.lower.pagetable_window_locks == a.lower.pagetable_window_locks
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger a.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId| #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && b.kernel_l4_end() <= l4i
            && b.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
}

proof fn pagetable_map_remove_l3_entry_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, page: PageMapPtr, actor: LockThreadId,
)
    requires
        pagetable_map_remove_l3_entry_holdings_eof_transition_framing(pre, post, root, page, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_remove_l3_entry_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_remove_l3_entry_holdings_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_remove_l3_entry_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2_p: PageMapPtr, cpu_tlb: &CpuTLB, cpu_arr: &CpuLockedArray, needflush: &PcidNeedFlushArray, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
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
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i)->0.addr == l2_p,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(l4i, l3i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.hidden_l1_tables_in_locked_windows(),
        forall|i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page(l2_p).entry_lock(i).l1()]
            pei_valid(i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page(l2_p).entry_lock(i).l1() is None,
        forall|i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(l2_p, i)]
            pei_valid(i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(l2_p, i) is None,
        forall|i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_2m_l2(l4i, l3i, i)]
            pei_valid(i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_2m_l2(l4i, l3i, i) is None,
        table_page_unreferenced_by_structure_caches(*cpu_tlb, *cpu_arr, *needflush, l2_p),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = pagetable_map_remove_l3_entry(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, l4i, l3i, l2_p, &krnl.pg_arr, cpu_tlb, cpu_arr, needflush, Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(pagetable_map_remove_l3_entry_holdings_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, l2_p, old(lctx).thread_id())) by {
            reveal(pagetable_map_remove_l3_entry_holdings_eof_transition_framing);
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
            pagetable_map_remove_l3_entry_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, l2_p, old(lctx).thread_id());
        };
    }
    ret
}

}
