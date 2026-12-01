//! The actual page-table producers in their original permissions.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

/// Read-held 4K present-bit clear changes one lower map entry and preserves peer windows.
#[verifier::opaque]
spec fn pagetable_map_clear_4k_present_rlocked_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_lower: post.pt_lower, ..pre })
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& a.kernel_l4_end() == KERNEL_MEM_END_L4INDEX
    &&& b.kernel_l4_end() == a.kernel_l4_end()
    &&& b.mapping_4k() == a.mapping_4k().insert(va, MapEntry { present: false, ..a.mapping_4k().spec_index(va) })
    &&& b.mapping_2m() == a.mapping_2m()
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, observer: LockThreadId|
        #![trigger b.window_locked_by_thread(l4i, l3i, l2i, observer)]
        #![trigger a.window_locked_by_thread(l4i, l3i, l2i, observer)]
        b.window_locked_by_thread(l4i, l3i, l2i, observer) == a.window_locked_by_thread(l4i, l3i, l2i, observer)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, observer: LockThreadId|
        #![trigger a.window_locked_by_thread(l4i, l3i, l2i, observer)]
        observer != actor && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
            && KERNEL_MEM_END_L4INDEX <= l4i && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, observer)
            ==> {
                let w = WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) };
                &&& b.window_view(w) == a.window_view(w)
                &&& (forall|v: VAddr|
                    #![trigger a.mapping_4k().dom().contains(v)]
                    #![trigger b.mapping_4k().dom().contains(v)]
                    spec_v2l4index(v) == l4i && spec_v2l3index(v) == l3i && spec_v2l2index(v) == l2i ==> {
                        &&& b.mapping_4k().dom().contains(v) == a.mapping_4k().dom().contains(v)
                        &&& a.mapping_4k().dom().contains(v) ==> b.mapping_4k().spec_index(v) == a.mapping_4k().spec_index(v)
                    })
                &&& b.mapping_2m().dom().contains(w.va) == a.mapping_2m().dom().contains(w.va)
                &&& a.mapping_2m().dom().contains(w.va) ==> b.mapping_2m().spec_index(w.va) == a.mapping_2m().spec_index(w.va)
            }
}

proof fn pagetable_map_clear_4k_present_rlocked_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, actor: LockThreadId,
)
    requires
        pagetable_map_clear_4k_present_rlocked_eof_transition_framing(pre, post, root, va, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_clear_4k_present_rlocked_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_clear_4k_present_rlocked_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_clear_4k_present_rlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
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
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.lock_id()),
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(spec_index2va(indices)),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(spec_index2va(indices)).is_io,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_clear_4k_present_rlocked(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        let actor = old(lctx).thread_id();
        let va = spec_index2va(indices);
        assert(pagetable_map_clear_4k_present_rlocked_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, va, actor)) by {
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            reveal(pagetable_map_clear_4k_present_rlocked_eof_transition_framing);
        };
        pagetable_map_clear_4k_present_rlocked_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, va, actor);
    }
}
/// Read-held 2M present-bit clear changes one lower map entry and preserves peer windows.
#[verifier::opaque]
spec fn pagetable_map_clear_2m_present_rlocked_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_lower: post.pt_lower, ..pre })
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& a.kernel_l4_end() == KERNEL_MEM_END_L4INDEX
    &&& b.kernel_l4_end() == a.kernel_l4_end()
    &&& b.mapping_2m() == a.mapping_2m().insert(va, MapEntry { present: false, ..a.mapping_2m().spec_index(va) })
    &&& b.mapping_4k() == a.mapping_4k()
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, observer: LockThreadId|
        #![trigger b.window_locked_by_thread(l4i, l3i, l2i, observer)]
        #![trigger a.window_locked_by_thread(l4i, l3i, l2i, observer)]
        b.window_locked_by_thread(l4i, l3i, l2i, observer) == a.window_locked_by_thread(l4i, l3i, l2i, observer)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, observer: LockThreadId|
        #![trigger a.window_locked_by_thread(l4i, l3i, l2i, observer)]
        observer != actor && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
            && KERNEL_MEM_END_L4INDEX <= l4i && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, observer)
            ==> {
                let w = WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) };
                &&& b.window_view(w) == a.window_view(w)
                &&& (forall|v: VAddr|
                    #![trigger a.mapping_4k().dom().contains(v)]
                    #![trigger b.mapping_4k().dom().contains(v)]
                    spec_v2l4index(v) == l4i && spec_v2l3index(v) == l3i && spec_v2l2index(v) == l2i ==> {
                        &&& b.mapping_4k().dom().contains(v) == a.mapping_4k().dom().contains(v)
                        &&& a.mapping_4k().dom().contains(v) ==> b.mapping_4k().spec_index(v) == a.mapping_4k().spec_index(v)
                    })
                &&& b.mapping_2m().dom().contains(w.va) == a.mapping_2m().dom().contains(w.va)
                &&& a.mapping_2m().dom().contains(w.va) ==> b.mapping_2m().spec_index(w.va) == a.mapping_2m().spec_index(w.va)
            }
}

proof fn pagetable_map_clear_2m_present_rlocked_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, va: VAddr, actor: LockThreadId,
)
    requires
        pagetable_map_clear_2m_present_rlocked_eof_transition_framing(pre, post, root, va, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_clear_2m_present_rlocked_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_clear_2m_present_rlocked_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_clear_2m_present_rlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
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
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.lock_id()),
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0))),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m().spec_index(spec_index2va((indices.0, indices.1, indices.2, 0))).is_io,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_clear_2m_present_rlocked(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        let actor = old(lctx).thread_id();
        let va = spec_index2va((indices.0, indices.1, indices.2, 0));
        assert(pagetable_map_clear_2m_present_rlocked_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, va, actor)) by {
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            reveal(pagetable_map_clear_2m_present_rlocked_eof_transition_framing);
        };
        pagetable_map_clear_2m_present_rlocked_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, va, actor);
    }
}
pub fn pagetable_map_unmap_4k_kernel_rlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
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
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.lock_id()),
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == target_l1_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(spec_index2va(indices)),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(spec_index2va(indices)).present,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_unmap_4k_kernel_rlocked(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid, spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}
pub fn pagetable_map_unmap_2m_kernel_rlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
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
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.lock_id()),
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0))),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m().spec_index(spec_index2va((indices.0, indices.1, indices.2, 0))).present,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_unmap_2m_kernel_rlocked(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid, spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}
pub fn pagetable_map_hide_l1_page_rlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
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
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.lock_id()),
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
    pagetable_map_hide_l1_page_rlocked(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid, spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}
pub fn pagetable_map_unlink_hidden_l1_page_rlocked_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PointsTo<PageMap>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
        old(krnl).inv(),
        pagetable_window_typed_lock_map_aligned(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(lctx).pagetable_window_lock_map(), old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.lock_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= indices.0 && pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(indices.0, indices.1), indices.2)
            == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == target_l2_ptr,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry_hides_l1(target_l2_ptr, indices.2),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry(target_l2_ptr, indices.2).addr == target_l1_ptr,
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((target_l2_ptr, indices.2)),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = pagetable_map_unlink_hidden_l1_page_rlocked(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm), Ghost(*old(krnl)));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid, spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
    ret
}

/// The exported L2-slot unlink has no in-tree CPU caller. Exercise it under a real root permission and write-held window.
pub fn cpu_raw_remove_l2_entry_implies_other_threads_holdings_kept(
    krnl: &mut KernelK, root: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), l2: PageMapPtr, l1: PageMapPtr,
    Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, root_perm: Tracked<&LockPerm>,
) -> (ret: (PageMapPtr, Tracked<PointsTo<PageMap>>))
    requires
        other_threads_holdings_kept(*old(krnl), *old(krnl), old(lctx).thread_id()),
        old(krnl).default_pagetable_wf(),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(root),
        old(krnl).pt_mp.spec_index(root).is_init(),
        old(krnl).pt_lower.view().dom().contains(root),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        root_perm.view().thread_id() == old(lctx).thread_id(),
        root_perm.view().state() is ReadLock || root_perm.view().state() is WriteLock,
        root_perm.view().state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
        root_perm.view().state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), root_perm.view().lock_id()),
        root_perm.view().state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
        root_perm.view().state() is WriteLock ==> root_perm.view().lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        ({
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root);
            &&& table.wf()
            &&& table.kernel_l4_end() <= indices.0 && pei_valid(indices.0)
            &&& pei_valid(indices.1) && pei_valid(indices.2)
            &&& table.spec_resolve_mapping_l3(indices.0, indices.1) is Some
            &&& table.spec_resolve_mapping_l3(indices.0, indices.1)->0.addr == l2
            &&& table.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some
            &&& table.spec_resolve_mapping_l2(indices.0, indices.1, indices.2)->0.addr == l1
            &&& forall|i: L1Index| #![trigger table.spec_resolve_mapping_4k_l1(indices.0, indices.1, indices.2, i)]
                pei_valid(i) ==> table.spec_resolve_mapping_4k_l1(indices.0, indices.1, indices.2, i) is None
            &&& table.window_locked_by_thread(indices.0, indices.1, indices.2, old(lctx).thread_id())
            &&& table.lower.l2_owner(l2, indices.2) == (RwLockState::Write { thread_id: window_perm.thread_id(), lock_id: window_perm.lock_id() })
        }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = {
        let table = krnl.pt_mp.borrow_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), root_perm);
        let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(root);
        table.higher.remove_l2_entry(Tracked(lower), indices.0, indices.1, indices.2, l2, l1, Tracked(window_perm), Tracked(&mut *lctx))
    };
    proof {
        let actor = old(lctx).thread_id();
        assert(table_owners_and_windows_kept(*old(krnl), *krnl, actor)) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(root);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid, spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip;
        };
        assert(other_threads_holdings_kept(*old(krnl), *krnl, actor)) by { reveal(other_threads_holdings_kept); };
    }
    ret
}

}
