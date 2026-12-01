//! The actual exclusive-root child writebacks, before the actor's lower backup refresh.

use super::raw_pagetable_exclusive_partial_writebacks_eof::*;
use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn raw_pagetable_hide_l1_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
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
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            && final(krnl).pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).is_init()) by {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
    };
    assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    };
    let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
    assert(lower.mapping_4k == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k()) by {
        pagetable_lower_wf_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
    };
    pagetable.higher.hide_l1_page(Tracked(lower), indices.0, indices.1, indices.2, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(&mut *lctx));
    proof {
        let actor = old(lctx).thread_id();
        assert(raw_pagetable_hide_l1_page_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, indices, target_l1_ptr, actor)) by {
            reveal(raw_pagetable_hide_l1_page_eof_transition_framing);
        };
        assert({
            &&& other_threads_holdings_kept(section_start, *krnl, actor)
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                && krnl.pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())
        }) by {
            raw_pagetable_hide_l1_page_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, indices, target_l1_ptr, actor);
        };
    }
}

pub fn raw_pagetable_hide_l4_entry_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, l4i: L4Index, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i) is Some,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.table_stale_cpus.view() == Set::range(0, NUM_CPUS),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(p, i)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_perms.dom().contains(p) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).higher.l2_rev_map.view().spec_index(p).0 == l4i && pei_valid(i)
                ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(p, i) is None,
        forall|w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, w))]
            spec_v2l4index(w.va) == l4i ==> !old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, w)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            && final(krnl).pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).is_init()) by {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
    };
    assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    };
    let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
    assert(*lower == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower
        && pagetable.higher == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).higher) by {
        pagetable_lower_wf_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
    };
    pagetable.higher.hide_l4_entry(Tracked(lower), l4i, Tracked(&mut *lctx));
    proof {
        let actor = old(lctx).thread_id();
        assert(raw_pagetable_hide_l4_entry_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, l4i, actor)) by {
            reveal(raw_pagetable_hide_l4_entry_eof_transition_framing);
        };
        assert({
            &&& other_threads_holdings_kept(section_start, *krnl, actor)
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                && krnl.pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())
        }) by {
            raw_pagetable_hide_l4_entry_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, l4i, actor);
        };
    }
}

pub fn raw_pagetable_unlink_hidden_l1_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PointsTo<PageMap>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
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
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            && final(krnl).pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).is_init()) by {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
    };
    assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    };
    proof { hidden_l1_page_without_window_stale_record_implies_unreferenced_by_structure_caches(*old(krnl), pagetable_ptr, indices.0, indices.1, indices.2, target_l1_ptr); }
    let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
    let ret = pagetable.higher.unlink_hidden_l1_page(Tracked(lower), indices.0, indices.1, indices.2, target_l2_ptr, target_l1_ptr, Tracked(window_perm), Tracked(&mut *lctx));
    proof {
        let actor = old(lctx).thread_id();
        assert(raw_pagetable_unlink_hidden_l1_page_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, indices, target_l1_ptr, actor)) by {
            reveal(raw_pagetable_unlink_hidden_l1_page_eof_transition_framing);
        };
        assert({
            &&& other_threads_holdings_kept(section_start, *krnl, actor)
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                && krnl.pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())
        }) by {
            raw_pagetable_unlink_hidden_l1_page_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, indices, target_l1_ptr, actor);
        };
    }
    ret
}

pub fn raw_pagetable_unlink_unresolvable_l1_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, l2_p: PageMapPtr, l1_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PointsTo<PageMap>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        page_mappings_pagetable_wf(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(krnl).pg_arr),
        forall|p_i: PageIndex, va: VAddr| #![trigger old(krnl).pg_arr.spec_index(p_i).view().view().mappings().contains((pagetable_ptr, va))]
            index_valid(NUM_PAGES, p_i) && old(krnl).pg_arr.spec_index(p_i).view().view().is_mapped() ==> !old(krnl).pg_arr.spec_index(p_i).view().view().mappings().contains((pagetable_ptr, va)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i),
        pei_valid(l3i),
        pei_valid(l2i),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i) is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_l3(l4i, l3i)->0.addr == l2_p,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page(l2_p).entry_lock(l2i).l1() is Some,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry(l2_p, l2i).addr == l1_p,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(l4i, l3i, l2i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_owner(l2_p, l2i) is None,
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((l2_p, l2i)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            && final(krnl).pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).is_init()) by {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
    };
    assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    };
    let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
    let ret = pagetable.higher.unlink_unresolvable_l1_page(Tracked(lower), l4i, l3i, l2i, l2_p, l1_p, Tracked(&mut *lctx));
    proof {
        let actor = old(lctx).thread_id();
        assert(raw_pagetable_unlink_unresolvable_l1_page_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, (l4i, l3i, l2i), l1_p, actor)) by {
            reveal(raw_pagetable_unlink_unresolvable_l1_page_eof_transition_framing);
        };
        assert({
            &&& other_threads_holdings_kept(section_start, *krnl, actor)
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                && krnl.pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())
        }) by {
            raw_pagetable_unlink_unresolvable_l1_page_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, (l4i, l3i, l2i), l1_p, actor);
        };
    }
    ret
}

pub fn raw_pagetable_clear_nonempty_4k_leaf_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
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
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(indices.0) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_4k_l1(indices.0, indices.1, indices.2, indices.3) is Some,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            && final(krnl).pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).is_init()) by {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
    };
    assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    };
    let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
    pagetable.higher.clear_nonempty_4k_leaf(Tracked(lower), indices.0, indices.1, indices.2, indices.3, Tracked(&mut *lctx));
    proof {
        let actor = old(lctx).thread_id();
        assert(raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, indices, actor)) by {
            reveal(raw_pagetable_clear_nonempty_4k_leaf_eof_transition_framing);
        };
        assert({
            &&& other_threads_holdings_kept(section_start, *krnl, actor)
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                && krnl.pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())
        }) by {
            raw_pagetable_clear_nonempty_4k_leaf_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, indices, actor);
        };
    }
}

pub fn raw_pagetable_clear_nonempty_2m_leaf_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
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
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(indices.0) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_nonempty_2m_l2(indices.0, indices.1, indices.2) is Some,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            && final(krnl).pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
            ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).is_init()) by {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
    };
    assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    };
    let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
    pagetable.higher.clear_nonempty_2m_leaf(Tracked(lower), indices.0, indices.1, indices.2, Tracked(&mut *lctx));
    proof {
        let actor = old(lctx).thread_id();
        assert(raw_pagetable_clear_nonempty_2m_leaf_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, indices, actor)) by {
            reveal(raw_pagetable_clear_nonempty_2m_leaf_eof_transition_framing);
        };
        assert({
            &&& other_threads_holdings_kept(section_start, *krnl, actor)
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).view().lower_backup.view() == old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                && krnl.pt_lower.view().spec_index(pagetable_ptr) != old(krnl).pt_lower.view().spec_index(pagetable_ptr)
                ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())
        }) by {
            raw_pagetable_clear_nonempty_2m_leaf_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, pagetable_ptr, indices, actor);
        };
    }
}

} // verus!
