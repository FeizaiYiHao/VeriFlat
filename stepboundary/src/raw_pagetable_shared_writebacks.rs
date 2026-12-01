//! Whole-R writeback under the actual shared root and actor-held target window.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

// Kernel callers already carry default_pagetable_wf() at these calls: the page
// array and thread edits before the call preserve both the root and default
// tables. The fact supplies canonical user-index bounds for peer windows.

pub fn pagetable_map_insert_4k_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l2_ptr: PageMapPtr, target_l1_ptr: PageMapPtr, target_entry: &MapEntry, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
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
    pagetable_map_insert_4k(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, target_entry, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}

pub fn pagetable_map_insert_2m_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), target_l2_ptr: PageMapPtr, target_entry: &MapEntry, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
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
    pagetable_map_insert_2m(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_entry, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}

pub fn pagetable_map_create_entry_l2_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index, L1Index), target_l2_ptr: PageMapPtr, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<PageMap>>, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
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
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page(target_l2_ptr).entry_lock(indices.2).l1() is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_2m_l2(indices.0, indices.1, indices.2) is None,
        page_ptr_valid(page_map_ptr),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).page_closure().contains(page_map_ptr),
        page_map_perm.addr() == page_map_ptr,
        page_map_perm.is_init(),
        page_map_perm.value().wf(),
        forall|i: usize|
            #![trigger page_map_perm.value().spec_index(i).is_empty()]
            #![trigger page_map_perm.value().spec_index(i).perm.present]
            #![trigger page_map_perm.value().spec_index(i).perm.ps]
            #![trigger page_map_perm.value().spec_index(i).perm.kernel_present]
            pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    pagetable_map_create_entry_l2(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, page_map_ptr, Tracked(page_map_perm), Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            old(krnl).default_pagetable_wf_at(pagetable_ptr);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use spec_index2va_2m_valid;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}

}
