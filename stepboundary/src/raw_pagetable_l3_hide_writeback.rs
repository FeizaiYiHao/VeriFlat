//! Check the raw L3 hide with an isolated, guarded root writeback.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// Check the actual L3 mutation with both borrows ending at its return.
/// The live wrapper instead keeps the borrow for its lower-backup refresh.
pub fn raw_hide_l3_entry_carries_holdings(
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
    proof {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp);
        pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    }
    {
        let pagetable = krnl.pt_mp.borrow_mut_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
        let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(pagetable_ptr);
        pagetable.higher.hide_l3_entry(Tracked(lower), indices.0, indices.1, Tracked(lctx));
    }
    proof {
        assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            broadcast use vstd::map::axiom_map_insert_different;
            broadcast use pagetable_window_holders_hold_pagetable_at;
        };
        assert(table_roots_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
        };
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
    }
}

} // verus!
