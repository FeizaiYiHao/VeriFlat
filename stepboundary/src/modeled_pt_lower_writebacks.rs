//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn replace_table_stale_cpus_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot, Ghost(update): Ghost<TableStaleUpdate>,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(table_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
        typed_lock_maps_aligned(old(krnl), lctx),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
        table_perm.state() is WriteLock,
        table_perm.thread_id() == lctx.thread_id(),
        table_perm.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
        update is Set ==> old(krnl).pt_mp.spec_index(root).view().higher.table_stale_cpus.view().subset_of(update->Set_cpus),
        update is RemoveCpu ==> ({
            let cpu_id = update->RemoveCpu_cpu_id;
            let pcid = old(krnl).pt_mp.spec_index(root).view().higher.pcid->Some_0;
            &&& old(krnl).pt_mp.spec_index(root).view().higher.pcid is Some
            &&& index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            &&& old(krnl).cpu_tlb.spec_index((cpu_id, pcid)).is_empty()
                || (old(krnl).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid)
                || (old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid) is Some && old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid).unwrap().pagetable_ptr != root)
                || single_cpu_single_pcid_tlb_subset_of_present_pagetable(old(krnl).cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root))
        }),
        update is RemoveCpu ==> ({
            let cpu_id = update->RemoveCpu_cpu_id;
            let pcid = old(krnl).pt_mp.spec_index(root).view().higher.pcid->Some_0;
            let dirty_entry = old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid);
            ||| old(krnl).cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
            ||| old(krnl).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
            ||| dirty_entry is Some && dirty_entry.unwrap().pagetable_ptr != root
            ||| single_structure_cache_subset_of_present_pagetable(old(krnl).cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root))
        }),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.replace_table_stale_cpus(root, Ghost(update), Tracked(lctx), Tracked(table_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        crate::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept(
            section_start, *old(krnl), *krnl, lctx.thread_id());
    };
}


/// The real owner sequence effects on the shared or exclusively held lower half.
pub fn lock_pagetable_window_carries_holdings<const WRITE: bool>(section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, Tracked(big): Tracked<&LockPerm>,
        Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        WRITE == (big.state() is WriteLock),
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i),
        pei_valid(l3i),
        pei_valid(l2i),
        va_2m_valid(spec_index2va((l4i, l3i, l2i, 0))),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_exists(l4i, l3i),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page)
            ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_table_locks(),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
            ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        typed_lock_map_2d_ids_lt(old(lctx).pagetable_window_lock_map(), window_lock_id(root, l4i, l3i, l2i)),
        old(lctx).pagetable_lock_map().dom().contains(root),
        big.thread_id() == old(lctx).thread_id(),
        big.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
        big.state() is WriteLock ==> big.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
        big.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
        big.state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.lock_pagetable_window::<WRITE>(root, l4i, l3i, l2i, Tracked(big), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        crate::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept(
            section_start, *old(krnl), *krnl, old(lctx).thread_id());
    };
    ret
}

/// The real owner sequence effects on the shared or exclusively held lower half.
pub fn unlock_pagetable_window_carries_holdings<const WRITE: bool>(section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, Tracked(big): Tracked<&LockPerm>,
        Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        WRITE == (big.state() is WriteLock),
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
        pei_valid(l4i),
        pei_valid(l3i),
        pei_valid(l2i),
        typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (root, WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) }), TypedLockMode::Write),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_l2_page(l4i, l3i), l2i)
            == (RwLockState::Write { thread_id: lp.view().thread_id(), lock_id: lp.view().lock_id() }),
        big.thread_id() == old(lctx).thread_id(),
        big.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
        big.state() is WriteLock ==> big.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
        big.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
        big.state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
        !(big.state() is WriteLock) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_leaves_present(WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) }),
        !(big.state() is WriteLock)
            ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.window_stale_cpus.dom().contains((whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_l2_page(l4i, l3i), l2i)),
        !(big.state() is WriteLock) ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_l2_page(l4i, l3i), l2i),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.unlock_pagetable_window::<WRITE>(root, l4i, l3i, l2i, Tracked(big), Tracked(lctx), lp);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        crate::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept(
            section_start, *old(krnl), *krnl, old(lctx).thread_id());
    };
}

/// Regression for the former remove/insert plumbing of the window operations.
/// A write-held root's lower backup still has the old window state at the raw acquisition cut.
pub fn raw_lock_window_breaks_write_root_backup_wf(
    krnl: &mut KernelK, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index,
    Tracked(big): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(root),
        old(krnl).pt_mp.spec_index(root).is_init(),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_lower_backup_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        big.thread_id() == old(lctx).thread_id(),
        big.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
        big.state() is WriteLock ==> big.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
        big.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
        big.state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i),
        pei_valid(l3i),
        pei_valid(l2i),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_exists(l4i, l3i),
        va_2m_valid(spec_index2va((l4i, l3i, l2i, 0))),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).lock_id_acyclic(window_lock_id(root, l4i, l3i, l2i)),
        !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_locked_by_thread(l4i, l3i, l2i, old(lctx).thread_id()),
    ensures
        old(krnl).pt_mp.spec_index(root).wlocked() ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_lower.view().dom().contains(root) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), root).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), root);
    };
    let table = krnl.pt_mp.borrow_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(big));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(root);
    let ret = table.higher.lock_window(Tracked(lower), Ghost(root), l4i, l3i, l2i, Tracked(&mut *lctx));
    assert(old(krnl).pt_mp.spec_index(root).wlocked() ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())) by {
        if old(krnl).pt_mp.spec_index(root).wlocked() && pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view()) {
            pagetable_lower_backup_wf_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), root);
            pagetable_lower_backup_wf_at(krnl.pt_mp, krnl.pt_lower.view(), root);
        }
    };
    ret
}

/// A write-held root's backup still has the old window state at the raw release cut.
pub fn raw_unlock_window_breaks_write_root_backup_wf(
    krnl: &mut KernelK, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index,
    Tracked(big): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(root),
        old(krnl).pt_mp.spec_index(root).is_init(),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_lower_backup_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        big.thread_id() == old(lctx).thread_id(),
        big.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
        big.state() is WriteLock ==> big.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
        big.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
        big.state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i),
        pei_valid(l3i),
        pei_valid(l2i),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_exists(l4i, l3i),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_locked_by_thread(l4i, l3i, l2i, old(lctx).thread_id()),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        ({
            let pt = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root);
            pt.lower.l2_owner(pt.window_l2_page(l4i, l3i), l2i) == (RwLockState::Write { thread_id: lp.view().thread_id(), lock_id: lp.view().lock_id() })
        }),
        old(lctx).lock_entry_contains(window_lock_id(root, l4i, l3i, l2i), window_obj_id(root, l4i, l3i, l2i)),
    ensures
        old(krnl).pt_mp.spec_index(root).wlocked() ==> !pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
{
    assert(krnl.pt_lower.view().dom().contains(root) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), root).wf()) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), root);
    };
    let table = krnl.pt_mp.borrow_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(big));
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_borrow_mut(root);
    table.higher.unlock_window(Tracked(lower), Ghost(root), l4i, l3i, l2i, Tracked(&mut *lctx), lp);
    assert(old(krnl).pt_mp.spec_index(root).wlocked() ==> !pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view())) by {
        if old(krnl).pt_mp.spec_index(root).wlocked() && pagetable_lower_backup_wf(krnl.pt_mp, krnl.pt_lower.view()) {
            pagetable_lower_backup_wf_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), root);
            pagetable_lower_backup_wf_at(krnl.pt_mp, krnl.pt_lower.view(), root);
        }
    };
}

/// A raw removal of a published lower half breaks every observer's boundary
/// framing at the missing-key cut. The current window operations borrow the
/// entry in place, so this fixture has no live source binding there.
pub proof fn tracked_window_lower_remove_invalidates_boundary_framing(
    pre: KernelK, tracked krnl: &mut KernelK, root: RwLockPageTableRoot, observer: LocalContext,
)
    requires
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
    ensures
        *final(krnl) == *old(krnl),
{
    assert(krnl.pt_lower.view().dom().contains(root)) by {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), root);
    };
    let tracked lower = krnl.pt_lower.borrow_mut().tracked_remove(root);
    assert(!kernel_step_boundary_framing(pre, *krnl, observer)) by {
        reveal(pagetable_lower_wf);
    };
    krnl.pt_lower.borrow_mut().tracked_insert(root, lower);
    assert(krnl.pt_lower.view() =~= old(krnl).pt_lower.view()) by {
        broadcast use vstd::map::group_map_lemmas;
    };
}

}
