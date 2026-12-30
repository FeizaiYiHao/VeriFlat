// Module group: `share_mapping_4k_leaf_copy`, `share_mapping_4k_precheck_helpers`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::share_mapping_4k::share_mapping_4k_leaf_ready;
#[cfg(verus_keep_ghost)]
use super::share_mapping_4k_eof::*;
use super::share_mapping_4k::*;

// ---- share_mapping_4k_leaf_copy.rs ----
verus! {
/// Copies the ready source 4K leaf `source_va` into `target_pagetable` at `target_va` and records the new mapping on the shared page under that page's own lock.
/// Both tables are held in either mode, `target_write_held` names the target's mode, and this thread already holds the target's 2M window around `target_va`.
pub(super) fn share_one_mapping_4k_copy_leaf(
    krnl: &mut KernelK, target_thread: RwLockThreadPtr, target_process: RwLockProcessPtr, target_container: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot,
    target_pagetable: RwLockPageTableRoot, target_write_held: bool, source_va: VAddr, target_va: VAddr, Tracked(lctx): Tracked<&mut LocalContext>,
    Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<&LockPerm>, Tracked(window_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
            ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_table_locks(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        source_pagetable != target_pagetable,
        old(krnl).thrd_mp.dom().contains(target_thread),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(target_thread)),
        old(krnl).prc_mp.dom().contains(target_process),
        old(krnl).prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container,
        (old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process && old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable
            && !old(krnl).thrd_mp.spec_index(target_thread).view().exited.view())
            || (!old(krnl).prc_mp.spec_index(target_process).view().zombie && !(old(krnl).prc_mp.spec_index(target_process).view().state.view() is TablesEmptied)),
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        source_pagetable_lock_perm.state() is ReadLock || source_pagetable_lock_perm.state() is WriteLock,
        source_pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock ==> old(krnl).pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        source_pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, window_of(source_va)), TypedLockMode::Write),
        source_pagetable_lock_perm.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Write),
        source_pagetable_lock_perm.state() is WriteLock ==> source_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(source_pagetable).locking_thread()->Write_lock_id,
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        target_pagetable_lock_perm.state() is ReadLock || target_pagetable_lock_perm.state() is WriteLock,
        target_write_held == (target_pagetable_lock_perm.state() is WriteLock),
        target_pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        target_pagetable_lock_perm.state() is ReadLock ==> old(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), target_pagetable_lock_perm.token()),
        target_pagetable_lock_perm.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Write),
        target_pagetable_lock_perm.state() is WriteLock ==> target_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(target_va))),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(target_va), spec_v2l3index(target_va)), spec_v2l2index(target_va))
            == (RwLockState::Write { thrd_id: window_perm.thread_id(), lock_id: window_perm.token() }),
        share_mapping_4k_leaf_ready(old(krnl), source_pagetable, target_pagetable, target_container, source_va, target_va),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        *final(krnl) == (KernelK { pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, pg_arr: final(krnl).pg_arr, ..*old(krnl) }),
        final(krnl).pt_mp.unchanged_except(&old(krnl).pt_mp, target_pagetable),
        final(krnl).pt_lower.view() == old(krnl).pt_lower.view().insert(target_pagetable, final(krnl).pt_lower.view().spec_index(target_pagetable)),
        final(krnl).pt_mp.spec_index(target_pagetable).locking_thread() == old(krnl).pt_mp.spec_index(target_pagetable).locking_thread(),
        final(krnl).pt_mp.spec_index(target_pagetable).view().higher == old(krnl).pt_mp.spec_index(target_pagetable).view().higher,
        !target_write_held ==> final(krnl).pt_mp.spec_index(target_pagetable).view() == old(krnl).pt_mp.spec_index(target_pagetable).view(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_4k()
            == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().insert(target_va, whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_va)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).to_u(LockStateU::Unlocked).mapping_4k
            == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).to_u(LockStateU::Unlocked).mapping_4k.insert(target_va,
                whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).to_u(LockStateU::Unlocked).mapping_4k.spec_index(source_va)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_2m() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_1g() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g(),
        final(krnl).pt_mp.spec_index(target_pagetable).view().higher.pci.mapping_counts() == old(krnl).pt_mp.spec_index(target_pagetable).view().higher.pci.mapping_counts(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.pt_window_locks == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.pt_window_locks,
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(p, i)]
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(p, i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(p, i),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus,
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_page_map(p).entry_lock(i).l1_table()]
            pei_valid(i) && !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(p, i) ==> !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(p, i),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_tables.dom() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_tables.dom(),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index|
            #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(l4i, l3i, l2i)]
            #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(l4i, l3i, l2i)]
            old(krnl).pt_mp.spec_index(target_pagetable).view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(l4i, l3i, l2i)
                    == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(l4i, l3i, l2i),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        forall|w: WindowVa| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_view(w)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w),
{
    let source_indices = va2index(source_va);
    let target_indices = va2index(target_va);
    proof {
        pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, source_pagetable); pagetable_objects_wf_at(krnl.pt_mp, target_pagetable);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
    }
    assert({
        &&& spec_index2va(source_indices) == source_va
        &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).spec_resolve_mapping_4k_l1(source_indices.0, source_indices.1, source_indices.2, source_indices.3) is Some
    }) by {
        spec_va_4k_index_roundtrip_at(source_va, source_indices.0, source_indices.1, source_indices.2, source_indices.3);
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).wf_mapping_4k_at(source_indices.0, source_indices.1, source_indices.2, source_indices.3);
    };
    let source_entry;
    {
        let source = krnl.pt_mp.borrow_typed(source_pagetable, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(source_pagetable_lock_perm));
        let tracked source_lower = krnl.pt_lower.borrow().tracked_borrow(source_pagetable);
        source_entry = source.higher.resolve_mapping_4k_l1(Tracked(source_lower), Ghost(source_pagetable), Tracked(&*lctx), source_indices.0, source_indices.1, source_indices.2,
            source_indices.3).2.unwrap();
    }
    proof {
        assert(KERNEL_MEM_END_L4INDEX <= target_indices.0 && spec_index2va(target_indices) == target_va) by { spec_va_4k_index_roundtrip_at(target_va, target_indices.0, target_indices.1, target_indices.2, target_indices.3); };
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).window_locked_by_thread(target_indices.0, target_indices.1, target_indices.2, lctx.thread_id())) by {
            pagetable_window_typed_lock_map_aligned_at(krnl.pt_mp, krnl.pt_lower.view(), lctx.pagetable_window_lock_map(), lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable, window_of(target_va));
            spec_va_4k_index_roundtrip_at(window_of(target_va).va, target_indices.0, target_indices.1, target_indices.2, 0);
        };
    }
    let target_l2_ptr;
    let target_l1_ptr;
    proof { pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable); }
    {
        let target = krnl.pt_mp.borrow_typed(target_pagetable, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(target_pagetable_lock_perm));
        let tracked target_lower = krnl.pt_lower.borrow().tracked_borrow(target_pagetable);
        let target_l3_entry = target.higher.resolve_mapping_4k_l3(target_indices.0, target_indices.1).0.unwrap();
        target_l2_ptr = target_l3_entry.addr;
        target_l1_ptr = target.higher.get_entry_l2(Tracked(target_lower), Ghost(target_pagetable), Tracked(&*lctx), target_indices.0, target_indices.1, target_indices.2,
            &target_l3_entry).unwrap().addr;
    }
    proof {
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).spec_nonempty_4k_l1(target_indices.0, target_indices.1, target_indices.2, target_indices.3) is None) by {
            let target_c = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
            target_c.higher.spec_resolve_mapping_l3_some_implies_spec_nonempty_l3_eq(target_indices.0, target_indices.1);
            target_c.spec_resolve_mapping_l2_some_implies_spec_nonempty_l2_eq(target_indices.0, target_indices.1, target_indices.2);
            target_c.wf_mapping_4k_at(target_indices.0, target_indices.1, target_indices.2, target_indices.3);
        };
    }
    let pg_ptr = source_entry.addr;
    let pg_idx = page_ptr2page_index(pg_ptr);
    proof {
        assert({
            &&& index_valid(NUM_PAGES, pg_idx)
            &&& krnl.pg_arr.spec_index(pg_idx).view().view().state is Mapped4k
            &&& !lctx.page_lock_map().dom().contains(pg_idx)
            &&& krnl.pg_arr.lock_id_by_index(pg_idx).major == MAPPED_PAGE_LOCK_MAJOR
        }) by { page_ptr_valid_implies_page_index_valid(); mapped_4k_page_pagetable_wf_pagetable_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, source_pagetable, source_va); };
    }
    let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
    let ghost locked_k = *krnl;
    proof {
        assert({
            &&& krnl.pg_arr.inv()
            &&& krnl.pg_arr.spec_index(pg_idx).view().inv()
        }) by { page_array_wf_implies_page_array_inv(krnl.pg_arr); };
        assert({
            &&& !krnl.pg_arr.spec_index(pg_idx).view().view().mappings().contains((target_pagetable, target_va))
            &&& krnl.pg_arr.spec_index(pg_idx).view().view().ref_count < usize::MAX
        }) by {
            mapped_4k_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pg_idx, target_pagetable, target_va);
            mapped_4k_page_ref_count_lt_usize_max(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pg_idx, krnl.ctn_mp, krnl.prc_mp, krnl.it_mp);
        };
    }
    page_array_add_4k_mapping(&mut krnl.pg_arr, pg_idx, target_pagetable, target_va, Tracked(&*lctx), Tracked(&page_lock_perm));
    if target_write_held {
        pagetable_map_insert_4k_wlocked(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), target_pagetable, target_indices, target_l2_ptr, target_l1_ptr, &source_entry,
            Tracked(window_perm), Tracked(&mut *lctx), Tracked(target_pagetable_lock_perm));
    } else {
        pagetable_map_insert_4k(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), target_pagetable, target_indices, target_l2_ptr, target_l1_ptr, &source_entry,
            Tracked(window_perm), Tracked(&mut *lctx), Tracked(target_pagetable_lock_perm));
    }
    proof {
        assert(share_one_mapping_4k_eof_transition_framing(locked_k, *krnl, pg_idx, source_pagetable, source_va, target_pagetable, target_va)) by {
            reveal(share_one_mapping_4k_eof_transition_framing);
            if target_write_held { locked_k.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable); }
            else { locked_k.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable); }
        };
        share_one_mapping_4k_eof(locked_k, *krnl, pg_idx, source_pagetable, source_va, target_pagetable, target_va, target_process, target_container, target_thread);
    }
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof {
        assert(typed_lock_maps_unchanged(old(lctx), lctx)) by { absent_key_implies_map_insert_remove_eq_map(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write }); };
    }
}
}

// ---- share_mapping_4k_precheck_helpers.rs ----
verus! {
/// Reads the runtime owner of the page behind source leaf `i` under a transient page write lock and checks it against `target_container`.
/// The source table is held in either mode; only this thread's held 2M windows keep their leaves across the closing step boundary.
pub(super) fn share_mapping_4k_source_owner_check_at(
    krnl: &mut KernelK, source_range: &VaRange4k, i: usize, target_thread: RwLockThreadPtr, target_process: RwLockProcessPtr, target_container: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot,
    target_pagetable: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: bool)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
            ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.lock_id_by_index(held_page).major < MAPPED_PAGE_LOCK_MAJOR,
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(krnl).thrd_mp.dom().contains(target_thread),
        old(lctx).thread_lock_map().dom().contains(target_thread),
        mmap_4k_quota_thread_container_compatible(old(krnl), old(lctx), target_thread, target_container),
        old(krnl).prc_mp.dom().contains(target_process),
        old(krnl).prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container,
        old(krnl).prc_mp.spec_index(target_process).view_rodata().view().pt_ptr == target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(lctx).pagetable_lock_map().dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        source_pagetable_lock_perm.state() is ReadLock || source_pagetable_lock_perm.state() is WriteLock,
        source_pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock ==> old(krnl).pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        source_pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, window_of(source_range.view().spec_index(i as int))), TypedLockMode::Write),
        source_pagetable_lock_perm.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Write),
        source_pagetable_lock_perm.state() is WriteLock ==> source_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(source_pagetable).locking_thread()->Write_lock_id,
        source_range.wf(),
        i < source_range.len,
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.kernel_l4_end <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(i as int)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
        old(steps).snapshot_k() == *old(krnl) ==> final(steps).view() == old(steps).view(),
        final(steps).snapshot_k() == *final(krnl),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        mmap_4k_quota_thread_container_compatible(final(krnl), final(lctx), target_thread, target_container),
        final(krnl).prc_mp.dom().contains(target_process),
        final(krnl).prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container,
        final(krnl).prc_mp.spec_index(target_process).view_rodata().view().pt_ptr == target_pagetable,
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_threads_unchanged(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx)),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        held_schedulers_unchanged(old(krnl).sched_mp, final(krnl).sched_mp, old(lctx)),
        held_pcid_allocators_unchanged(old(krnl).pcid_allc_mp, final(krnl).pcid_allc_mp, old(lctx)),
        held_cpu_sets_unchanged(old(krnl).cpu_set_mp, final(krnl).cpu_set_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Write)
            ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Write)
            ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable),
        source_pagetable_lock_perm.state() is ReadLock ==> final(krnl).pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        final(krnl).ctn_mp.dom().contains(target_container),
        final(krnl).ctn_mp.spec_index(target_container).view().uppertree_seq == old(krnl).ctn_mp.spec_index(target_container).view().uppertree_seq,
        ret == share_mapping_4k_leaf_owner_compatible(old(krnl), source_pagetable, target_container, source_range.view().spec_index(i as int)),
{
    hide(Set::is_empty);
    let source_va = source_range.index(i);
    let source_indices = va2index(source_va);
    proof {
        pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp);
        pagetable_objects_wf_at(krnl.pt_mp, source_pagetable);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
        assert({
            &&& spec_index2va(source_indices) == source_va
            &&& krnl.pt_mp.spec_index(source_pagetable).view().higher.kernel_l4_end <= source_indices.0
            &&& pei_valid(source_indices.0) && pei_valid(source_indices.1) && pei_valid(source_indices.2) && pei_valid(source_indices.3)
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).spec_resolve_mapping_4k_l1(source_indices.0, source_indices.1, source_indices.2, source_indices.3) is Some
        }) by {
            source_range.wf_implies_view_index_is_start_plus_offset(); spec_v2l4index_monotonic(source_range.start, source_va); spec_va_4k_valid_implies_indices_valid();
            spec_va_4k_index_roundtrip_at(source_va, source_indices.0, source_indices.1, source_indices.2, source_indices.3);
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).wf_mapping_4k_at(source_indices.0, source_indices.1, source_indices.2, source_indices.3);
        };
    }
    let source_entry;
    {
        let source = krnl.pt_mp.borrow_typed(source_pagetable, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(source_pagetable_lock_perm));
        let tracked source_lower = krnl.pt_lower.borrow().tracked_borrow(source_pagetable);
        source_entry = source.higher.resolve_mapping_4k_l1(Tracked(source_lower), Ghost(source_pagetable), Tracked(&*lctx), source_indices.0, source_indices.1, source_indices.2,
            source_indices.3).2.unwrap();
    }
    let page_compatible = if source_entry.is_io {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            kernel_cpu_process_thread_nonlock_fields_unchanged_for_equal(old(krnl), &*krnl);
            kernel_endpoint_nonlock_fields_unchanged_for_equal(old(krnl).edp_mp, krnl.edp_mp);
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        }
        false
    } else {
        let pg_ptr = source_entry.addr;
        let pg_idx = page_ptr2page_index(pg_ptr);
        proof {
            assert({
                &&& index_valid(NUM_PAGES, pg_idx)
                &&& krnl.pg_arr.spec_index(pg_idx).view().view().state is Mapped4k
                &&& krnl.ctn_mp.dom().contains(krnl.pg_arr.spec_index(pg_idx).view().view().owning_ctn)
            }) by {
                page_ptr_valid_implies_page_index_valid(); mapped_4k_page_pagetable_wf_pagetable_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, source_pagetable, source_va);
                container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, target_thread);
            };
        }
        let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
        let page_owner;
        {
            proof { assert(krnl.pg_arr.inv()) by { page_array_wf_implies_page_array_inv(krnl.pg_arr); }; }
            let page = krnl.pg_arr.borrow_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm));
            page_owner = page.owning_ctn;
        }
        proof { mapped_4k_page_pagetable_wf_pagetable_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, source_pagetable, source_va); }
        let page_compatible;
        if page_owner == target_container {
            page_compatible = true;
        } else {
            proof {
                assert({
                    &&& container_objects_wf(krnl.ctn_mp)
                    &&& container_tree_wf(krnl.rt_ctn, krnl.ctn_mp)
                    &&& krnl.ctn_mp.dom().contains(page_owner)
                    &&& krnl.ctn_mp.dom().contains(target_container)
                }) by { container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, target_thread); };
            }
            page_compatible = container_tree_check_is_ancestor(krnl.rt_ctn, &krnl.ctn_mp, page_owner, target_container);
        }
        krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
        proof {
            assert(typed_lock_maps_unchanged(old(lctx), lctx)) by {
                absent_key_implies_map_insert_remove_eq_map(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
            };
        }
        page_compatible
    };
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(*old(krnl))) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
        };
        let ghost boundary_lctx = *lctx;
        krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
        assert({
            &&& krnl.ctn_mp.dom().contains(target_container)
            &&& krnl.ctn_mp.spec_index(target_container).view().uppertree_seq == old(krnl).ctn_mp.spec_index(target_container).view().uppertree_seq
        }) by { container_thread_wf_thread_at(old(krnl).ctn_mp, old(krnl).thrd_mp, target_thread); };
        assert({
            &&& krnl.prc_mp.dom().contains(target_process)
            &&& krnl.prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container
            &&& krnl.prc_mp.spec_index(target_process).view_rodata().view().pt_ptr == target_pagetable
        }) by { process_pagetable_wf_pagetable_at(krnl.prc_mp, krnl.pt_mp, target_pagetable); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target_process); };
    }
    page_compatible
}
} // verus!
