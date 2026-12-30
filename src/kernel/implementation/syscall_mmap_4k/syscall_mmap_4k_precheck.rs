// Module group: `syscall_mmap_4k_precheck`, `syscall_mmap_4k_map_owned`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_mmap_4k_spec::mmap_4k_progress_after_leaf;
#[cfg(verus_keep_ghost)]
use super::syscall_mmap_4k_map_owned_eof::{map_owned_4k_page_eof, map_owned_4k_page_eof_transition_framing};

// ---- syscall_mmap_4k_precheck.rs ----
verus! {
/// Result of the PageTable checks that precede construction for mmap(4K).
pub(super) enum Mmap4kPrecheck {
    Ready,
    Invalid,
    InUse,
}

    /// Check the range's inclusive index interval for 4K leaves and each of its pages for a covering 2M or 1G leaf, under a
    /// read or write lock on the pagetable; under a read lock the caller holds the range's 2M windows. Only an interval known
    /// to hold a 4K leaf is scanned for its first leaf, which is returned as the witness, so every read entry lies in the
    /// interval. No krnl or LocalContext state changes.
    pub(super) fn mmap_4k_precheck(krnl: &KernelK, range: &VaRange4k, pagetable_ptr: RwLockPageTableRoot, Tracked(lctx): Tracked<&LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>)
        -> (ret: (Mmap4kPrecheck, Ghost<Option<(L4Index, L3Index, L2Index, L1Index)>>))
        requires
            krnl.inv(),
            krnl.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
            range.wf(),
            range.len > 0,
            krnl.pt_mp.dom().contains(pagetable_ptr),
            pagetable_lock_perm.thread_id() == lctx.thread_id(),
            pagetable_lock_perm.state() is WriteLock || pagetable_lock_perm.state() is ReadLock,
            pagetable_lock_perm.state() is WriteLock ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
            pagetable_lock_perm.state() is WriteLock ==> pagetable_lock_perm.token() == krnl.pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
            pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
            pagetable_lock_perm.state() is ReadLock ==> krnl.pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(lctx.thread_id(), pagetable_lock_perm.token()),
            pagetable_lock_perm.state() is ReadLock ==> forall|w: WindowVa| #![trigger lctx.pagetable_window_lock_map().dom().contains((pagetable_ptr, w))] va_range_2m_windows(*range).contains(w)
                ==> lctx.pagetable_window_lock_map().dom().contains((pagetable_ptr, w)),
        ensures
            ret.0 is Ready ==> {
                let pagetable = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
                let end_va = range.view().spec_index((range.len - 1) as int);
                &&& pagetable.kernel_l4_end() <= spec_v2l4index(range.start)
                &&& pagetable.spec_mapping_4k_va_range_empty(range.start, end_va)
                &&& pagetable.spec_mapping_4k_va_range_buildable(range)
                &&& forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < range.len ==> {
                    let indices = spec_va2index(range.view().spec_index(j));
                    &&& !pagetable.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                    &&& !pagetable.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                }
            },
            (ret.0 is Invalid) == (spec_va2index(range.start).0 < krnl.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end),
            !(ret.0 is Invalid) ==> {
                let pagetable = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
                let end_va = range.view().spec_index((range.len - 1) as int);
                (ret.0 is InUse) == !(pagetable.spec_mapping_4k_range_empty(spec_va2index(range.start), spec_va2index(end_va))
                    && forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < range.len ==> {
                        let indices = spec_va2index(range.view().spec_index(j));
                        &&& !pagetable.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                        &&& !pagetable.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                        &&& !pagetable.mapping_4k().dom().contains(range.view().spec_index(j))
                    })
            },
            ret.1.view() is Some ==> {
                let found = ret.1.view()->Some_0;
                &&& ret.0 is InUse
                &&& pei_valid(found.0) && pei_valid(found.1) && pei_valid(found.2) && pei_valid(found.3)
                &&& spec_l4_index_path_le(spec_va2index(range.start), found)
                &&& spec_l4_index_path_le(found, spec_va2index(range.view().spec_index((range.len - 1) as int)))
                &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(spec_index2va(found))
            },
            ret.0 is InUse && ret.1.view() is None ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).spec_mapping_4k_range_empty(spec_va2index(range.start),
                spec_va2index(range.view().spec_index((range.len - 1) as int))),
            ret.0 is InUse && ret.1.view() is None ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).spec_mapping_4k_va_range_empty(range.start, range.view().spec_index((range.len - 1) as int)),
    {
        let range_len = range.len;
        let range_start = range.start;
        let end_index = range_len - 1;
        let end_va = range.index(end_index);
        assert(end_va == spec_va_add_range_4k(range_start, end_index)) by { range.wf_implies_view_index_is_start_plus_offset(); };
        let start_indices = va2index(range_start);
        proof {
            assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).inv()) by { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr); };
            assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
                pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
            };
        }
        let pagetable = krnl.pt_mp.borrow_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
        let tracked lower = krnl.pt_lower.borrow().tracked_borrow(pagetable_ptr);
        if start_indices.0 < pagetable.higher.kernel_l4_end { return (Mmap4kPrecheck::Invalid, Ghost(None)); }
        proof { broadcast use spec_index2va_2m_valid, spec_va_4k_valid_index_roundtrip; }
        if !pagetable.higher.mapping_4k_va_range_empty(Tracked(lower), Ghost(pagetable_ptr), Tracked(lctx), range_start, end_va) {
            proof { broadcast use spec_va_4k_valid_index_roundtrip; }
            let found = pagetable.higher.next_mapped_4k_from(Tracked(lower), Ghost(pagetable_ptr), Tracked(lctx), Ghost(spec_va2index(end_va)), start_indices);
            return (Mmap4kPrecheck::InUse, Ghost(found));
        }
        if !pagetable.higher.mapping_4k_va_range_buildable(Tracked(lower), Ghost(pagetable_ptr), Tracked(lctx), range) { return (Mmap4kPrecheck::InUse, Ghost(None)); }
        (Mmap4kPrecheck::Ready, Ghost(None))
    }
}

// ---- syscall_mmap_4k_map_owned.rs ----
verus! {

    /// Publish one staged 4K page at a fresh virtual address whose L1 table
    /// already exists.
    ///
    /// The caller holds the page and owner-thread write locks, the target page
    /// table's big read lock, and the 2M window of `va`. The thread lock is
    /// needed because mapping consumes the page from its temporary allocation
    /// cache and charges its quota. Hidden page/thread metadata is updated while
    /// the krnl phase is Acquire; the published PTE store into the window half
    /// closes the section into Release. The caller later ends the krnl step,
    /// which observes the changed `PageTableU` and records exactly one
    /// non-stuttering transition.
    pub(super) fn map_owned_4k_page(
        krnl: &mut KernelK, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, va: VAddr, Tracked(lctx): Tracked<&mut LocalContext>,
        page_lock_perm: Tracked<&LockPerm>, thread_lock_perm: Tracked<&LockPerm>, pagetable_lock_perm: Tracked<&LockPerm>, window_perm: Tracked<&LockPerm>,
    )
        requires
            old(krnl).inv(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(lctx).lock_phase() is Acquire,
            page_ptr_valid(pg_ptr),
            va_4k_valid(va),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
            old(krnl).pt_mp.dom().contains(pagetable_ptr),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= spec_va2index(va).0,
            pei_valid(spec_va2index(va).0),
            pei_valid(spec_va2index(va).1),
            pei_valid(spec_va2index(va).2),
            pei_valid(spec_va2index(va).3),
            old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr }),
            old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 1,
            typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
            page_lock_perm.view().state() is WriteLock,
            page_lock_perm.view().thread_id() == old(lctx).thread_id(),
            page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            thread_lock_perm.view().state() is WriteLock,
            thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
            thread_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
            pagetable_lock_perm.view().state() is ReadLock,
            pagetable_lock_perm.view().thread_id() == old(lctx).thread_id(),
            old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.view().token()),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(va) == false,
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l2(spec_va2index(va).0, spec_va2index(va).1, spec_va2index(va).2) is Some,
            old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, window_of(va))),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(spec_va2index(va).0, spec_va2index(va).1, spec_va2index(va).2, old(lctx).thread_id()),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_locking_thread(
                whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(spec_va2index(va).0, spec_va2index(va).1), spec_va2index(va).2) == (RwLockState::Write { thrd_id: window_perm.view().thread_id(), lock_id: window_perm.view().token() }),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Page(page_ptr2page_index(pg_ptr)), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(page_ptr2page_index(pg_ptr)), mode: TypedLockMode::Write, }),
            final(lctx).lock_phase() is Release,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
            typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
            page_lock_perm.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
            thread_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list,
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            !thread_is_dangling(final(krnl).thrd_mp.spec_index(thrd_ptr)),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
                temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
                quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
                syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
                ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
            }),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().remove(pg_ptr),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k - 1,
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == mmap_4k_progress_after_leaf(old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            !final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            final(krnl).pt_mp == old(krnl).pt_mp,
            final(krnl).pt_lower.view() == old(krnl).pt_lower.view().insert(pagetable_ptr, final(krnl).pt_lower.view().spec_index(pagetable_ptr)),
            final(krnl).pg_arr.entries_unchanged_except(&old(krnl).pg_arr, page_ptr2page_index(pg_ptr)),
            final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
            *final(krnl) == (KernelK { pt_lower: final(krnl).pt_lower, pg_arr: final(krnl).pg_arr, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) }),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == PageState::Mapped4k,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().perm_4k.view() is Some,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().perm_4k.view().unwrap().is_init(),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().perm_4k.view().unwrap().addr() == pg_ptr,
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().perm_4k.view().unwrap().value().view() == Seq::new(PAGE_SZ_4K as nat, |i: int| 0u8),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().mappings() == Set::empty().insert((pagetable_ptr, va)),
            final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().ref_count == 1,
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_4k()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().insert(va,
                    MapEntry { is_io: false, addr: pg_ptr, present: true, write: true, execute_disable: false, owning_ctn: Ghost(final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn), }),
            forall|v: VAddr|
                #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(v)]
                #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(v)]
                v != va ==> {
                    let pre = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
                    let post = whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr);
                    &&& post.mapping_4k().dom().contains(v) == pre.mapping_4k().dom().contains(v)
                    &&& pre.mapping_4k().dom().contains(v) ==> post.mapping_4k().spec_index(v) == pre.mapping_4k().spec_index(v)
                },
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_1g(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).page_closure() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).page_closure(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).lower.pt_window_locks == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
            forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).lower.l2_locking_thread(p, i)]
                whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).lower.l2_locking_thread(p, i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_locking_thread(p, i),
            forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).lower.l2_page_map(p).entry_lock(i).l1_table()]
                pei_valid(i) && !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry_hides_l1(p, i) ==> !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry_hides_l1(p, i),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus,
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId|
                #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(l4i, l3i, l2i, thread_id)]
                whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(l4i, l3i, l2i, thread_id)
                    == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_locked_by_thread(l4i, l3i, l2i, thread_id),
    {
        let pg_idx = page_ptr2page_index(pg_ptr);
        let indices = va2index(va);
        assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).inv() && krnl.pg_arr.inv() && krnl.pg_arr.spec_index(pg_idx).view().inv()
            && krnl.pg_arr.spec_index(pg_idx).view().view().addr == pg_ptr && krnl.thrd_mp.perms_wf()
            && krnl.thrd_mp.spec_index(thrd_ptr).inv()) by {
            pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr); page_ptr_valid_implies_page_index_valid();
            page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx);
            thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        };
        proof {
            pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
            assert(spec_index2va(indices) == va) by { spec_va_4k_index_roundtrip_at(va, indices.0, indices.1, indices.2, indices.3); };
        }
        let target_l2_ptr;
        let target_l1_ptr;
        {
            let pagetable = krnl.pt_mp.borrow_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), pagetable_lock_perm);
            let tracked lower = krnl.pt_lower.borrow().tracked_borrow(pagetable_ptr);
            let l3_entry = pagetable.higher.resolve_mapping_4k_l3(indices.0, indices.1).0.unwrap();
            target_l2_ptr = l3_entry.addr;
            target_l1_ptr = pagetable.higher.get_entry_l2(Tracked(lower), Ghost(pagetable_ptr), Tracked(&*lctx), indices.0, indices.1, indices.2, &l3_entry).unwrap().addr;
        }

        let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
        let page_owner;
        {
            let page = krnl.pg_arr.borrow_mut_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), page_lock_perm);
            let tracked mut perm = page.perm_4k.borrow_mut().tracked_take();
            zero_4k_page(pg_ptr, Tracked(&mut perm));
            proof { *page.perm_4k.borrow_mut() = Some(perm); }
            page_owner = page.owning_ctn;
            page.state = PageState::Mapped4k;
            page.mappings = Ghost(Set::empty().insert((pagetable_ptr, va)));
            page.ref_count = 1;
        } {
            let thread = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), thread_lock_perm);
            thread.temp_allc_cache_4k = Ghost(thread.temp_allc_cache_4k.view().remove(pg_ptr));
            thread.quota_4k = thread.quota_4k - 1;
            thread.syscall_progress = Ghost(mmap_4k_progress_after_leaf(thread.syscall_progress.view()));
        }
        proof { assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }; }
        let target_entry = MapEntry { is_io: false, addr: pg_ptr, present: true, write: true, execute_disable: false, owning_ctn: Ghost(page_owner) };
        pagetable_map_insert_4k(&krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, indices, target_l2_ptr, target_l1_ptr, &target_entry, window_perm, Tracked(&mut *lctx),
            pagetable_lock_perm);
        proof {
            lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx));
            assert(map_owned_4k_page_eof_transition_framing(*old(krnl), *krnl, pg_ptr, thrd_ptr, pagetable_ptr, va)) by { reveal(map_owned_4k_page_eof_transition_framing); };
            map_owned_4k_page_eof(*old(krnl), *krnl, pg_ptr, thrd_ptr, pagetable_ptr, va);
        }
    }
}
