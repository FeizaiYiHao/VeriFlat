use vstd::prelude::*;
verus! {
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;

/// EOF closure of `KernelK::retype_page_to_pagetable_and_insert`: the permission leaf.
proof fn retype_page_to_pagetable_and_insert_eof_perms(
    old_k: KernelK, new_k: KernelK, old_lctx: LocalContext, new_lctx: LocalContext, pg_ptr: PagePtr, higher: PageTableHigher,
    lower: PageTableLower, lock_perm: LockPerm,
)
    requires
        !old_k.pt_mp.dom().contains(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().insert(pg_ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(ptr)] #![trigger old_k.pt_mp.spec_index(ptr)] old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.spec_index(ptr) == old_k.pt_mp.spec_index(ptr),
        new_k.pt_mp.spec_index(pg_ptr).is_init(),
        new_k.pt_mp.spec_index(pg_ptr).view().higher == higher,
        new_k.pt_mp.spec_index(pg_ptr).view().lower_backup.view() == lower,
        new_k.pt_mp.spec_index(pg_ptr).write_lock_perm_match(&lock_perm),
        lock_perm.thread_id() == new_lctx.thread_id(),
        new_k.pt_lower.view() == old_k.pt_lower.view().insert(pg_ptr, lower),
        forall|r: RwLockPageTableRoot|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            old_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        new_lctx.thread_id() == old_lctx.thread_id(),
        typed_lock_maps_inserted(&old_lctx, &new_lctx, KernelObjId::PageTable(pg_ptr), TypedHeldLock { lock_id: new_k.pt_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
    ensures
        pagetable_perms_wf(old_k.pt_mp) && new_k.pt_mp.perms_wf() ==> pagetable_perms_wf(new_k.pt_mp),
{
    assert(pagetable_perms_wf(old_k.pt_mp) && new_k.pt_mp.perms_wf() ==> pagetable_perms_wf(new_k.pt_mp)) by { reveal(pagetable_perms_wf); };
}

/// EOF closure of `KernelK::retype_page_to_pagetable_and_insert`: the lower-half leaf.
proof fn retype_page_to_pagetable_and_insert_eof_lower(
    old_k: KernelK, new_k: KernelK, old_lctx: LocalContext, new_lctx: LocalContext, pg_ptr: PagePtr, higher: PageTableHigher,
    lower: PageTableLower, lock_perm: LockPerm,
)
    requires
        !old_k.pt_mp.dom().contains(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().insert(pg_ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(ptr)] #![trigger old_k.pt_mp.spec_index(ptr)] old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.spec_index(ptr) == old_k.pt_mp.spec_index(ptr),
        new_k.pt_mp.spec_index(pg_ptr).is_init(),
        new_k.pt_mp.spec_index(pg_ptr).view().higher == higher,
        new_k.pt_mp.spec_index(pg_ptr).view().lower_backup.view() == lower,
        new_k.pt_mp.spec_index(pg_ptr).write_lock_perm_match(&lock_perm),
        lock_perm.thread_id() == new_lctx.thread_id(),
        new_k.pt_lower.view() == old_k.pt_lower.view().insert(pg_ptr, lower),
        forall|r: RwLockPageTableRoot|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            old_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        new_lctx.thread_id() == old_lctx.thread_id(),
        typed_lock_maps_inserted(&old_lctx, &new_lctx, KernelObjId::PageTable(pg_ptr), TypedHeldLock { lock_id: new_k.pt_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
    ensures
        pagetable_lower_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_wf(new_k.pt_mp, new_k.pt_lower.view()),
{
    assert(pagetable_lower_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_wf(new_k.pt_mp, new_k.pt_lower.view())) by { reveal(pagetable_lower_wf); };
}

/// EOF closure of `KernelK::retype_page_to_pagetable_and_insert`: the page-mapping leaf.
proof fn retype_page_to_pagetable_and_insert_eof_page_mappings(
    old_k: KernelK, new_k: KernelK, old_lctx: LocalContext, new_lctx: LocalContext, pg_ptr: PagePtr, higher: PageTableHigher,
    lower: PageTableLower, lock_perm: LockPerm,
)
    requires
        !old_k.pt_mp.dom().contains(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().insert(pg_ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(ptr)] #![trigger old_k.pt_mp.spec_index(ptr)] old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.spec_index(ptr) == old_k.pt_mp.spec_index(ptr),
        new_k.pt_mp.spec_index(pg_ptr).is_init(),
        new_k.pt_mp.spec_index(pg_ptr).view().higher == higher,
        new_k.pt_mp.spec_index(pg_ptr).view().lower_backup.view() == lower,
        new_k.pt_mp.spec_index(pg_ptr).write_lock_perm_match(&lock_perm),
        lock_perm.thread_id() == new_lctx.thread_id(),
        new_k.pt_lower.view() == old_k.pt_lower.view().insert(pg_ptr, lower),
        forall|r: RwLockPageTableRoot|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            old_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        new_lctx.thread_id() == old_lctx.thread_id(),
        typed_lock_maps_inserted(&old_lctx, &new_lctx, KernelObjId::PageTable(pg_ptr), TypedHeldLock { lock_id: new_k.pt_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
    ensures
        page_mappings_pagetable_wf(old_k.pt_mp, old_k.pt_lower.view(), old_k.pg_arr) ==> page_mappings_pagetable_wf(new_k.pt_mp, new_k.pt_lower.view(), new_k.pg_arr),
{
    assert(page_mappings_pagetable_wf(old_k.pt_mp, old_k.pt_lower.view(), old_k.pg_arr) ==> page_mappings_pagetable_wf(new_k.pt_mp, new_k.pt_lower.view(), new_k.pg_arr)) by {
        reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf); reveal(PageTableHigher::wf_l4);
    };
}

/// EOF closure of `KernelK::retype_page_to_pagetable_and_insert`: the window-holder and hidden-entry leaves.
proof fn retype_page_to_pagetable_and_insert_eof_window_leaves(
    old_k: KernelK, new_k: KernelK, old_lctx: LocalContext, new_lctx: LocalContext, pg_ptr: PagePtr, higher: PageTableHigher,
    lower: PageTableLower, lock_perm: LockPerm,
)
    requires
        !old_k.pt_mp.dom().contains(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().insert(pg_ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(ptr)] #![trigger old_k.pt_mp.spec_index(ptr)] old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.spec_index(ptr) == old_k.pt_mp.spec_index(ptr),
        new_k.pt_mp.spec_index(pg_ptr).is_init(),
        new_k.pt_mp.spec_index(pg_ptr).view().higher == higher,
        new_k.pt_mp.spec_index(pg_ptr).view().lower_backup.view() == lower,
        new_k.pt_mp.spec_index(pg_ptr).write_lock_perm_match(&lock_perm),
        lock_perm.thread_id() == new_lctx.thread_id(),
        new_k.pt_lower.view() == old_k.pt_lower.view().insert(pg_ptr, lower),
        forall|r: RwLockPageTableRoot|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            old_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        new_lctx.thread_id() == old_lctx.thread_id(),
        typed_lock_maps_inserted(&old_lctx, &new_lctx, KernelObjId::PageTable(pg_ptr), TypedHeldLock { lock_id: new_k.pt_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
    ensures
        pagetable_window_holders_hold_pagetable(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_leaves_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_l1_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_stale_cpus_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
{
    assert(pagetable_window_holders_hold_pagetable(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_window_holders_hold_pagetable);
        retype_page_to_pagetable_and_insert_eof_new_table_windows(new_k, pg_ptr, higher, lower);
    };
    assert(pagetable_hidden_leaves_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_leaves_only_when_locked(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_hidden_leaves_only_when_locked);
    };
    assert(pagetable_hidden_l1_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_l1_only_when_locked(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_hidden_l1_only_when_locked);
    };
    assert(pagetable_window_stale_cpus_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_stale_cpus_only_when_locked(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_window_stale_cpus_only_when_locked);
    };
}

/// EOF closure of `KernelK::retype_page_to_pagetable_and_insert`: the new table is empty and write-held by this thread,
/// so it has no window, and the page-table invariants and the window alignment carry over.
pub(super) proof fn retype_page_to_pagetable_and_insert_eof(
    section_start: KernelK, old_k: KernelK, new_k: KernelK, old_lctx: LocalContext, new_lctx: LocalContext, pg_ptr: PagePtr, higher: PageTableHigher,
    lower: PageTableLower, lock_perm: LockPerm,
)
    requires
        !old_k.pt_mp.dom().contains(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().insert(pg_ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(ptr)] #![trigger old_k.pt_mp.spec_index(ptr)] old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.spec_index(ptr) == old_k.pt_mp.spec_index(ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.lock_id_by_key(ptr)] #![trigger old_k.pt_mp.lock_id_by_key(ptr)]
            old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.lock_id_by_key(ptr) == old_k.pt_mp.lock_id_by_key(ptr),
        new_k.pt_mp.spec_index(pg_ptr).is_init(),
        new_k.pt_mp.spec_index(pg_ptr).view().higher == higher,
        new_k.pt_mp.spec_index(pg_ptr).view().lower_backup.view() == lower,
        new_k.pt_mp.spec_index(pg_ptr).write_lock_perm_match(&lock_perm),
        lock_perm.thread_id() == new_lctx.thread_id(),
        new_k.pt_lower.view() == old_k.pt_lower.view().insert(pg_ptr, lower),
        forall|r: RwLockPageTableRoot|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            old_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        new_lctx.thread_id() == old_lctx.thread_id(),
        typed_lock_maps_inserted(&old_lctx, &new_lctx, KernelObjId::PageTable(pg_ptr), TypedHeldLock { lock_id: new_k.pt_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
    ensures
        other_threads_holdings_kept(section_start, old_k, old_lctx.thread_id())
            ==> other_threads_holdings_kept(section_start, new_k, old_lctx.thread_id()),
        whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), pg_ptr) == (WholePageTable { higher, lower }),
        pagetable_perms_wf(old_k.pt_mp) && new_k.pt_mp.perms_wf() ==> pagetable_perms_wf(new_k.pt_mp),
        pagetable_lower_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_wf(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_leaves_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_l1_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_stale_cpus_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_lower_backup_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_backup_wf(new_k.pt_mp, new_k.pt_lower.view()),
        page_mappings_pagetable_wf(old_k.pt_mp, old_k.pt_lower.view(), old_k.pg_arr) ==> page_mappings_pagetable_wf(new_k.pt_mp, new_k.pt_lower.view(), new_k.pg_arr),
        pagetable_window_typed_lock_map_aligned(old_k.pt_mp, old_k.pt_lower.view(), old_lctx.pagetable_window_lock_map(), old_lctx.pagetable_lock_map(), old_lctx.thread_id())
            ==> pagetable_window_typed_lock_map_aligned(new_k.pt_mp, new_k.pt_lower.view(), new_lctx.pagetable_window_lock_map(), new_lctx.pagetable_lock_map(), new_lctx.thread_id()),
{
    retype_page_to_pagetable_and_insert_eof_holdings(section_start, old_k, new_k, old_lctx.thread_id(), pg_ptr, higher, lower, lock_perm);
    retype_page_to_pagetable_and_insert_eof_window_leaves(old_k, new_k, old_lctx, new_lctx, pg_ptr, higher, lower, lock_perm);
    retype_page_to_pagetable_and_insert_eof_page_mappings(old_k, new_k, old_lctx, new_lctx, pg_ptr, higher, lower, lock_perm);
    retype_page_to_pagetable_and_insert_eof_lower(old_k, new_k, old_lctx, new_lctx, pg_ptr, higher, lower, lock_perm);
    retype_page_to_pagetable_and_insert_eof_perms(old_k, new_k, old_lctx, new_lctx, pg_ptr, higher, lower, lock_perm);
    assert(pagetable_window_typed_lock_map_aligned(old_k.pt_mp, old_k.pt_lower.view(), old_lctx.pagetable_window_lock_map(), old_lctx.pagetable_lock_map(), old_lctx.thread_id())
        ==> pagetable_window_typed_lock_map_aligned(new_k.pt_mp, new_k.pt_lower.view(), new_lctx.pagetable_window_lock_map(), new_lctx.pagetable_lock_map(), new_lctx.thread_id())) by {
        reveal(pagetable_window_typed_lock_map_aligned); reveal(PageTableHigher::wf_l4); retype_page_to_pagetable_and_insert_eof_new_table_windows(new_k, pg_ptr, higher, lower);
    };
}

/// EOF closure of the pre-existing actor section through insertion of the fresh, empty table.
proof fn retype_page_to_pagetable_and_insert_eof_holdings(
    section_start: KernelK, old_k: KernelK, new_k: KernelK, actor: LockThreadId, pg_ptr: PagePtr, higher: PageTableHigher, lower: PageTableLower, lock_perm: LockPerm,
)
    requires
        !old_k.pt_mp.dom().contains(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().insert(pg_ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(ptr)] #![trigger old_k.pt_mp.spec_index(ptr)]
            old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.spec_index(ptr) == old_k.pt_mp.spec_index(ptr),
        forall|ptr: RwLockPageTableRoot| #![trigger new_k.pt_mp.lock_id_by_key(ptr)] #![trigger old_k.pt_mp.lock_id_by_key(ptr)]
            old_k.pt_mp.dom().contains(ptr) ==> new_k.pt_mp.lock_id_by_key(ptr) == old_k.pt_mp.lock_id_by_key(ptr),
        new_k.pt_mp.spec_index(pg_ptr).write_lock_perm_match(&lock_perm),
        lock_perm.thread_id() == actor,
        new_k.pt_mp.spec_index(pg_ptr).is_init(),
        new_k.pt_mp.spec_index(pg_ptr).view().higher == higher,
        new_k.pt_lower.view() == old_k.pt_lower.view().insert(pg_ptr, lower),
        forall|r: RwLockPageTableRoot| #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            old_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
    ensures
        other_threads_holdings_kept(section_start, old_k, actor)
            ==> other_threads_holdings_kept(section_start, new_k, actor),
{
    retype_page_to_pagetable_and_insert_eof_new_table_windows(new_k, pg_ptr, higher, lower);
    if other_threads_holdings_kept(section_start, old_k, actor) {
        assert(other_threads_holdings_kept(section_start, new_k, actor)) by {
            reveal(other_threads_holdings_kept);
            assert(table_roots_kept(section_start, new_k, actor)) by {
                broadcast use vstd::map::axiom_map_insert_different;
            };
            assert(table_owners_and_windows_kept(section_start, new_k, actor)) by {
                broadcast use vstd::map::axiom_map_insert_different;
            };
        };
    }
}

/// EOF closure of `KernelK::retype_page_to_pagetable_and_insert` for the new table `pg_ptr`: it is empty, so none of its user windows
/// exists or is locked.
proof fn retype_page_to_pagetable_and_insert_eof_new_table_windows(new_k: KernelK, pg_ptr: PagePtr, higher: PageTableHigher, lower: PageTableLower)
    requires
        higher.wf_l4(),
        (WholePageTable { higher, lower }).is_empty(),
        whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), pg_ptr) == (WholePageTable { higher, lower }),
    ensures
        forall|r: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r).window_locked_by_thread(l4i, l3i, l2i, thread_id)]
            r == pg_ptr && whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> !whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r).window_locked_by_thread(l4i, l3i, l2i, thread_id),
{ reveal(PageTableHigher::wf_l4); }

/// EOF closure of `remove_iommu_table_and_reclaim_4k_page_perms`: removing IOMMU table `iommu_table_ptr` keeps `iommu_table_perms_wf`.
pub(super) proof fn remove_iommu_table_and_reclaim_4k_page_perms_eof(pre: IommuTableLockedMap, post: IommuTableLockedMap, iommu_table_ptr: RwLockPageTableRoot)
    requires
        post.perms_wf(),
        post.dom() =~= pre.dom().remove(iommu_table_ptr),
        forall|p: RwLockPageTableRoot| #![trigger post.spec_index(p)] post.dom().contains(p) ==> post.spec_index(p) == pre.spec_index(p),
    ensures iommu_table_perms_wf(pre) ==> iommu_table_perms_wf(post),
{ reveal(iommu_table_perms_wf); reveal(iommu_table_hidden_leaves_only_when_write_locked); }

/// EOF closure of `KernelK::remove_pagetable_and_reclaim_4k_page_perms`: the removed table owned no window page, so
/// this thread held none of its windows and the page-table invariants and lock alignment carry over.
pub(super) proof fn remove_pagetable_and_reclaim_4k_page_perms_eof(section_start: KernelK, old_k: KernelK, new_k: KernelK, old_lctx: LocalContext, new_lctx: LocalContext, pagetable_ptr: RwLockPageTableRoot)
    requires
        typed_lock_maps_aligned(&old_k, &old_lctx),
        old_k.pt_mp.spec_index(pagetable_ptr).wlocked_by_thread(old_lctx.thread_id()),
        old_k.pt_mp.dom().contains(pagetable_ptr),
        old_k.pt_lower.view().dom().contains(pagetable_ptr),
        whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).wf(),
        whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).page_closure() =~= set![old_k.pt_mp.spec_index(pagetable_ptr).view().higher.cr3],
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().remove(pagetable_ptr),
        forall|p: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(p)] new_k.pt_mp.dom().contains(p) ==> new_k.pt_mp.spec_index(p) == old_k.pt_mp.spec_index(p),
        forall|p: RwLockPageTableRoot| #![trigger new_k.pt_mp.lock_id_by_key(p)] new_k.pt_mp.dom().contains(p) ==> new_k.pt_mp.lock_id_by_key(p) == old_k.pt_mp.lock_id_by_key(p),
        new_k.pt_mp.perms_wf(),
        new_k.pt_lower.view() == old_k.pt_lower.view().remove(pagetable_ptr),
        forall|r: RwLockPageTableRoot|
            #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            new_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        new_lctx.cpu_id() == old_lctx.cpu_id(),
        new_lctx.thread_id() == old_lctx.thread_id(),
        typed_lock_maps_removed(&old_lctx, &new_lctx, KernelObjId::PageTable(pagetable_ptr)),
    ensures
        other_threads_holdings_kept(section_start, old_k, old_lctx.thread_id())
            ==> other_threads_holdings_kept(section_start, new_k, old_lctx.thread_id()),
        forall|l4i: L4Index| #![trigger whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i)]
            whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i) ==> whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i) is None,
        pagetable_perms_wf(old_k.pt_mp) ==> pagetable_perms_wf(new_k.pt_mp),
        pagetable_lower_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_wf(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_leaves_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_l1_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_stale_cpus_only_when_locked(new_k.pt_mp, new_k.pt_lower.view()),
        pagetable_lower_backup_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_backup_wf(new_k.pt_mp, new_k.pt_lower.view()),
        typed_lock_maps_aligned(&new_k, &new_lctx),
{
    assert(pagetable_perms_wf(old_k.pt_mp) ==> pagetable_perms_wf(new_k.pt_mp)) by { reveal(pagetable_perms_wf); };
    assert(pagetable_lower_wf(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_lower_wf(new_k.pt_mp, new_k.pt_lower.view())) by { reveal(pagetable_lower_wf); };
    assert(pagetable_window_holders_hold_pagetable(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_window_holders_hold_pagetable);
    };
    assert(pagetable_hidden_leaves_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_leaves_only_when_locked(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_hidden_leaves_only_when_locked);
    };
    assert(pagetable_hidden_l1_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_hidden_l1_only_when_locked(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_hidden_l1_only_when_locked);
    };
    assert(pagetable_window_stale_cpus_only_when_locked(old_k.pt_mp, old_k.pt_lower.view()) ==> pagetable_window_stale_cpus_only_when_locked(new_k.pt_mp, new_k.pt_lower.view())) by {
        reveal(pagetable_window_stale_cpus_only_when_locked);
    };
    let removed = old_k.pt_mp.spec_index(pagetable_ptr).view().higher;
    assert(removed.l3_tables.view().dom() =~= Set::<PageMapPtr>::empty()) by { reveal(PageTableHigher::table_pages_wf); reveal(PageTableHigher::wf_l4); };
    assert(forall|l4i: L4Index| #![trigger removed.spec_resolve_mapping_l4(l4i)]
        removed.kernel_l4_end <= l4i && pei_valid(l4i) ==> removed.spec_resolve_mapping_l4(l4i) is None) by {
        reveal(PageTableHigher::wf_l4);
    };
    remove_pagetable_and_reclaim_4k_page_perms_eof_holdings(section_start, old_k, new_k, old_lctx.thread_id(), pagetable_ptr);
    assert(pagetable_window_typed_lock_map_aligned(new_k.pt_mp, new_k.pt_lower.view(), new_lctx.pagetable_window_lock_map(), new_lctx.pagetable_lock_map(), new_lctx.thread_id())) by {
        broadcast use spec_va_2m_valid_index_roundtrip; reveal(pagetable_window_typed_lock_map_aligned); reveal(PageTableHigher::wf_l4);
    };
    assert(typed_lock_maps_aligned(&new_k, &new_lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
}

/// EOF closure of the pre-existing actor section through removal of its write-held, window-free root.
proof fn remove_pagetable_and_reclaim_4k_page_perms_eof_holdings(
    section_start: KernelK, old_k: KernelK, new_k: KernelK, actor: LockThreadId, pagetable_ptr: RwLockPageTableRoot,
)
    requires
        old_k.pt_mp.spec_index(pagetable_ptr).wlocked_by_thread(actor),
        old_k.pt_mp.dom().contains(pagetable_ptr),
        new_k == (KernelK { pt_mp: new_k.pt_mp, pt_lower: new_k.pt_lower, ..old_k }),
        new_k.pt_mp.dom() =~= old_k.pt_mp.dom().remove(pagetable_ptr),
        forall|p: RwLockPageTableRoot| #![trigger new_k.pt_mp.spec_index(p)] new_k.pt_mp.dom().contains(p) ==> new_k.pt_mp.spec_index(p) == old_k.pt_mp.spec_index(p),
        forall|p: RwLockPageTableRoot| #![trigger new_k.pt_mp.lock_id_by_key(p)] new_k.pt_mp.dom().contains(p) ==> new_k.pt_mp.lock_id_by_key(p) == old_k.pt_mp.lock_id_by_key(p),
        new_k.pt_lower.view() == old_k.pt_lower.view().remove(pagetable_ptr),
        forall|r: RwLockPageTableRoot| #![trigger whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r)]
            new_k.pt_mp.dom().contains(r) ==> whole_pagetable(new_k.pt_mp, new_k.pt_lower.view(), r) == whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), r),
        forall|l4i: L4Index| #![trigger whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i)]
            whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> whole_pagetable(old_k.pt_mp, old_k.pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i) is None,
    ensures
        other_threads_holdings_kept(section_start, old_k, actor)
            ==> other_threads_holdings_kept(section_start, new_k, actor),
{
    if other_threads_holdings_kept(section_start, old_k, actor) {
        assert(other_threads_holdings_kept(section_start, new_k, actor)) by {
            reveal(other_threads_holdings_kept);
            broadcast use vstd::map::axiom_map_remove_different;
        };
    }
}

} // verus!
