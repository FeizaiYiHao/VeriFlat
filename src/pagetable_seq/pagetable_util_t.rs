use vstd::prelude::*;
verus! {
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;
use vstd::simple_pptr::*;
pub use super::pagetable_window_stale_eof::*;
use super::pagetable_table_stale_eof::*;
use super::pagetable_util_t_eof::*;

/// TCB: retire a write-locked page table whose only table page is its root table, and reclaim the page that held the
/// object and the root table's page as raw memory.
///
/// This is the inverse of `retype_page_to_whole_pagetable_and_insert` plus the root table it owned. The object has already
/// left `pagetable_map`, the caller exclusively write-holds its lock in the release phase, and its big-lock half owns
/// only its root table; its window half owns no L2 or L1 page and has been dropped from `pt_lower`. So the object owns
/// no other memory and no other thread can reach or wait on the lock. The held lock disappears from `lctx` with the
/// object.
#[verifier::external_body]
pub fn retype_pagetable_rwlock_to_4k_page_perms(
    pagetable_ptr: RwLockPageTableRoot, Tracked(pagetable_perm): Tracked<LockObjPerm<PageTableBigLocked, (), (), PAGE_TABLE_HAS_KILL_STATE, PerCpuReaderSlots>>,
    Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: (Tracked<PagePerm4k>, Tracked<PagePerm4k>))
    requires
        pagetable_perm.is_init(),
        pagetable_perm.addr() == pagetable_ptr,
        pagetable_perm.value().is_init(),
        pagetable_perm.value().view().inv(),
        pagetable_perm.value().view().higher.l3_tables.view().dom() + pagetable_perm.value().view().higher.l4_table.view().dom() =~= set![pagetable_perm.value().view().higher.cr3],
        pagetable_perm.value().locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: lock_perm.lock_id() }),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        old(lctx).kernel_view_locking_state() is Release,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::PageTable(pagetable_ptr)),
        ret.0.view().is_init(),
        ret.0.view().addr() == pagetable_ptr,
        ret.1.view().is_init(),
        ret.1.view().addr() == pagetable_perm.value().view().higher.cr3,
{
    (Tracked::assume_new(), Tracked::assume_new())
}

/// TCB: retire a write-locked IOMMU table whose only table page is its root table, and reclaim the page that held the
/// object and the root table's page as raw memory.
///
/// This is the inverse of `retype_page_to_iommu_table_and_insert` plus the root table it owned, under the same
/// conditions as `retype_pagetable_rwlock_to_4k_page_perms`. Assumed, as for `iommu_page_map_to_page_perm`: the remapping
/// hardware reaches the root table only through a context entry, cached or present in the root table `irt`, and through
/// its paging-structure caches (VT-d 5.20, 6.5.1.2 and 6.2.5.5). The requires state both halves: no IOMMU cache names the
/// root, and no present context entry of `irt` has it as its root.
#[verifier::external_body]
pub fn retype_iommu_table_rwlock_to_4k_page_perms(
    iommu_table_ptr: RwLockPageTableRoot, Tracked(iommu_table_perm): Tracked<LockObjPerm<IommuTable, (), (), PAGE_TABLE_HAS_KILL_STATE>>,
    Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, iommu_tlb: &IommuTLB, Ghost(irt): Ghost<IommuRootTable>,
) -> (ret: (Tracked<PagePerm4k>, Tracked<PagePerm4k>))
    requires
        iommu_table_perm.is_init(),
        iommu_table_perm.addr() == iommu_table_ptr,
        iommu_table_perm.value().is_init(),
        iommu_table_perm.value().view().wf(),
        iommu_table_perm.value().view().page_closure() =~= set![iommu_table_perm.value().view().cr3],
        iommu_table_perm.value().locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: lock_perm.lock_id() }),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        old(lctx).kernel_view_locking_state() is Release,
        iommu_page_unreferenced_by_iommu_caches(*iommu_tlb, iommu_table_perm.value().view().cr3),
        forall|b: usize, d: usize, f: usize| #![trigger irt.spec_index_iommu_root(b, d, f)]
            pci_bdf_valid(b, d, f) ==> irt.spec_index_iommu_root(b, d, f) != Some(iommu_table_perm.value().view().cr3),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::IommuTable(iommu_table_ptr)),
        ret.0.view().is_init(),
        ret.0.view().addr() == iommu_table_ptr,
        ret.1.view().is_init(),
        ret.1.view().addr() == iommu_table_perm.value().view().cr3,
{
    let _ = iommu_tlb;
    (Tracked::assume_new(), Tracked::assume_new())
}

impl KernelK {
    /// Publish a fresh, empty page table: retype `pg_ptr` into the write-held big lock around `higher`, insert it into
    /// `pt_mp`, and file its window half `lower` under the same root in `pt_lower`.
    pub fn retype_page_to_pagetable_and_insert(&mut self, Ghost(section_start): Ghost<KernelK>, pg_ptr: PagePtr, higher: PageTableHigher, Tracked(lower): Tracked<PageTableLower>,
        Tracked(page_perm): Tracked<PagePerm4k>, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).pt_mp.perms_wf(),
            !old(self).pt_mp.dom().contains(pg_ptr),
            page_perm.is_init(),
            page_perm.addr() == pg_ptr,
            page_ptr_valid(pg_ptr),
            (WholePageTable { higher, lower }).wf(),
            (WholePageTable { higher, lower }).is_empty(),
            old(self).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
            old(lctx).kernel_view_locking_state() is Acquire,
        ensures
            other_threads_holdings_kept(section_start, *old(self), old(lctx).thread_id())
                ==> other_threads_holdings_kept(section_start, *final(self), old(lctx).thread_id()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
            *final(self) == (KernelK { pt_mp: final(self).pt_mp, pt_lower: final(self).pt_lower, ..*old(self) }),
            final(self).pt_mp.perms_wf(),
            final(self).pt_mp.dom() =~= old(self).pt_mp.dom().insert(pg_ptr),
            forall|ptr: RwLockPageTableRoot|
                #![trigger final(self).pt_mp.spec_index(ptr)]
                #![trigger old(self).pt_mp.spec_index(ptr)]
                #![trigger old(self).pt_mp.dom().contains(ptr)]
                #![trigger final(self).pt_mp.dom().contains(ptr)]
                old(self).pt_mp.dom().contains(ptr) ==> {
                    &&& final(self).pt_mp.dom().contains(ptr)
                    &&& final(self).pt_mp.spec_index(ptr) == old(self).pt_mp.spec_index(ptr)
                },
            forall|ptr: RwLockPageTableRoot|
                #![trigger old(self).pt_mp.lock_id_by_key(ptr)]
                #![trigger final(self).pt_mp.lock_id_by_key(ptr)]
                old(self).pt_mp.dom().contains(ptr) ==> final(self).pt_mp.lock_id_by_key(ptr) == old(self).pt_mp.lock_id_by_key(ptr),
            final(self).pt_lower.view() == old(self).pt_lower.view().insert(pg_ptr, lower),
            final(self).pt_mp.spec_index(pg_ptr).is_init(),
            final(self).pt_mp.spec_index(pg_ptr).view().higher == higher,
            final(self).pt_mp.spec_index(pg_ptr).view().lower_backup.view() == lower,
            forall|r: RwLockPageTableRoot|
                #![trigger whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), r)]
                old(self).pt_mp.dom().contains(r) ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), r) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), r),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), pg_ptr) == (WholePageTable { higher, lower }),
            !final(self).pt_mp.spec_index(pg_ptr).being_killed(),
            pagetable_perms_wf(old(self).pt_mp) ==> pagetable_perms_wf(final(self).pt_mp),
            pagetable_lower_wf(old(self).pt_mp, old(self).pt_lower.view()) ==> pagetable_lower_wf(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_window_holders_hold_pagetable(old(self).pt_mp, old(self).pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_hidden_leaves_only_when_locked(old(self).pt_mp, old(self).pt_lower.view())
                ==> pagetable_hidden_leaves_only_when_locked(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_hidden_l1_only_when_locked(old(self).pt_mp, old(self).pt_lower.view())
                ==> pagetable_hidden_l1_only_when_locked(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_window_stale_cpus_only_when_locked(old(self).pt_mp, old(self).pt_lower.view())
                ==> pagetable_window_stale_cpus_only_when_locked(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_lower_backup_wf(old(self).pt_mp, old(self).pt_lower.view()) ==> pagetable_lower_backup_wf(final(self).pt_mp, final(self).pt_lower.view()),
            page_mappings_pagetable_wf(old(self).pt_mp, old(self).pt_lower.view(), old(self).pg_arr) ==> page_mappings_pagetable_wf(final(self).pt_mp, final(self).pt_lower.view(), final(self).pg_arr),
            typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), pg_ptr, TypedLockMode::Write),
            ret.view().state() is WriteLock,
            ret.view().thread_id() == final(lctx).thread_id(),
            ret.view().ordering_lock_id() == final(self).pt_mp.lock_id_by_key(pg_ptr),
            final(self).pt_mp.lock_id_by_key(pg_ptr) == (LockId { container: LockOwnerId::None, process: LockOwnerId::None, major: PAGE_TABLE_LOCK_MAJOR, minor: seq![pg_ptr] }),
            final(self).pt_mp.spec_index(pg_ptr).write_lock_perm_match(&ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::PageTable(pg_ptr), TypedHeldLock { lock_id: final(self).pt_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
            final(self).pt_mp.typed_lock_map_aligned(final(lctx).pagetable_lock_map(), final(lctx).thread_id()),
            pagetable_window_typed_lock_map_aligned(old(self).pt_mp, old(self).pt_lower.view(), old(lctx).pagetable_window_lock_map(), old(lctx).pagetable_lock_map(), old(lctx).thread_id())
                ==> pagetable_window_typed_lock_map_aligned(final(self).pt_mp, final(self).pt_lower.view(), final(lctx).pagetable_window_lock_map(), final(lctx).pagetable_lock_map(), final(lctx).thread_id()),
    {
        let ret = retype_page_to_whole_pagetable_and_insert(&mut self.pt_mp, Tracked(self.pt_lower.borrow_mut()), pg_ptr, higher, Tracked(lower), Tracked(page_perm), Tracked(&mut *lctx));
        proof { retype_page_to_pagetable_and_insert_eof(section_start, *old(self), *self, *old(lctx), *lctx, pg_ptr, higher, lower, ret.view()); }
        ret
    }

    pub fn retype_page_to_iommu_table_and_insert(&mut self, pg_ptr: PagePtr, iommu_table_value: IommuTable, Tracked(page_perm): Tracked<PagePerm4k>, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).it_mp.perms_wf(),
            !old(self).it_mp.dom().contains(pg_ptr),
            page_perm.is_init(),
            page_perm.addr() == pg_ptr,
            page_ptr_valid(pg_ptr),
            iommu_table_value.inv(),
            old(self).it_mp.typed_lock_map_aligned(old(lctx).iommu_table_lock_map(), old(lctx).thread_id()),
            old(lctx).kernel_view_locking_state() is Acquire,
        ensures
            forall|section_start: KernelK| other_threads_holdings_kept(section_start, *old(self), old(lctx).thread_id())
                ==> #[trigger] other_threads_holdings_kept(section_start, *final(self), old(lctx).thread_id()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).pt_mp == old(self).pt_mp,
            final(self).pt_lower == old(self).pt_lower,
            final(self).irt == old(self).irt,
            final(self).pg_arr == old(self).pg_arr,
            final(self).cpu_arr == old(self).cpu_arr,
            final(self).pcid_needflush == old(self).pcid_needflush,
            final(self).cpu_hw_cr3_pcid == old(self).cpu_hw_cr3_pcid,
            final(self).cpu_op == old(self).cpu_op,
            final(self).cpu_regs == old(self).cpu_regs,
            final(self).cpu_trap_frame == old(self).cpu_trap_frame,
            final(self).ctn_mp == old(self).ctn_mp,
            final(self).sched_mp == old(self).sched_mp,
            final(self).pcid_allc_mp == old(self).pcid_allc_mp,
            final(self).cpu_set_mp == old(self).cpu_set_mp,
            final(self).prc_mp == old(self).prc_mp,
            final(self).thrd_mp == old(self).thrd_mp,
            final(self).ep_mp == old(self).ep_mp,
            final(self).allc_4k_mp == old(self).allc_4k_mp,
            final(self).allc_2m_mp == old(self).allc_2m_mp,
            final(self).allc_1g_mp == old(self).allc_1g_mp,
            final(self).cpu_offline_mp == old(self).cpu_offline_mp,
            final(self).cpu_tlb == old(self).cpu_tlb,
            final(self).iommu_tlb == old(self).iommu_tlb,
            final(self).rt_ctn == old(self).rt_ctn,
            final(self).dflt_pt == old(self).dflt_pt,
            final(self).pci_bars == old(self).pci_bars,
            final(self).it_mp.perms_wf(),
            final(self).it_mp.dom() =~= old(self).it_mp.dom().insert(pg_ptr),
            forall|ptr: RwLockPageTableRoot| #![auto]
                old(self).it_mp.dom().contains(ptr) ==> final(self).it_mp.spec_index(ptr) == old(self).it_mp.spec_index(ptr),
            forall|ptr: RwLockPageTableRoot|
                #![trigger old(self).it_mp.lock_id_by_key(ptr)]
                #![trigger final(self).it_mp.lock_id_by_key(ptr)]
                old(self).it_mp.dom().contains(ptr) ==> final(self).it_mp.lock_id_by_key(ptr) == old(self).it_mp.lock_id_by_key(ptr),
            final(self).it_mp.spec_index(pg_ptr).is_init(),
            final(self).it_mp.spec_index(pg_ptr).view() == iommu_table_value,
            !final(self).it_mp.spec_index(pg_ptr).being_killed(),
            typed_lock_map_contains_mode(final(lctx).iommu_table_lock_map(), pg_ptr, TypedLockMode::Write),
            ret.view().state() is WriteLock,
            ret.view().thread_id() == final(lctx).thread_id(),
            ret.view().ordering_lock_id() == final(self).it_mp.lock_id_by_key(pg_ptr),
            final(self).it_mp.lock_id_by_key(pg_ptr) == (LockId { container: iommu_table_value.container_depth(), process: iommu_table_value.process_depth(), major: iommu_table_value.current_lock_major(), minor: seq![pg_ptr] }),
            final(self).it_mp.spec_index(pg_ptr).write_lock_perm_match(&ret.view()),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::IommuTable(pg_ptr), TypedHeldLock { lock_id: final(self).it_mp.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write }),
            final(self).it_mp.typed_lock_map_aligned(final(lctx).iommu_table_lock_map(), final(lctx).thread_id()),
    {
        proof {
            assert(vstd::layout::size_of::<IommuTableRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<IommuTableRwLock>() <= PAGE_SZ_4K) by {
                broadcast use crate::VERUS_layout_of_IommuTableRwLock; assert(PAGE_SZ_4K == 4096) by (compute);
            };
        }
        let (Tracked(iommu_table_rwlock_perm), Tracked(iommu_table_perm)) = retype_page_perm_to_rwlock::<IommuTable, (), (), PAGE_TABLE_HAS_KILL_STATE, SpinWord>(
            pg_ptr, iommu_table_value, (), Ghost(()), Tracked(page_perm), Tracked(&mut *lctx), Ghost(KernelObjId::IommuTable(pg_ptr)));
        self.it_mp.insert_with_perm(pg_ptr, Tracked(iommu_table_rwlock_perm), Tracked(&*lctx));
        proof { assert(self.it_mp.typed_lock_map_aligned(lctx.iommu_table_lock_map(), lctx.thread_id())) by { reveal(LockedMap::typed_lock_map_aligned); }; }
        proof {
            assert(forall|section_start: KernelK| other_threads_holdings_kept(section_start, *old(self), old(lctx).thread_id())
                ==> #[trigger] other_threads_holdings_kept(section_start, *self, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); reveal(iommu_table_tlb_entries_present); };
        }
        Tracked(iommu_table_perm)
    }

    /// Remove the write-held page table `pagetable_ptr` and reclaim the page that held it and its root table's page.
    /// Its root table is its only table page: its L3, L2, and L1 pages, and so its whole window half, are already gone.
    pub fn remove_pagetable_and_reclaim_4k_page_perms(&mut self, Ghost(section_start): Ghost<KernelK>, pagetable_ptr: RwLockPageTableRoot, Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>)
        -> (ret: (Tracked<PagePerm4k>, Tracked<PagePerm4k>))
        requires
            old(self).pt_mp.perms_wf(),
            old(self).pt_mp.dom().contains(pagetable_ptr),
            old(self).pt_mp.spec_index(pagetable_ptr).is_init(),
            old(self).pt_lower.view().dom().contains(pagetable_ptr),
            whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pagetable_ptr).wf(),
            whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pagetable_ptr).page_closure() =~= set![old(self).pt_mp.spec_index(pagetable_ptr).view().higher.cr3],
            lock_perm.state() is WriteLock,
            lock_perm.thread_id() == old(lctx).thread_id(),
            lock_perm.lock_id() == old(self).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
            old(lctx).kernel_view_locking_state() is Release,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            other_threads_holdings_kept(section_start, *old(self), old(lctx).thread_id())
                ==> other_threads_holdings_kept(section_start, *final(self), old(lctx).thread_id()),
            forall|l4i: L4Index| #![trigger whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i)]
                whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= l4i && pei_valid(l4i) ==> whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pagetable_ptr).spec_resolve_mapping_l4(l4i) is None,
            old(self).pt_mp.spec_index(pagetable_ptr).wlocked_by_thread(old(lctx).thread_id()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::PageTable(pagetable_ptr)),
            *final(self) == (KernelK { pt_mp: final(self).pt_mp, pt_lower: final(self).pt_lower, ..*old(self) }),
            final(self).pt_mp.perms_wf(),
            final(self).pt_mp.dom() =~= old(self).pt_mp.dom().remove(pagetable_ptr),
            forall|p: RwLockPageTableRoot| #![trigger final(self).pt_mp.spec_index(p)] final(self).pt_mp.dom().contains(p) ==> final(self).pt_mp.spec_index(p) == old(self).pt_mp.spec_index(p),
            forall|p: RwLockPageTableRoot| #![trigger final(self).pt_mp.lock_id_by_key(p)] final(self).pt_mp.dom().contains(p) ==> final(self).pt_mp.lock_id_by_key(p) == old(self).pt_mp.lock_id_by_key(p),
            final(self).pt_lower.view() == old(self).pt_lower.view().remove(pagetable_ptr),
            pagetable_perms_wf(old(self).pt_mp) ==> pagetable_perms_wf(final(self).pt_mp),
            pagetable_lower_wf(old(self).pt_mp, old(self).pt_lower.view()) ==> pagetable_lower_wf(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_window_holders_hold_pagetable(old(self).pt_mp, old(self).pt_lower.view()) ==> pagetable_window_holders_hold_pagetable(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_hidden_leaves_only_when_locked(old(self).pt_mp, old(self).pt_lower.view())
                ==> pagetable_hidden_leaves_only_when_locked(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_hidden_l1_only_when_locked(old(self).pt_mp, old(self).pt_lower.view())
                ==> pagetable_hidden_l1_only_when_locked(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_window_stale_cpus_only_when_locked(old(self).pt_mp, old(self).pt_lower.view())
                ==> pagetable_window_stale_cpus_only_when_locked(final(self).pt_mp, final(self).pt_lower.view()),
            pagetable_lower_backup_wf(old(self).pt_mp, old(self).pt_lower.view()) ==> pagetable_lower_backup_wf(final(self).pt_mp, final(self).pt_lower.view()),
            typed_lock_maps_aligned(final(self), final(lctx)),
            ret.0.view().is_init(),
            ret.0.view().addr() == pagetable_ptr,
            ret.1.view().is_init(),
            ret.1.view().addr() == old(self).pt_mp.spec_index(pagetable_ptr).view().higher.cr3,
    {
        proof {
            self.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr);
            let c = whole_pagetable(self.pt_mp, self.pt_lower.view(), pagetable_ptr);
            assert(c.higher.l3_tables.view().dom() + c.higher.l4_table.view().dom() =~= set![c.cr3()]) by { c.higher.wf_l4_cr3_at(); };
        }
        let Tracked(pagetable_perm) = self.pt_mp.remove_with_perm(pagetable_ptr, Tracked(&*lctx));
        proof {
            let tracked _lower = self.pt_lower.borrow_mut().tracked_remove(pagetable_ptr);
        }
        let ret = retype_pagetable_rwlock_to_4k_page_perms(pagetable_ptr, Tracked(pagetable_perm), Tracked(lock_perm), Tracked(&mut *lctx));
        proof { remove_pagetable_and_reclaim_4k_page_perms_eof(section_start, *old(self), *self, *old(lctx), *lctx, pagetable_ptr); }
        ret
    }

    /// Remove the write-held IOMMU table `iommu_table_ptr`, whose only table page is its root table, and reclaim the
    /// page that held it and its root table's page.
    pub fn remove_iommu_table_and_reclaim_4k_page_perms(&mut self, iommu_table_ptr: RwLockPageTableRoot, Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>)
        -> (ret: (Tracked<PagePerm4k>, Tracked<PagePerm4k>))
        requires
            old(self).it_mp.perms_wf(),
            old(self).it_mp.dom().contains(iommu_table_ptr),
            old(self).it_mp.spec_index(iommu_table_ptr).is_init(),
            old(self).it_mp.spec_index(iommu_table_ptr).view().wf(),
            old(self).it_mp.spec_index(iommu_table_ptr).view().page_closure() =~= set![old(self).it_mp.spec_index(iommu_table_ptr).view().cr3],
            lock_perm.state() is WriteLock,
            lock_perm.thread_id() == old(lctx).thread_id(),
            lock_perm.lock_id() == old(self).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
            old(lctx).kernel_view_locking_state() is Release,
            typed_lock_maps_aligned(old(self), old(lctx)),
            iommu_page_unreferenced_by_iommu_caches(old(self).iommu_tlb, old(self).it_mp.spec_index(iommu_table_ptr).view().cr3),
            forall|b: usize, d: usize, f: usize| #![trigger old(self).irt.view().spec_index_iommu_root(b, d, f)]
                pci_bdf_valid(b, d, f) ==> old(self).irt.view().spec_index_iommu_root(b, d, f) != Some(old(self).it_mp.spec_index(iommu_table_ptr).view().cr3),
        ensures
            forall|section_start: KernelK| other_threads_holdings_kept(section_start, *old(self), old(lctx).thread_id())
                ==> #[trigger] other_threads_holdings_kept(section_start, *final(self), old(lctx).thread_id()),
            old(self).it_mp.spec_index(iommu_table_ptr).wlocked_by_thread(old(lctx).thread_id()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::IommuTable(iommu_table_ptr)),
            *final(self) == (KernelK { it_mp: final(self).it_mp, ..*old(self) }),
            final(self).it_mp.perms_wf(),
            iommu_table_perms_wf(old(self).it_mp) ==> iommu_table_perms_wf(final(self).it_mp),
            final(self).it_mp.dom() =~= old(self).it_mp.dom().remove(iommu_table_ptr),
            forall|p: RwLockPageTableRoot| #![trigger final(self).it_mp.spec_index(p)] final(self).it_mp.dom().contains(p) ==> final(self).it_mp.spec_index(p) == old(self).it_mp.spec_index(p),
            forall|p: RwLockPageTableRoot| #![trigger final(self).it_mp.lock_id_by_key(p)] final(self).it_mp.dom().contains(p) ==> final(self).it_mp.lock_id_by_key(p) == old(self).it_mp.lock_id_by_key(p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            ret.0.view().is_init(),
            ret.0.view().addr() == iommu_table_ptr,
            ret.1.view().is_init(),
            ret.1.view().addr() == old(self).it_mp.spec_index(iommu_table_ptr).view().cr3,
    {
        proof { self.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), iommu_table_ptr); }
        let Tracked(iommu_table_perm) = self.it_mp.remove_with_perm(iommu_table_ptr, Tracked(&*lctx));
        let ret = retype_iommu_table_rwlock_to_4k_page_perms(iommu_table_ptr, Tracked(iommu_table_perm), Tracked(lock_perm), Tracked(&mut *lctx), &self.iommu_tlb, Ghost(self.irt.view()));
        proof {
            remove_iommu_table_and_reclaim_4k_page_perms_eof(old(self).it_mp, self.it_mp, iommu_table_ptr);
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
        }
        proof {
            assert(forall|section_start: KernelK| other_threads_holdings_kept(section_start, *old(self), old(lctx).thread_id())
                ==> #[trigger] other_threads_holdings_kept(section_start, *self, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); reveal(iommu_table_tlb_entries_present); };
        }
        ret
    }

    /// Apply `update` to the stale-CPU map of page table `root`. A `Set` names a window this thread holds unless it
    /// write-holds the table; `RemoveCpu` and `ClearEmpty` touch only the records this thread may change. The TLB and
    /// paging-structure invariants hold for the new map. A write-held table's protected payload backup follows the window half.
    pub fn replace_window_stale_cpus<const WRITE: bool>(&mut self, root: RwLockPageTableRoot, Ghost(update): Ghost<WindowStaleUpdate>,
        Tracked(lctx): Tracked<&LocalContext>, Tracked(table_perm): Tracked<Option<&LockPerm>>)
        requires
            WRITE == typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
            WRITE ==> table_perm is Some && table_perm.unwrap().state() is WriteLock && table_perm.unwrap().thread_id() == lctx.thread_id(),
            WRITE ==> old(self).pt_mp.spec_index(root).write_lock_perm_match(table_perm.unwrap()),
            old(self).inv(),
            old(self).pt_mp.dom().contains(root),
            typed_lock_maps_aligned(old(self), lctx),
            update is Set ==> WRITE || lctx.pagetable_window_lock_map().dom().contains((root, update->Set_window)),
            update is Set ==> (whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).window_view(update->Set_window).stale_cpus is Some
                ==> whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).window_view(update->Set_window).stale_cpus->Some_0.subset_of(update->Set_cpus))
                || cpu_tlb_wf(old(self).cpu_tlb, old(self).pt_mp, old(self).pt_lower.view().insert(root, PageTableLower {
                window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), WRITE, lctx.thread_id()),
                ..whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).lower }), old(self).cpu_arr, old(self).pcid_needflush),
            update is RemoveCpu ==> ({
                let cpu_id = update->RemoveCpu_cpu_id;
                let pcid = old(self).pt_mp.spec_index(root).view().higher.pcid->Some_0;
                &&& old(self).pt_mp.spec_index(root).view().higher.pcid is Some
                &&& index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
                &&& old(self).cpu_tlb.spec_index((cpu_id, pcid)).is_empty()
                    || (old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid)
                    || (old(self).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid) is Some && old(self).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid).unwrap().pagetable_ptr != root)
                || single_cpu_single_pcid_tlb_subset_of_present_pagetable(old(self).cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root))
                || (!WRITE
                    && single_tlb_held_window_entries_present(old(self).cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), lctx.thread_id()))
            }) || cpu_tlb_wf(old(self).cpu_tlb, old(self).pt_mp, old(self).pt_lower.view().insert(root, PageTableLower {
                window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), WRITE, lctx.thread_id()),
                ..whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).lower }), old(self).cpu_arr, old(self).pcid_needflush),
            update is Set ==> (whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).window_view(update->Set_window).stale_cpus is Some
                ==> whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).window_view(update->Set_window).stale_cpus->Some_0.subset_of(update->Set_cpus))
                || structure_cache_wf(old(self).cpu_tlb, old(self).pt_mp, old(self).pt_lower.view().insert(root, PageTableLower {
                window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), WRITE, lctx.thread_id()),
                ..whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).lower }), old(self).cpu_arr, old(self).pcid_needflush),
            update is RemoveCpu ==> ({
                let cpu_id = update->RemoveCpu_cpu_id;
                let pcid = old(self).pt_mp.spec_index(root).view().higher.pcid->Some_0;
                let dirty_entry = old(self).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid);
                ||| old(self).cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
                ||| old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
                ||| dirty_entry is Some && dirty_entry.unwrap().pagetable_ptr != root
                ||| single_structure_cache_subset_of_present_pagetable(old(self).cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root))
            }) || structure_cache_wf(old(self).cpu_tlb, old(self).pt_mp, old(self).pt_lower.view().insert(root, PageTableLower {
                window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), WRITE, lctx.thread_id()),
                ..whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).lower }), old(self).cpu_arr, old(self).pcid_needflush),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), lctx.thread_id()),
            !WRITE ==> final(self).pt_mp.spec_index(root).view() == old(self).pt_mp.spec_index(root).view(),
            !WRITE ==> final(self).pt_mp == old(self).pt_mp,
            final(self).inv(),
            typed_lock_maps_aligned(final(self), lctx),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            *final(self) == (KernelK { pt_mp: final(self).pt_mp, pt_lower: final(self).pt_lower, ..*old(self) }),
            final(self).pt_mp.unchanged_except(&old(self).pt_mp, root),
            forall|k: RwLockPageTableRoot| #![trigger final(self).pt_mp.lock_id_by_key(k)] old(self).pt_mp.dom().contains(k) ==> final(self).pt_mp.lock_id_by_key(k) == old(self).pt_mp.lock_id_by_key(k),
            {
                &&& final(self).pt_mp.spec_index(root).is_init() == old(self).pt_mp.spec_index(root).is_init()
                &&& final(self).pt_mp.spec_index(root).view_rodata() == old(self).pt_mp.spec_index(root).view_rodata()
                &&& final(self).pt_mp.spec_index(root).locking_thread() == old(self).pt_mp.spec_index(root).locking_thread()
                &&& final(self).pt_mp.spec_index(root).control() == old(self).pt_mp.spec_index(root).control()
                &&& final(self).pt_mp.spec_index(root).view().higher == old(self).pt_mp.spec_index(root).view().higher
                &&& final(self).pt_mp.spec_index(root).view().lower_backup == if WRITE { Ghost(final(self).pt_lower.view().spec_index(root)) } else { old(self).pt_mp.spec_index(root).view().lower_backup }
            },
            final(self).pt_lower.view() =~= old(self).pt_lower.view().insert(root, PageTableLower {
                window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), WRITE, lctx.thread_id()),
                ..whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).lower }),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), root).mapping_4k() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_4k(),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), root).mapping_2m() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_2m(),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), root).mapping_1g() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_1g(),
            forall|w: WindowVa| #![trigger lctx.pagetable_window_lock_map().dom().contains((root, w))] lctx.pagetable_window_lock_map().dom().contains((root, w)) ==> {
                let before = whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root);
                let l2_page = before.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va));
                &&& before.lower.l2_perms.dom().contains(l2_page)
                &&& pei_valid(spec_v2l2index(w.va))
                &&& before.lower.l2_owner(l2_page, spec_v2l2index(w.va)) is Write
                &&& before.lower.l2_owner(l2_page, spec_v2l2index(w.va))->Write_thread_id == lctx.thread_id()
            },
    {
        proof { window_stale_cpus_update_eof_held_windows(*old(self), root, lctx.pagetable_window_lock_map(), lctx.pagetable_lock_map(), lctx.thread_id()); }
        let ghost new_map = window_stale_cpus_after(update, whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root), WRITE, lctx.thread_id());
        proof {
            pagetable_perms_wf_implies_map_perms_wf(old(self).pt_mp);
            pagetable_perms_wf_at(old(self).pt_mp, root);
            pagetable_lower_wf_at(old(self).pt_mp, old(self).pt_lower.view(), root);
            let tracked lower = self.pt_lower.borrow_mut().tracked_borrow_mut(root);
            lower.window_stale_cpus = new_map;
        }
        if WRITE {
            let tracked write_perm = table_perm.tracked_unwrap();
            let higher = self.pt_mp.borrow_mut_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(lctx), Tracked(write_perm));
            higher.lower_backup = Ghost(self.pt_lower.view().spec_index(root));
        }
        proof {
            assert(self.pt_lower.view() =~= old(self).pt_lower.view().insert(root, PageTableLower { window_stale_cpus: new_map, ..whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).lower }));
            assert(window_stale_cpus_update_eof_transition_framing(*old(self), *self, root, WRITE)) by {
                assert(whole_pagetable(self.pt_mp, self.pt_lower.view(), root).mapping_4k() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_4k()
                    && whole_pagetable(self.pt_mp, self.pt_lower.view(), root).mapping_2m() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_2m()
                    && whole_pagetable(self.pt_mp, self.pt_lower.view(), root).mapping_1g() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_1g());
                reveal(window_stale_cpus_update_eof_transition_framing);
            };
            assert(typed_lock_maps_aligned(self, lctx)) by {
                reveal(window_stale_cpus_update_eof_transition_framing); reveal(pagetable_window_typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
            };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by {
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged);
            };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            if WRITE {
                old(self).pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), root);
            }
            assert(WRITE == old(self).pt_mp.spec_index(root).wlocked_by_thread(lctx.thread_id())) by {
                old(self).pt_mp.typed_lock_map_aligned_locked_at(lctx.pagetable_lock_map(), lctx.thread_id(), root);
                if WRITE { old(self).pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), root); }
            };
            window_stale_cpus_update_eof(*old(self), *self, root, update, WRITE, lctx.thread_id());
        }
    }

    /// Apply `update` to the table stale-CPU record of page table `root`, which this thread write-holds. A `Set` only grows
    /// the record; a `RemoveCpu` drops a CPU whose TLB and paging-structure cache under the table's PCID hold nothing a flush
    /// would remove. The rest of the table and every other kernel object stay.
    pub fn replace_table_stale_cpus(&mut self, root: RwLockPageTableRoot, Ghost(update): Ghost<TableStaleUpdate>, Tracked(lctx): Tracked<&LocalContext>, Tracked(table_perm): Tracked<&LockPerm>)
        requires
            old(self).inv(),
            old(self).pt_mp.dom().contains(root),
            typed_lock_maps_aligned(old(self), lctx),
            typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
            table_perm.state() is WriteLock,
            table_perm.thread_id() == lctx.thread_id(),
            table_perm.lock_id() == old(self).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
            update is Set ==> old(self).pt_mp.spec_index(root).view().higher.table_stale_cpus.view().subset_of(update->Set_cpus),
            update is RemoveCpu ==> ({
                let cpu_id = update->RemoveCpu_cpu_id;
                let pcid = old(self).pt_mp.spec_index(root).view().higher.pcid->Some_0;
                &&& old(self).pt_mp.spec_index(root).view().higher.pcid is Some
                &&& index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
                &&& old(self).cpu_tlb.spec_index((cpu_id, pcid)).is_empty()
                    || (old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid)
                    || (old(self).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid) is Some && old(self).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid).unwrap().pagetable_ptr != root)
                    || single_cpu_single_pcid_tlb_subset_of_present_pagetable(old(self).cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root))
            }),
            update is RemoveCpu ==> ({
                let cpu_id = update->RemoveCpu_cpu_id;
                let pcid = old(self).pt_mp.spec_index(root).view().higher.pcid->Some_0;
                let dirty_entry = old(self).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid);
                ||| old(self).cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
                ||| old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
                ||| dirty_entry is Some && dirty_entry.unwrap().pagetable_ptr != root
                ||| single_structure_cache_subset_of_present_pagetable(old(self).cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root))
            }),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), lctx.thread_id()),
            final(self).inv(),
            typed_lock_maps_aligned(final(self), lctx),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            *final(self) == (KernelK { pt_mp: final(self).pt_mp, ..*old(self) }),
            final(self).pt_mp.unchanged_except(&old(self).pt_mp, root),
            forall|k: RwLockPageTableRoot| #![trigger final(self).pt_mp.lock_id_by_key(k)] old(self).pt_mp.dom().contains(k) ==> final(self).pt_mp.lock_id_by_key(k) == old(self).pt_mp.lock_id_by_key(k),
            final(self).pt_mp.spec_index(root).locking_thread() == old(self).pt_mp.spec_index(root).locking_thread(),
            final(self).pt_mp.spec_index(root).being_killed() == old(self).pt_mp.spec_index(root).being_killed(),
            final(self).pt_mp.spec_index(root).view().higher == (PageTableHigher { table_stale_cpus: final(self).pt_mp.spec_index(root).view().higher.table_stale_cpus, ..old(self).pt_mp.spec_index(root).view().higher }),
            final(self).pt_mp.spec_index(root).view().lower_backup == old(self).pt_mp.spec_index(root).view().lower_backup,
            final(self).pt_mp.spec_index(root).view().higher.table_stale_cpus.view() == table_stale_cpus_after(update, old(self).pt_mp.spec_index(root).view().higher.table_stale_cpus.view()),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), root).mapping_4k() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_4k(),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), root).mapping_2m() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_2m(),
            whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), root).mapping_1g() == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), root).mapping_1g(),
    {
        proof {
            pagetable_perms_wf_implies_map_perms_wf(old(self).pt_mp);
            pagetable_perms_wf_at(old(self).pt_mp, root);
            old(self).pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), root);
        }
        let pagetable = self.pt_mp.borrow_mut_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(lctx), Tracked(table_perm));
        pagetable.higher.table_stale_cpus = Ghost(table_stale_cpus_after(update, pagetable.higher.table_stale_cpus.view()));
        proof {
            reveal(table_stale_cpus_update_eof_transition_framing);
            table_stale_cpus_update_eof(*old(self), *self, root, update);
            assert(pagetable_window_typed_lock_map_aligned(self.pt_mp, self.pt_lower.view(), lctx.pagetable_window_lock_map(), lctx.pagetable_lock_map(), lctx.thread_id())) by {
                reveal(table_stale_cpus_update_eof_transition_framing);
                reveal(pagetable_window_typed_lock_map_aligned);
            };
            assert(typed_lock_maps_aligned(self, lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by {
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged);
            };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        }
    }
}
} // verus!
