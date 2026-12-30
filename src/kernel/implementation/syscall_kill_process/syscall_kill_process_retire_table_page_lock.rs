// Module group: `syscall_kill_process_retire_table_page_lock`, `syscall_kill_process_retire_roots`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_kill_process_retire_pages::kill_retire_lock_cache;
use super::syscall_kill_process_spec::*;
use super::syscall_kill_process_walk::*;
use super::syscall_kill_process_walk_spec::*;
use super::syscall_kill_process_retire_pages_lock::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_spec::*;

// ---- syscall_kill_process_retire_table_page_lock.rs ----
verus! {
/// Write-lock what retiring the table page `pg_ptr` that `scan` names from the write-held table `table` of the zombie
/// `target` (its write-held IOMMU table when `iommu`) takes: the page and, after a step boundary the projection does not
/// show, shard `cpu_id` of the 4K allocator of the page's owner. Returns the page and cache permissions, the owner and its
/// 4K allocator, and the lock maps held after the page lock.
pub(crate) fn kill_retire_lock_table_page(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, target: RwLockProcessPtr, iommu: bool, table: RwLockPageTableRoot,
    scan: StructureScan, pg_ptr: PagePtr,
) -> (ret: (Tracked<LockPerm>, Tracked<LockPerm>, RwLockContainerPtr, RwLockPageAllocatorPtr, Ghost<LocalContext>))
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        held_locks_order_below(old(krnl), old(lctx), PAGE_TABLE_LOCK_MAJOR),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).process_lock_map().dom().contains(target),
        old(krnl).prc_mp.spec_index(target).view().zombie,
        page_ptr_valid(pg_ptr),
        scan.spec_table_page() == Some(pg_ptr),
        !iommu ==> {
            &&& old(krnl).prc_mp.spec_index(target).view().pt_ptr == table
            &&& old(krnl).pt_mp.dom().contains(table)
            &&& typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), table, TypedLockMode::Write)
            &&& old(lctx).pagetable_lock_map().dom() == set![table]
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), table).structure_scan_wf(scan)
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), table).leaves_present()
        },
        iommu ==> {
            &&& old(krnl).prc_mp.spec_index(target).view().it_ptr == Some(table)
            &&& old(krnl).it_mp.dom().contains(table)
            &&& typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), table, TypedLockMode::Write)
            &&& old(krnl).it_mp.spec_index(table).view().structure_scan_wf(scan)
        },
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: table, table_type: if iommu { IOMMU_TYPE } else { PT_TYPE } } }),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).view() == old(steps).view(),
        final(steps).snapshot_k() == *final(krnl),
        ret.4.view().thread_id() == old(lctx).thread_id(),
        !old(lctx).page_lock_map().dom().contains(page_ptr2page_index(pg_ptr)),
        typed_lock_maps_inserted(old(lctx), &ret.4.view(), KernelObjId::Page(page_ptr2page_index(pg_ptr)), ret.4.view().page_lock_map()[page_ptr2page_index(pg_ptr)]),
        !ret.4.view().allocator_cache_4k_lock_map().dom().contains((ret.3, cpu_id)),
        typed_lock_maps_inserted(&ret.4.view(), final(lctx), KernelObjId::AllocatorCache(PageSize::SZ4k, ret.3, cpu_id), final(lctx).allocator_cache_4k_lock_map()[(ret.3, cpu_id)]),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).allocator_cache_4k_lock_map(), (ret.3, cpu_id), TypedLockMode::Write),
        ret.0.view().state() is WriteLock,
        ret.0.view().thread_id() == final(lctx).thread_id(),
        ret.0.view().token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
        ret.1.view().state() is WriteLock,
        ret.1.view().thread_id() == final(lctx).thread_id(),
        ret.1.view().token() == final(krnl).allc_4k_mp.spec_index(ret.3).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view(),
        ret.2 == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn,
        final(krnl).ctn_mp.dom().contains(ret.2),
        final(krnl).ctn_mp.spec_index(ret.2).view_rodata().view().allc_ptr_4k == ret.3,
        final(krnl).allc_4k_mp.dom().contains(ret.3),
        final(krnl).allc_4k_mp.spec_index(ret.3).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_threads_unchanged(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        iommu ==> held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        !iommu ==> {
            &&& final(krnl).pt_mp.dom().contains(table)
            &&& final(krnl).pt_mp.spec_index(table).locking_thread() == old(krnl).pt_mp.spec_index(table).locking_thread()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), table) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), table)
        },
{
    let pg_idx = page_ptr2page_index(pg_ptr);
    let Tracked(page_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        krnl.prc_mp.typed_lock_map_aligned_held_in_dom(lctx.process_lock_map(), lctx.thread_id());
        kernel_endpoint_nonlock_fields_unchanged_for_equal(steps.snapshot_k().edp_mp, krnl.edp_mp); kernel_lock_states_unchanged_except_tables_of_implies_u_eq(&steps.snapshot_k(), &*krnl, Some(target));
        krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
        page_array_wf_implies_page_array_inv(krnl.pg_arr);
    }
    let owner = krnl.pg_arr.borrow_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_perm)).owning_ctn;
    proof {
        container_objects_wf_at(krnl.ctn_mp, owner);
    }
    let allc_ptr = krnl.ctn_mp.borrow_rodata(owner).borrow().allc_ptr_4k;
    proof { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, owner); }
    let ghost page_lctx = *lctx;
    let Tracked(cache_perm) = kill_retire_lock_cache(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), allc_ptr, cpu_id, 1, Ghost(pg_idx));
    proof {
        assert(old(lctx).page_lock_map() =~= page_lctx.page_lock_map().remove(pg_idx));
        if !iommu {
            assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), table) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), table)) by {
                old(krnl).pt_mp.typed_lock_map_aligned_write_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), table);
                pagetable_lower_backup_wf_at(krnl.pt_mp, krnl.pt_lower.view(), table);
            };
        }
    }
    (Tracked(page_perm), Tracked(cache_perm), owner, allc_ptr, Ghost(page_lctx))
}
} // verus!

// ---- syscall_kill_process_retire_roots.rs ----
verus! {
/// With the pages and tables that `kill_retire_hold_tables` returned write-held, write-hold the root table pages `cr3` of
/// the empty zombie target's page table `pagetable` and `iommu_cr3` of its IOMMU table `iommu_table`, sorted by index, and
/// end the step, which the projection does not show. Returns the pages the retirement frees with the permissions of every
/// held page.
pub(crate) fn kill_retire_hold_roots(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, Tracked(page_perms): Tracked<Map<PageIndex, LockPerm>>,
    Tracked(pt_perm): Tracked<&LockPerm>, Tracked(it_perm): Tracked<&Option<LockPerm>>, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>, cr3: usize,
    iommu_cr3: Option<usize>, ctn_ptr: RwLockContainerPtr, Ghost(scope): Ghost<KillScope>,
) -> (ret: (ArrayVec<PageIndex, 5>, Tracked<Map<PageIndex, LockPerm>>))
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        kill_retire_held_state(*old(krnl), *old(lctx), prc_ptr, thrd_ptr, target, page_perms, *pt_perm, *it_perm),
        held_locks_order_below(old(krnl), old(lctx), PAGETABLE_PAGE_MAJOR),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        kill_chain_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        kill_retire_tables_emptied(*old(krnl), target),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(target).view().it_ptr == iommu_table,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().cr3 == cr3,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().iommu_cr3 == iommu_cr3,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view(),
        killer_held_context_except_tables(*final(krnl), *final(lctx), prc_ptr, thrd_ptr, final(lctx).container_lock_map().dom()),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).page_lock_map().dom() == ret.0.view().to_set(),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p) && ({
                &&& final(krnl).prc_mp.spec_index(p).view() == old(krnl).prc_mp.spec_index(p).view()
                &&& final(krnl).prc_mp.spec_index(p).view_rodata() == old(krnl).prc_mp.spec_index(p).view_rodata()
                &&& final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread()
                &&& final(krnl).prc_mp.spec_index(p).control() == old(krnl).prc_mp.spec_index(p).control()
            }),
        ({
            &&& final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view()
            &&& final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata()
            &&& final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread()
            &&& final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control()
        }),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        final(krnl).pt_mp.dom().contains(pagetable),
        final(krnl).pt_mp.spec_index(pagetable).view() == old(krnl).pt_mp.spec_index(pagetable).view(),
        final(krnl).pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
        iommu_table is Some ==> final(krnl).it_mp.dom().contains(iommu_table->Some_0) && final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        ret.0.wf(),
        ret.0.view() == kill_retire_pages(*final(krnl), target),
        ret.0.view().no_duplicates(),
        index_valid(NUM_PAGES, ret.0.view()[0]),
        final(lctx).page_lock_map().dom().contains(ret.0.view()[0]),
        final(krnl).pg_arr.spec_index(ret.0.view()[0]).view().view().owning_ctn == ctn_ptr,
        ret.1.view().dom() == ret.0.view().to_set(),
        forall|p: PageIndex| #![trigger ret.1.view().dom().contains(p)] ret.1.view().dom().contains(p) ==> {
            &&& typed_lock_map_contains_mode(final(lctx).page_lock_map(), p, TypedLockMode::Write)
            &&& ret.1.view()[p].state() is WriteLock
            &&& ret.1.view()[p].thread_id() == final(lctx).thread_id()
            &&& ret.1.view()[p].token() == final(krnl).pg_arr.spec_index(p).view().locking_thread()->Write_lock_id
        },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view_rodata() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_rodata(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).control() == old(krnl).thrd_mp.spec_index(thrd_ptr).control(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
{
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        process_objects_wf_at(krnl.prc_mp, target);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, target);
        let pt = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
        pagetable_objects_wf_at(krnl.pt_mp, pagetable);
        assert(page_ptr_valid(target)
            && krnl.pg_arr.spec_index(page_ptr2page_index(target)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsProcess })) by { process_pages_wf_process_at(krnl.prc_mp, krnl.pg_arr, target); };
        pagetable_pages_wf_root_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pagetable);
        assert(pt.page_closure().contains(pt.cr3())) by { pt.higher.wf_l4_cr3_at(); };
        pagetable_pages_wf_closure_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pagetable, pt.cr3());
        if let Some(it) = iommu_table {
            let it_view = krnl.it_mp.spec_index(it).view();
            iommu_table_objects_wf_at(krnl.it_mp, it);
            iommu_table_pages_wf_root_page_at(krnl.it_mp, krnl.pg_arr, it);
            assert(it_view.page_closure().contains(it_view.cr3)) by { it_view.wf_l4_at(0); };
            iommu_table_pages_wf_closure_page_at(krnl.it_mp, krnl.pg_arr, it, it_view.cr3);
        }
    }
    let mut pages: ArrayVec<PageIndex, 5> = ArrayVec::new_with_init_value(0);
    let mut roots: ArrayVec<PageIndex, 5> = ArrayVec::new_with_init_value(0);
    pages.push(page_ptr2page_index(target));
    pages.push(page_ptr2page_index(pagetable));
    pages.push(page_ptr2page_index(cr3));
    roots.push(page_ptr2page_index(cr3));
    if let Some(it) = iommu_table {
        let it_root = page_ptr2page_index(iommu_cr3.unwrap());
        pages.push(page_ptr2page_index(it));
        pages.push(it_root);
        roots.push(it_root);
    }
    proof { assert(pages.view() =~= kill_retire_pages(*krnl, target)); }
    let sorted_roots = kill_retire_sort_pages(&roots);
    let Tracked(page_lock_perms) = wlock_kill_retire_pages(krnl, &sorted_roots, Ghost(PAGETABLE_PAGE_MAJOR), Tracked(&mut *lctx), Tracked(page_perms));
    proof {
        assert(lctx.page_lock_map().dom() =~= pages.view().to_set()) by { broadcast use vstd::seq_lib::lemma_seq_contains_after_push; };
        assert(index_valid(NUM_PAGES, pages.view()[0]) && lctx.page_lock_map().dom().contains(pages.view()[0])
            && krnl.pg_arr.spec_index(pages.view()[0]).view().view().owning_ctn == ctn_ptr) by { page_ptr_roundtrip(); process_object_pages_owner_wf_at(krnl.prc_mp, krnl.pt_mp, krnl.it_mp, krnl.pg_arr, pages.view()[0]); };
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        kernel_lock_states_unchanged_except_tables_of_implies_u_eq(&steps.snapshot_k(), &*krnl, Some(target));
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
    }
    (pages, Tracked(page_lock_perms))
}
} // verus!
