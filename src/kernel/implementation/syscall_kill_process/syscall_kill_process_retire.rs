use vstd::prelude::*;
use crate::*;
use super::syscall_kill_process_spec::*;
use super::syscall_kill_process_trace::*;
use super::syscall_kill_process_walk::*;
use super::syscall_kill_process_walk_spec::*;
use super::syscall_kill_process_retire_pages::*;
use super::syscall_kill_process_retire_pages_lock::*;
use super::syscall_kill_process_retire_roots::kill_retire_hold_roots;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_eof::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::kill_container_retire_count;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::{kill_container_page_move_count, kill_container_own_count, kill_container_other_count};

verus! {
/// Retire the empty zombie target and walk its parent again: write-hold its process page, its
/// tables' object pages, and its tables, unlink their structure pages, then retire the process with its tables and their
/// root pages.
pub(crate) fn kill_retire_target(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&mut Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
    Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
) -> (parent: RwLockProcessPtr)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *old(chain_perms)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        scope is Subtree || 1 < chain.len(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Subtree ==> final(steps).view().len() <= old(steps).view().len() + MAX_CONTAINER_TREE_DEPTH + 2,
        scope is Container ==> final(steps).view().len() <= old(steps).view().len() + 2 * NUM_PAGES + 1,
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1 <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        scope is Container
            ==> kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
                <= kill_container_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain.drop_last(), None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm,
            *final(chain_perms)),
        parent == if chain.len() == 1 { prc_ptr } else { chain[chain.len() - 2] },
        final(krnl).prc_mp.spec_index(parent).view().children.view() == old(krnl).prc_mp.spec_index(parent).view().children.view().remove_value(target),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) && p != parent && p != target ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); }
    let (pagetable, iommu_table) = {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        let process = krnl.prc_mp.borrow_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        (process.pt_ptr, process.it_ptr)
    };
    let (_, Tracked(page_perms), Tracked(pt_perm), Tracked(it_perm)) = kill_retire_hold_tables(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr,
        thrd_ptr, target, Ghost(chain), Tracked(&*chain_perms), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Ghost(scope));
    proof { process_objects_wf_at(krnl.prc_mp, target); }
    kill_retire_structure_pages(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(&*chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), Tracked(&page_perms), Tracked(&pt_perm), Tracked(&it_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    proof {
        process_objects_wf_at(krnl.prc_mp, target);
        assert(kernel_steps_prefix_unchanged(old(steps).view(), old(steps).view())) by { reveal(kernel_steps_prefix_unchanged); };
        steps_extended_implies_kill_process_retire_count_monotone(old(steps).view(), steps.view(), start, cpu_id);
    }
    kill_retire_process(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(&mut *chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), Tracked(page_perms), Tracked(pt_perm), Tracked(it_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx))
}

/// Write-hold the empty zombie target's process page and its tables' object pages, sorted by index, then its page table
/// `pagetable` and its IOMMU table `iommu_table`, and end the step, which the projection does not show. Returns those pages
/// with the permissions of the pages and tables.
pub(crate) fn kill_retire_hold_tables(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Ghost(scope): Ghost<KillScope>,
) -> (ret: (ArrayVec<PageIndex, 5>, Tracked<Map<PageIndex, LockPerm>>, Tracked<LockPerm>, Tracked<Option<LockPerm>>))
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(target).view().it_ptr == iommu_table,
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view(),
        kill_retire_held_state(*final(krnl), *final(lctx), prc_ptr, thrd_ptr, target, ret.1.view(), ret.2.view(), ret.3.view()),
        held_locks_order_below(final(krnl), final(lctx), PAGE_TABLE_LOCK_MAJOR),
        final(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        kill_chain_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view()
            &&& final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata()
            &&& final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread()
            &&& final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control()
            &&& final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock()
        }),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).leaves_present(),
        ({
            let pt = whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable);
            &&& pt.lower.hidden_l1_tables_in_locked_windows()
            &&& pt.lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty()
            &&& pt.higher.table_stale_cpus.view() == Set::<CpuId>::empty()
            &&& pt.lower.all_windows_unlocked()
        }),
        iommu_table is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0).view().leaves_present(),
        ret.0.wf(),
        0 < ret.0.view().len(),
        ret.0.view().no_duplicates(),
        ret.0.view().to_set() == kill_retire_held_pages(*final(krnl), target),
        forall|k: int| #![trigger ret.0.view()[k]] 0 <= k < ret.0.view().len() ==> index_valid(NUM_PAGES, ret.0.view()[k]),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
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
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
{
    proof {
        process_objects_wf_at(krnl.prc_mp, target);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, target);
        process_pages_wf_process_at(krnl.prc_mp, krnl.pg_arr, target);
        pagetable_pages_wf_root_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pagetable);
        if let Some(it) = iommu_table { iommu_table_pages_wf_root_page_at(krnl.it_mp, krnl.pg_arr, it); }
    }
    let mut held: ArrayVec<PageIndex, 5> = ArrayVec::new_with_init_value(0);
    held.push(page_ptr2page_index(target));
    held.push(page_ptr2page_index(pagetable));
    if let Some(it) = iommu_table { held.push(page_ptr2page_index(it)); }
    let sorted = kill_retire_sort_pages(&held);
    let Tracked(page_perms) = wlock_kill_retire_pages(krnl, &sorted, Ghost(ALLOCATED_PAGE_MAJOR), Tracked(&mut *lctx), Tracked(Map::<PageIndex, LockPerm>::tracked_empty()));
    let Tracked(pt_perm) = krnl.wlock_pagetable(pagetable, Tracked(&mut *lctx));
    let Tracked(it_perm) = match iommu_table {
        Some(it) => {
            let Tracked(perm) = krnl.wlock_iommu_table(it, Tracked(&mut *lctx));
            Tracked(Some(perm))
        },
        None => Tracked(None),
    };
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        kernel_lock_states_unchanged_except_tables_of_implies_u_eq(&steps.snapshot_k(), &*krnl, Some(target));
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
        assert(held.view().to_set() =~= kill_retire_held_pages(*krnl, target)) by { broadcast use vstd::seq_lib::lemma_seq_contains_after_push; };
        assert(lctx.page_lock_map().dom() =~= held.view().to_set() && lctx.pagetable_lock_map().dom() =~= set![pagetable] && lctx.iommu_table_lock_map().dom() =~= match iommu_table { Some(it) => set![it], None => Set::<RwLockPageTableRoot>::empty() });
    }
    (held, Tracked(page_perms), Tracked(pt_perm), Tracked(it_perm))
}

/// Retire the empty zombie target in one step once the pages that `kill_retire_hold_tables` returned and its tables, which
/// hold only their root tables, are write-held: take its tables' root pages, the 4K allocator cache on `cpu_id` of its
/// container (drained first when it lacks room for the pages), and that allocator's quota; then the process leaves its
/// parent, its ancestors' subtrees, and its container, its tables leave their maps, its pages return to the cache with
/// their quota, and the killer walks the parent again.
pub(crate) fn kill_retire_process(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&mut Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, Tracked(page_perms): Tracked<Map<PageIndex, LockPerm>>,
    Tracked(pt_perm): Tracked<LockPerm>, Tracked(it_perm): Tracked<Option<LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
) -> (parent: RwLockProcessPtr)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_retire_held_state(*old(krnl), *old(lctx), prc_ptr, thrd_ptr, target, page_perms, pt_perm, it_perm),
        held_locks_order_below(old(krnl), old(lctx), PAGETABLE_PAGE_MAJOR),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        kill_chain_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *old(chain_perms)),
        kill_retire_tables_emptied(*old(krnl), target),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        scope is Subtree || 1 < chain.len(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(steps).view().len() <= old(steps).view().len() + 1,
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1 <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        scope is Container
            ==> kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
                <= kill_container_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain.drop_last(), None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm,
            *final(chain_perms)),
        parent == if chain.len() == 1 { prc_ptr } else { chain[chain.len() - 2] },
        final(krnl).prc_mp.spec_index(parent).view().children.view() == old(krnl).prc_mp.spec_index(parent).view().children.view().remove_value(target),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) && p != parent && p != target ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    hide(Seq::no_duplicates);
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        process_objects_wf_at(krnl.prc_mp, target);
        process_objects_wf_at(krnl.prc_mp, prc_ptr);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        if scope is Subtree {
            assert(krnl.prc_mp.spec_index(target).view().uppertree_seq.view().contains(prc_ptr)) by {
                let owner = krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn;
                let tree = krnl.ctn_mp.spec_index(owner).view_ghost().owned_prcs.view();
                let root = krnl.ctn_mp.spec_index(owner).view().root_prc;
                container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, owner); process_subtree_set_wf_at(root, tree, krnl.prc_mp, prc_ptr, target);
            };
        }
    }
    let (pagetable, iommu_table) = {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        let process = krnl.prc_mp.borrow_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        (process.pt_ptr, process.it_ptr)
    };
    let (ctn_ptr, parent, cr3, iommu_cr3) = {
        let target_ro = krnl.prc_mp.borrow_rodata(target).borrow();
        (target_ro.owning_ctn, target_ro.parent, target_ro.cr3, target_ro.iommu_cr3)
    };
    let (pages, Tracked(page_lock_perms)) = kill_retire_hold_roots(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain),
        Tracked(&*chain_perms), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(page_perms), Tracked(&pt_perm), Tracked(&it_perm), pagetable, iommu_table, cr3,
        iommu_cr3, ctn_ptr, Ghost(scope));
    let tracked target_perm = chain_perms.tracked_remove(target);
    let tracked parent_perm = if chain.len() == 1 { process_perm } else { chain_perms.tracked_borrow(chain[chain.len() - 2]) };
    let parent = parent.unwrap();
    proof { container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target); container_objects_wf_at(krnl.ctn_mp, ctn_ptr); }
    let allc_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_4k;
    proof {
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    }
    let Tracked(cache_lock_perm) = kill_retire_lock_cache(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), allc_ptr, cpu_id, pages.len(), Ghost(pages.view()[0]));
    proof { process_objects_wf_at(krnl.prc_mp, target); }
    let ghost base = steps.snapshot_k();
    let ghost base_lctx = *lctx;
    proof {
        kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, ctn_ptr);
        process_objects_wf_at(krnl.prc_mp, prc_ptr);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
        if krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr {
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
            container_process_quota_sums_bounded(&*krnl, ctn_ptr, prc_ptr);
        }
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable)) by {
            old(krnl).pt_mp.typed_lock_map_aligned_write_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), pagetable);
            pagetable_lower_backup_wf_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable); pagetable_lower_backup_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
        };
    }
    let same = krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn == ctn_ptr;
    let Tracked(quota_lock_perm) = if same {
        Tracked(None)
    } else {
        let Tracked(perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
        Tracked(Some(perm))
    };
    kill_retire_commit(krnl, Tracked(&mut *lctx), cpu_id, prc_ptr, Tracked(process_perm), target, parent, ctn_ptr, allc_ptr, pagetable, iommu_table, &pages, Tracked(target_perm), Tracked(parent_perm),
        Tracked(page_lock_perms), Tracked(pt_perm), Tracked(it_perm), Tracked(cache_lock_perm), Tracked(quota_lock_perm), Ghost(base));
    kill_retire_end_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, parent, ctn_ptr, allc_ptr, Tracked(thread_perm),
        Ghost(base), Ghost(base_lctx), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    parent
}

/// End the step that retired the empty zombie `target` from `base`, which the killer `thrd_ptr` on `cpu_id` began holding
/// `base_lctx`: record the killer's walk to the target's parent `parent_ptr` and pass the step boundary, which keeps the
/// held processes and containers, the cpu, and the killer.
pub(crate) fn kill_retire_end_step(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    Tracked(thread_perm): Tracked<&LockPerm>, Ghost(base): Ghost<KernelK>, Ghost(base_lctx): Ghost<LocalContext>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
    Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        base.inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == base,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.state() is WriteLock,
        thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.token() == base.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        typed_lock_maps_aligned(&base, &base_lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(base_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(base_lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(base_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(base_lctx.process_lock_map(), target, TypedLockMode::Write),
        base.thrd_mp.dom().contains(thrd_ptr),
        base.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        base.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        base.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, KillStage::Retire),
        scope matches KillScope::Container { ctn_ptr: container } ==> base.ctn_mp.dom().contains(container) && typed_lock_map_contains_mode(base_lctx.container_lock_map(), container, TypedLockMode::Write),
        scope is Subtree ==> ctn_ptr == base.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container } ==> ctn_ptr == container && ctn_ptr != base.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            && base.ctn_mp.spec_index(container).view().uppertree_seq.view().contains(base.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
        base.prc_mp.dom().contains(target),
        base.prc_mp.spec_index(target).being_killed(),
        base.prc_mp.spec_index(target).view().zombie,
        base.prc_mp.spec_index(target).view().children.view().len() == 0,
        base.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        base.prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
        base.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr),
        base.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        base.ctn_mp.dom().contains(ctn_ptr),
        base.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        *old(krnl) == (KernelK { prc_mp: old(krnl).prc_mp, ctn_mp: old(krnl).ctn_mp, pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, it_mp: old(krnl).it_mp,
            pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..base }),
        old(krnl).prc_mp.dom() == base.prc_mp.dom().remove(target),
        forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)] old(krnl).prc_mp.dom().contains(p) ==> {
            let old_p = base.prc_mp.spec_index(p);
            let new_p = old(krnl).prc_mp.spec_index(p);
            &&& new_p.view() == (Process {
                children: if p == parent_ptr { new_p.view().children } else { old_p.view().children },
                quota_4k: if p == prc_ptr && base.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr {
                    (old_p.view().quota_4k + kill_retire_pages(base, target).len()) as usize
                } else { old_p.view().quota_4k },
                ..old_p.view()
            })
            &&& new_p.view_ghost() == if base.prc_mp.spec_index(target).view().uppertree_seq.view().contains(p) {
                ProcessGhost { subtree_set: Ghost(old_p.view_ghost().subtree_set.view().remove(target)), ..old_p.view_ghost() }
            } else { old_p.view_ghost() }
            &&& new_p.view_rodata() == old_p.view_rodata()
            &&& new_p.locking_thread() == old_p.locking_thread()
            &&& new_p.control() == old_p.control()
            &&& new_p.view_lock() == old_p.view_lock()
            &&& new_p.is_init() == old_p.is_init()
            &&& new_p.being_killed() == old_p.being_killed()
        },
        old(krnl).prc_mp.spec_index(parent_ptr).view().children.view() == base.prc_mp.spec_index(parent_ptr).view().children.view().remove_value(target),
        base.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr ==>
            old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k as int == base.prc_mp.spec_index(prc_ptr).view().quota_4k as int + kill_retire_pages(base, target).len(),
        old(krnl).ctn_mp.dom() == base.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(c)] base.ctn_mp.dom().contains(c) && c != ctn_ptr ==> old(krnl).ctn_mp.spec_index(c) == base.ctn_mp.spec_index(c),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view() == base.ctn_mp.spec_index(ctn_ptr).view(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == base.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost {
            owned_prcs: Ghost(base.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().remove(target)), ..base.ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == base.ctn_mp.spec_index(ctn_ptr).locking_thread(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).control() == base.ctn_mp.spec_index(ctn_ptr).control(),
        forall|a: RwLockPageAllocatorPtr| #![trigger old(krnl).allc_4k_mp.spec_index(a)]
            base.allc_4k_mp.dom().contains(a) && a != allc_ptr ==> old(krnl).allc_4k_mp.spec_index(a).quota.view() == base.allc_4k_mp.spec_index(a).quota.view(),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int == base.allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int
            + if base.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr { 0 } else { kill_retire_pages(base, target).len() },
        old(krnl).pt_mp.dom() == base.pt_mp.dom().remove(base.prc_mp.spec_index(target).view().pt_ptr),
        forall|t: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(t)] #![trigger old(krnl).pt_lower.view().spec_index(t)]
            old(krnl).pt_mp.dom().contains(t) ==> old(krnl).pt_mp.spec_index(t) == base.pt_mp.spec_index(t) && old(krnl).pt_lower.view().spec_index(t) == base.pt_lower.view().spec_index(t),
        old(krnl).it_mp.dom() == match base.prc_mp.spec_index(target).view().it_ptr { Some(it) => base.it_mp.dom().remove(it), None => base.it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(t)] old(krnl).it_mp.dom().contains(t) ==> old(krnl).it_mp.spec_index(t) == base.it_mp.spec_index(t),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|b: Seq<KernelStep>| kernel_steps_prefix_unchanged(b, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(b, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(steps).view().len() <= old(steps).view().len() + 1,
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1 <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        scope is Container
            ==> kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
                <= kill_container_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: Ghost(kill_scope_progress(scope, parent_ptr, KillStage::Walk)), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
{
    let ghost retired = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, parent_ptr, KillStage::Walk)), Tracked(&*lctx), Tracked(thread_perm));
    proof {
        let pre_u = kernel_k_to_kernel_u(base);
        let post_u = kernel_k_to_kernel_u(*krnl);
        let before = steps.view();
        kill_step_pre_from_k(&base, &base_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Retire, scope); kill_retire_pre_from_k(&base, target, parent_ptr);
        process_cpu_wf_at(base.prc_mp, base.cpu_arr, cpu_id);
        kernel_zombie_process_retired_implies_u_step(&base, &retired, prc_ptr, target, parent_ptr, ctn_ptr, allc_ptr);
        kernel_thread_syscall_progress_changed_implies_u_step(&retired, &*krnl, thrd_ptr);
        kill_retire_step_from_u(pre_u, kernel_k_to_kernel_u(retired), post_u, cpu_id, thrd_ptr, target, parent_ptr, retired.prc_mp.spec_index(prc_ptr).view().quota_4k, retired.allc_4k_mp.spec_index(allc_ptr).quota.view().view(), scope);
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kill_trace_push(&*steps, before, start, pre, pre_u, post_u, cpu_id, ctx);
    }
}

/// With the zombie target's pages, tables, and its container's 4K allocator cache on `cpu_id` and quota write-held,
/// retire the target: its tables leave their maps, it leaves its parent, its ancestors' subtrees, and its container,
/// its pages return to the cache with their quota, and those locks are released. The caller ends the step.
pub(crate) fn kill_retire_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>, pages: &ArrayVec<PageIndex, 5>,
    Tracked(target_perm): Tracked<LockPerm>, Tracked(parent_perm): Tracked<&LockPerm>, Tracked(page_lock_perms): Tracked<Map<PageIndex, LockPerm>>,
    Tracked(pt_lock_perm): Tracked<LockPerm>, Tracked(it_lock_perm): Tracked<Option<LockPerm>>, Tracked(cache_lock_perm): Tracked<LockPerm>,
    Tracked(quota_lock_perm): Tracked<Option<LockPerm>>, Ghost(base): Ghost<KernelK>,
)
    requires
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(krnl).inv(),
        base.inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        prc_ptr != target,
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr ==> old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k <= old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view(),
        old(krnl).prc_mp.dom().contains(target),
        old(krnl).prc_mp.spec_index(target).being_killed(),
        old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
        old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        old(krnl).prc_mp.spec_index(target).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(target).view().it_ptr == iommu_table,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_ptr),
        parent_ptr != target,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        parent_perm.state() is WriteLock,
        parent_perm.thread_id() == old(lctx).thread_id(),
        parent_perm.token() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        old(lctx).pagetable_lock_map().dom() == set![pagetable],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pt_lock_perm.state() is WriteLock,
        pt_lock_perm.thread_id() == old(lctx).thread_id(),
        pt_lock_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        ({
            let pt = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            &&& pt.page_closure() =~= set![pt.cr3()]
            &&& pt.higher.table_stale_cpus.view() == Set::<CpuId>::empty()
            &&& pt.mapping_4k().dom() =~= Set::<VAddr>::empty()
            &&& pt.mapping_2m().dom() =~= Set::<VAddr>::empty()
            &&& pt.mapping_1g().dom() =~= Set::<VAddr>::empty()
        }),
        old(lctx).iommu_table_lock_map().dom() == match iommu_table { Some(it) => set![it], None => Set::<RwLockPageTableRoot>::empty() },
        it_lock_perm is Some == iommu_table is Some,
        iommu_table is Some ==> {
            let it = old(krnl).it_mp.spec_index(iommu_table->Some_0);
            &&& typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table->Some_0, TypedLockMode::Write)
            &&& it_lock_perm->Some_0.state() is WriteLock
            &&& it_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& it_lock_perm->Some_0.token() == it.locking_thread()->Write_lock_id
            &&& it.view().page_closure() =~= set![it.view().cr3]
            &&& it.view().mapping_4k().dom() =~= Set::<VAddr>::empty()
        },
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(lctx).allocator_cache_4k_lock_map().dom() == set![(allc_ptr, cpu_id)],
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        forall|d: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(d)] old(lctx).process_lock_map().dom().contains(d) && old(krnl).prc_mp.spec_index(d).killer_info() is Some
            ==> old(krnl).prc_mp.spec_index(d).killer_info()->Some_0.prc_ptr != target && old(krnl).prc_mp.spec_index(d).view_rodata().view().owning_ctn == ctn_ptr,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && old(krnl).ctn_mp.spec_index(c).killer_info() is Some ==> old(krnl).ctn_mp.spec_index(c).killer_info()->Some_0.prc_ptr != target,
        cache_lock_perm.state() is WriteLock,
        cache_lock_perm.thread_id() == old(lctx).thread_id(),
        cache_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() + pages.view().len() <= ALLOCATOR_MAX_WATERMARK,
        old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value <= old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view(),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view() <= NUM_PAGES * 4096 + NUM_CPUS * ALLOCATOR_MAX_WATERMARK,
        old(lctx).allocator_quota_4k_lock_map().dom() == if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr { Set::<RwLockPageAllocatorPtr>::empty() } else { set![allc_ptr] },
        quota_lock_perm is Some == !(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr),
        quota_lock_perm is Some ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        pages.wf(),
        pages.view() == kill_retire_pages(*old(krnl), target),
        pages.view().no_duplicates(),
        old(lctx).page_lock_map().dom() == pages.view().to_set(),
        page_lock_perms.dom() == pages.view().to_set(),
        forall|p: PageIndex| #![trigger page_lock_perms.dom().contains(p)] page_lock_perms.dom().contains(p) ==> {
            &&& typed_lock_map_contains_mode(old(lctx).page_lock_map(), p, TypedLockMode::Write)
            &&& page_lock_perms[p].state() is WriteLock
            &&& page_lock_perms[p].thread_id() == old(lctx).thread_id()
            &&& page_lock_perms[p].token() == old(krnl).pg_arr.spec_index(p).view().locking_thread()->Write_lock_id
        },
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, pt_mp: old(krnl).pt_mp, it_mp: old(krnl).it_mp, allc_4k_mp: old(krnl).allc_4k_mp, ..base }),
        old(krnl).pt_mp.dom() == base.pt_mp.dom(),
        forall|t: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(t)] old(krnl).pt_mp.dom().contains(t) && t != pagetable ==> old(krnl).pt_mp.spec_index(t) == base.pt_mp.spec_index(t),
        old(krnl).it_mp.dom() == base.it_mp.dom(),
        forall|t: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(t)] old(krnl).it_mp.dom().contains(t) && Some(t) != iommu_table ==> old(krnl).it_mp.spec_index(t) == base.it_mp.spec_index(t),
        old(krnl).allc_4k_mp.dom() == base.allc_4k_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger old(krnl).allc_4k_mp.spec_index(a)]
            old(krnl).allc_4k_mp.dom().contains(a) ==> old(krnl).allc_4k_mp.spec_index(a).quota.view() == base.allc_4k_mp.spec_index(a).quota.view(),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
            old(lctx).thread_lock_map().dom().contains(held_thread) ==> !old(krnl).thrd_mp.spec_index(held_thread).being_killed(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).process_lock_map() == old(lctx).process_lock_map().remove(target),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, it_mp: final(krnl).it_mp,
            pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom().remove(target),
        base.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)] final(krnl).prc_mp.dom().contains(p) ==> {
            let old_p = base.prc_mp.spec_index(p);
            let new_p = final(krnl).prc_mp.spec_index(p);
            &&& new_p.view() == (Process {
                children: if p == parent_ptr { new_p.view().children } else { old_p.view().children },
                quota_4k: if p == prc_ptr && base.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr {
                    (old_p.view().quota_4k + kill_retire_pages(base, target).len()) as usize
                } else { old_p.view().quota_4k },
                ..old_p.view()
            })
            &&& new_p.view_ghost() == if base.prc_mp.spec_index(target).view().uppertree_seq.view().contains(p) {
                ProcessGhost { subtree_set: Ghost(old_p.view_ghost().subtree_set.view().remove(target)), ..old_p.view_ghost() }
            } else { old_p.view_ghost() }
            &&& new_p.view_rodata() == old_p.view_rodata()
            &&& new_p.locking_thread() == old_p.locking_thread()
            &&& new_p.control() == old_p.control()
            &&& new_p.view_lock() == old_p.view_lock()
            &&& new_p.is_init() == old_p.is_init()
            &&& new_p.being_killed() == old_p.being_killed()
        },
        final(krnl).prc_mp.spec_index(parent_ptr).view().children.view() == base.prc_mp.spec_index(parent_ptr).view().children.view().remove_value(target),
        base.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr ==>
            final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k as int == base.prc_mp.spec_index(prc_ptr).view().quota_4k as int + kill_retire_pages(base, target).len(),
        final(krnl).ctn_mp.dom() == base.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] base.ctn_mp.dom().contains(c) && c != ctn_ptr ==> final(krnl).ctn_mp.spec_index(c) == base.ctn_mp.spec_index(c),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view() == base.ctn_mp.spec_index(ctn_ptr).view(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == base.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost {
            owned_prcs: Ghost(base.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().remove(target)), ..base.ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == base.ctn_mp.spec_index(ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).control() == base.ctn_mp.spec_index(ctn_ptr).control(),
        forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(a)]
            base.allc_4k_mp.dom().contains(a) && a != allc_ptr ==> final(krnl).allc_4k_mp.spec_index(a).quota.view() == base.allc_4k_mp.spec_index(a).quota.view(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int == base.allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int
            + if base.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr { 0 } else { kill_retire_pages(base, target).len() },
        final(krnl).pt_mp.dom() == base.pt_mp.dom().remove(pagetable),
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(t)] #![trigger final(krnl).pt_lower.view().spec_index(t)]
            final(krnl).pt_mp.dom().contains(t) ==> final(krnl).pt_mp.spec_index(t) == base.pt_mp.spec_index(t) && final(krnl).pt_lower.view().spec_index(t) == base.pt_lower.view().spec_index(t),
        final(krnl).it_mp.dom() == match iommu_table { Some(it) => base.it_mp.dom().remove(it), None => base.it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).it_mp.spec_index(t)] final(krnl).it_mp.dom().contains(t) ==> final(krnl).it_mp.spec_index(t) == base.it_mp.spec_index(t),
{
    let ghost entry = *krnl;
    let same = kill_retire_commit_mutation(krnl, Tracked(&mut *lctx), cpu_id, prc_ptr, Tracked(process_perm), target, parent_ptr, ctn_ptr, allc_ptr, pagetable, iommu_table, pages,
        Tracked(target_perm), Tracked(parent_perm), Tracked(&page_lock_perms), Tracked(pt_lock_perm), Tracked(it_lock_perm), Tracked(&cache_lock_perm), Tracked(&quota_lock_perm));
    let ghost mid = *krnl;
    proof { kill_retire_eof(entry, mid, *old(lctx), cpu_id, target, parent_ptr, ctn_ptr, allc_ptr); }
    wunlock_kill_retire_allocator_and_pages(krnl, Tracked(&mut *lctx), allc_ptr, cpu_id, pages, same, Tracked(quota_lock_perm), Tracked(cache_lock_perm), Tracked(page_lock_perms));
    proof { assert(krnl.pt_mp == mid.pt_mp && krnl.pt_lower == mid.pt_lower); }
}

/// With the zombie target's pages, tables, and its container's 4K allocator cache on `cpu_id` and quota write-held, retire
/// the target in a released view: its tables leave their maps, it leaves its parent, its ancestors' subtrees, and its
/// container, and its pages return to the cache with their quota. Returns whether the killer's process `prc_ptr` belongs
/// to the target's container `ctn_ptr`.
#[inline(always)]
fn kill_retire_commit_mutation(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>, pages: &ArrayVec<PageIndex, 5>,
    Tracked(target_perm): Tracked<LockPerm>, Tracked(parent_perm): Tracked<&LockPerm>, Tracked(page_lock_perms): Tracked<&Map<PageIndex, LockPerm>>,
    Tracked(pt_lock_perm): Tracked<LockPerm>, Tracked(it_lock_perm): Tracked<Option<LockPerm>>, Tracked(cache_lock_perm): Tracked<&LockPerm>,
    Tracked(quota_lock_perm): Tracked<&Option<LockPerm>>,
) -> (same: bool)
    requires
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        prc_ptr != target,
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr ==> old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k <= old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view(),
        old(krnl).prc_mp.dom().contains(target),
        old(krnl).prc_mp.spec_index(target).being_killed(),
        old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
        old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        old(krnl).prc_mp.spec_index(target).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(target).view().it_ptr == iommu_table,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_ptr),
        parent_ptr != target,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        parent_perm.state() is WriteLock,
        parent_perm.thread_id() == old(lctx).thread_id(),
        parent_perm.token() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        old(lctx).pagetable_lock_map().dom() == set![pagetable],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pt_lock_perm.state() is WriteLock,
        pt_lock_perm.thread_id() == old(lctx).thread_id(),
        pt_lock_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        ({
            let pt = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            &&& pt.page_closure() =~= set![pt.cr3()]
            &&& pt.higher.table_stale_cpus.view() == Set::<CpuId>::empty()
            &&& pt.mapping_4k().dom() =~= Set::<VAddr>::empty()
            &&& pt.mapping_2m().dom() =~= Set::<VAddr>::empty()
            &&& pt.mapping_1g().dom() =~= Set::<VAddr>::empty()
        }),
        old(lctx).iommu_table_lock_map().dom() == match iommu_table { Some(it) => set![it], None => Set::<RwLockPageTableRoot>::empty() },
        it_lock_perm is Some == iommu_table is Some,
        iommu_table is Some ==> {
            let it = old(krnl).it_mp.spec_index(iommu_table->Some_0);
            &&& typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table->Some_0, TypedLockMode::Write)
            &&& it_lock_perm->Some_0.state() is WriteLock
            &&& it_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& it_lock_perm->Some_0.token() == it.locking_thread()->Write_lock_id
            &&& it.view().page_closure() =~= set![it.view().cr3]
            &&& it.view().mapping_4k().dom() =~= Set::<VAddr>::empty()
        },
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(lctx).allocator_cache_4k_lock_map().dom() == set![(allc_ptr, cpu_id)],
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        forall|d: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(d)] old(lctx).process_lock_map().dom().contains(d) && old(krnl).prc_mp.spec_index(d).killer_info() is Some
            ==> old(krnl).prc_mp.spec_index(d).killer_info()->Some_0.prc_ptr != target && old(krnl).prc_mp.spec_index(d).view_rodata().view().owning_ctn == ctn_ptr,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && old(krnl).ctn_mp.spec_index(c).killer_info() is Some ==> old(krnl).ctn_mp.spec_index(c).killer_info()->Some_0.prc_ptr != target,
        cache_lock_perm.state() is WriteLock,
        cache_lock_perm.thread_id() == old(lctx).thread_id(),
        cache_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() + pages.view().len() <= ALLOCATOR_MAX_WATERMARK,
        old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value <= old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view(),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view() <= NUM_PAGES * 4096 + NUM_CPUS * ALLOCATOR_MAX_WATERMARK,
        old(lctx).allocator_quota_4k_lock_map().dom() == if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr { Set::<RwLockPageAllocatorPtr>::empty() } else { set![allc_ptr] },
        quota_lock_perm is Some == !(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr),
        quota_lock_perm is Some ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        pages.wf(),
        pages.view() == kill_retire_pages(*old(krnl), target),
        pages.view().no_duplicates(),
        old(lctx).page_lock_map().dom() == pages.view().to_set(),
        page_lock_perms.dom() == pages.view().to_set(),
        forall|p: PageIndex| #![trigger page_lock_perms.dom().contains(p)] page_lock_perms.dom().contains(p) ==> {
            &&& typed_lock_map_contains_mode(old(lctx).page_lock_map(), p, TypedLockMode::Write)
            &&& page_lock_perms[p].state() is WriteLock
            &&& page_lock_perms[p].thread_id() == old(lctx).thread_id()
            &&& page_lock_perms[p].token() == old(krnl).pg_arr.spec_index(p).view().locking_thread()->Write_lock_id
        },
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
            old(lctx).thread_lock_map().dom().contains(held_thread) ==> !old(krnl).thrd_mp.spec_index(held_thread).being_killed(),
    ensures
        same == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).process_lock_map() == old(lctx).process_lock_map().remove(target),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(lctx).page_lock_map().dom() == old(lctx).page_lock_map().dom(),
        forall|j: int| #![trigger pages.view()[j]] 0 <= j < pages.view().len() ==> {
            let p = pages.view()[j];
            &&& index_valid(NUM_PAGES, p)
            &&& typed_lock_map_contains_mode(final(lctx).page_lock_map(), p, TypedLockMode::Write)
            &&& page_lock_perms.spec_index(p).token() == final(krnl).pg_arr.spec_index(p).view().locking_thread()->Write_lock_id
        },
        cache_lock_perm.token() == final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        quota_lock_perm is Some ==> quota_lock_perm->Some_0.token() == final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id,
        kill_retire_eof_transition_framing(*old(krnl), *final(krnl), cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr),
        old(krnl).prc_mp.spec_index(target).locking_thread() is Write,
        old(krnl).pt_mp.dom().contains(pagetable),
        old(krnl).pt_mp.spec_index(pagetable).locking_thread() is Write,
        iommu_table is Some ==> old(krnl).it_mp.dom().contains(iommu_table->Some_0) && old(krnl).it_mp.spec_index(iommu_table->Some_0).locking_thread() is Write,
        old(krnl).prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr),
        old(krnl).prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(old(krnl).prc_mp.spec_index(target).view().parent_linkedlist_node.addr()),
        old(krnl).prc_mp.spec_index(parent_ptr).view().children.map().spec_index(old(krnl).prc_mp.spec_index(target).view().parent_linkedlist_node.addr()) == target,
        final(krnl).prc_mp.perms_wf(),
        final(krnl).prc_mp.spec_index(parent_ptr).view().children.wf(),
        final(krnl).prc_mp.spec_index(parent_ptr).view().children.view().no_duplicates(),
        !final(krnl).prc_mp.spec_index(parent_ptr).view().children.view().contains(parent_ptr),
        page_array_wf(final(krnl).pg_arr),
        container_objects_wf(final(krnl).ctn_mp),
        pagetable_objects_wf(final(krnl).pt_mp),
        pagetable_lower_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        iommu_table_objects_wf(final(krnl).it_mp),
        final(krnl).allc_4k_mp.perms_wf(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).wf(),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, it_mp: final(krnl).it_mp,
            pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom().remove(target),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)] final(krnl).prc_mp.dom().contains(p) ==> {
            let old_p = old(krnl).prc_mp.spec_index(p);
            let new_p = final(krnl).prc_mp.spec_index(p);
            &&& new_p.view() == (Process {
                children: if p == parent_ptr { new_p.view().children } else { old_p.view().children },
                quota_4k: if p == prc_ptr && old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr {
                    (old_p.view().quota_4k + pages.view().len()) as usize
                } else { old_p.view().quota_4k },
                ..old_p.view()
            })
            &&& new_p.view_ghost() == if old(krnl).prc_mp.spec_index(target).view().uppertree_seq.view().contains(p) {
                ProcessGhost { subtree_set: Ghost(old_p.view_ghost().subtree_set.view().remove(target)), ..old_p.view_ghost() }
            } else { old_p.view_ghost() }
            &&& new_p.view_rodata() == old_p.view_rodata()
            &&& new_p.locking_thread() == old_p.locking_thread()
            &&& new_p.control() == old_p.control()
            &&& new_p.view_lock() == old_p.view_lock()
            &&& new_p.is_init() == old_p.is_init()
            &&& new_p.being_killed() == old_p.being_killed()
        },
        final(krnl).prc_mp.spec_index(parent_ptr).view().children.view() == old(krnl).prc_mp.spec_index(parent_ptr).view().children.view().remove_value(target),
        final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] old(krnl).ctn_mp.dom().contains(c) && c != ctn_ptr ==> final(krnl).ctn_mp.spec_index(c) == old(krnl).ctn_mp.spec_index(c),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost {
            owned_prcs: Ghost(old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().remove(target)), ..old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
        final(krnl).allc_4k_mp.dom() == old(krnl).allc_4k_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(a)]
            old(krnl).allc_4k_mp.dom().contains(a) && a != allc_ptr ==> final(krnl).allc_4k_mp.spec_index(a).quota.view() == old(krnl).allc_4k_mp.spec_index(a).quota.view(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int
            + if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr { 0 } else { pages.view().len() },
        final(krnl).pt_mp.dom() == old(krnl).pt_mp.dom().remove(pagetable),
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(t)] #![trigger final(krnl).pt_lower.view().spec_index(t)]
            final(krnl).pt_mp.dom().contains(t) ==> final(krnl).pt_mp.spec_index(t) == old(krnl).pt_mp.spec_index(t) && final(krnl).pt_lower.view().spec_index(t) == old(krnl).pt_lower.view().spec_index(t),
        final(krnl).it_mp.dom() == match iommu_table { Some(it) => old(krnl).it_mp.dom().remove(it), None => old(krnl).it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).it_mp.spec_index(t)] final(krnl).it_mp.dom().contains(t) ==> final(krnl).it_mp.spec_index(t) == old(krnl).it_mp.spec_index(t),
{
    hide(Seq::no_duplicates);
    let ghost entry = *krnl;
    proof {
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp);
        allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr);
        krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), target);
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
        if let Some(it) = iommu_table { krnl.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), it); }
        pagetable_pages_wf_closure_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pagetable, krnl.pt_mp.spec_index(pagetable).view().higher.cr3);
        if let Some(it) = iommu_table { iommu_table_pages_wf_closure_page_at(krnl.it_mp, krnl.pg_arr, it, krnl.it_mp.spec_index(it).view().cr3); }
        process_pages_wf_process_at(krnl.prc_mp, krnl.pg_arr, target);
        pagetable_pages_wf_root_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pagetable);
        if let Some(it) = iommu_table { iommu_table_pages_wf_root_page_at(krnl.it_mp, krnl.pg_arr, it); }
        if let Some(it) = iommu_table {
            assert(krnl.it_mp.spec_index(it).view().did is None) by {
                process_objects_wf_at(krnl.prc_mp, target); process_emptied_tables_wf_at(krnl.prc_mp, krnl.pt_mp, krnl.pt_lower.view(), krnl.it_mp, krnl.pg_arr, target);
                process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, target); process_iommu_root_table_wf_table_at(krnl.irt.view(), krnl.prc_mp, krnl.it_mp, it);
                if let Some(d) = krnl.it_mp.spec_index(it).view().did {
                    let did_bdf = pci_bdf_of_did(d);
                    pci_function_ownership_wf_function_at(krnl.irt.view(), krnl.prc_mp, krnl.pt_mp, did_bdf.0, did_bdf.1, did_bdf.2);
                }
            };
            iommu_table_without_did_implies_page_unreferenced_by_iommu_caches(*krnl, it, krnl.it_mp.spec_index(it).view().cr3);
            iommu_table_without_did_implies_root_named_by_no_context_entry(*krnl, it);
        }
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        kernel_inv_implies_kill_retire_pages_held_allocated_4k_and_uncached(entry, target, old(lctx).page_lock_map().dom(), allc_ptr, cpu_id);
    }
    let Tracked(process_page_perm) = kill_retire_unlink_process(krnl, Tracked(&mut *lctx), target, parent_ptr, ctn_ptr, Tracked(target_perm), Tracked(parent_perm));
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_objects_wf_at(krnl.prc_mp, parent_ptr); }
    let tables = kill_retire_remove_tables(krnl, Tracked(&mut *lctx), pagetable, iommu_table, Tracked(pt_lock_perm), Tracked(it_lock_perm));
    let tracked mut page_perms = tables.get();
    proof { page_perms.tracked_insert(page_ptr2page_index(target), process_page_perm); }
    kill_retire_pages_to_cache(krnl, pages, Tracked(page_perms), allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(page_lock_perms), Tracked(cache_lock_perm));
    let same = kill_retire_return_page_quota(krnl, Tracked(&*lctx), prc_ptr, Tracked(process_perm), ctn_ptr, allc_ptr, pages, Tracked(quota_lock_perm));
    let ghost mid = *krnl;
    proof { assert(kill_retire_eof_transition_framing(entry, mid, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr)) by { reveal(kill_retire_eof_transition_framing); }; }
    same
}

/// Return the quota of the retired `pages` to the killer's process `prc_ptr` when it belongs to the container `ctn_ptr`,
/// else to the write-held quota of that container's 4K allocator `allc_ptr`; returns whether it belongs to `ctn_ptr`.
#[inline(always)]
fn kill_retire_return_page_quota(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, ctn_ptr: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, pages: &ArrayVec<PageIndex, 5>, Tracked(quota_lock_perm): Tracked<&Option<LockPerm>>,
) -> (same: bool)
    requires
        typed_lock_maps_aligned(old(krnl), lctx),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.view().spec_index(prc_ptr).is_init(),
        old(krnl).prc_mp.view().spec_index(prc_ptr).addr() == prc_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == lctx.thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).wf(),
        pages.wf(),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr
            ==> old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k + pages.view().len() <= usize::MAX,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn != ctn_ptr ==> {
            &&& typed_lock_map_contains_mode(lctx.allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm is Some
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == lctx.thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
            &&& old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.is_init()
            &&& old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value + pages.view().len() <= usize::MAX
        },
    ensures
        same == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr),
        typed_lock_maps_aligned(final(krnl), lctx),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.perms_wf(),
        final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, prc_ptr),
        ({
            let old_p = old(krnl).prc_mp.spec_index(prc_ptr);
            let new_p = final(krnl).prc_mp.spec_index(prc_ptr);
            &&& new_p.view() == (Process { quota_4k: if same { (old_p.view().quota_4k + pages.view().len()) as usize } else { old_p.view().quota_4k }, ..old_p.view() })
            &&& new_p.view_ghost() == old_p.view_ghost()
            &&& new_p.view_rodata() == old_p.view_rodata()
            &&& new_p.is_init() == old_p.is_init()
            &&& new_p.locking_thread() == old_p.locking_thread()
            &&& new_p.control() == old_p.control()
            &&& new_p.view_lock() == old_p.view_lock()
            &&& new_p.being_killed() == old_p.being_killed()
            &&& new_p.killer_info() == old_p.killer_info()
            &&& final(krnl).prc_mp.view().spec_index(prc_ptr).is_init() == old(krnl).prc_mp.view().spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.view().spec_index(prc_ptr).addr() == old(krnl).prc_mp.view().spec_index(prc_ptr).addr()
        }),
        final(krnl).allc_4k_mp.perms_wf(),
        final(krnl).allc_4k_mp.unchanged_except(&old(krnl).allc_4k_mp, allc_ptr),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).wf(),
        ({
            let pre_allocator = old(krnl).allc_4k_mp.spec_index(allc_ptr);
            let post_allocator = final(krnl).allc_4k_mp.spec_index(allc_ptr);
            &&& post_allocator.quota.view() == (AllocatorQuota {
                value: if same { pre_allocator.quota.view().value } else { (pre_allocator.quota.view().value + pages.view().len()) as usize }, ..pre_allocator.quota.view() })
            &&& post_allocator.quota.is_init() == pre_allocator.quota.is_init()
            &&& post_allocator.quota.view_rodata() == pre_allocator.quota.view_rodata()
            &&& post_allocator.quota.view_ghost() == pre_allocator.quota.view_ghost()
            &&& post_allocator.quota.locking_thread() == pre_allocator.quota.locking_thread()
            &&& post_allocator.quota.being_killed() == pre_allocator.quota.being_killed()
            &&& post_allocator.cpu_caches == pre_allocator.cpu_caches
            &&& post_allocator.global_pool == pre_allocator.global_pool
            &&& post_allocator.owning_ctn == pre_allocator.owning_ctn
            &&& post_allocator.total_free_pgs == pre_allocator.total_free_pgs
        }),
{
    let same = krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn == ctn_ptr;
    if same {
        let killer_process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_perm));
        killer_process.quota_4k = killer_process.quota_4k + pages.len();
    } else {
        let quota = krnl.allc_4k_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
            Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(quota_lock_perm.tracked_borrow()));
        quota.value = quota.value + pages.len();
    }
    same
}

/// Release the write-held quota of the 4K allocator `allc_ptr` unless `same`, its write-held cache on `cpu_id`, and the
/// write-held `pages`, which are all the allocator and page locks held.
#[inline(always)]
fn wunlock_kill_retire_allocator_and_pages(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, pages: &ArrayVec<PageIndex, 5>, same: bool,
    Tracked(quota_lock_perm): Tracked<Option<LockPerm>>, Tracked(cache_lock_perm): Tracked<LockPerm>, Tracked(page_lock_perms): Tracked<Map<PageIndex, LockPerm>>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(lctx).allocator_quota_4k_lock_map().dom() == if same { Set::<RwLockPageAllocatorPtr>::empty() } else { set![allc_ptr] },
        quota_lock_perm is Some == !same,
        quota_lock_perm is Some ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        old(lctx).allocator_cache_4k_lock_map().dom() == set![(allc_ptr, cpu_id)],
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_lock_perm.state() is WriteLock,
        cache_lock_perm.thread_id() == old(lctx).thread_id(),
        cache_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        pages.wf(),
        0 < pages.view().len(),
        pages.view().no_duplicates(),
        forall|k: int| #![trigger pages.view()[k]] 0 <= k < pages.view().len() ==> index_valid(NUM_PAGES, pages.view()[k]),
        old(lctx).page_lock_map().dom() == pages.view().to_set(),
        page_lock_perms.dom() == pages.view().to_set(),
        forall|j: int| #![trigger pages.view()[j]] 0 <= j < pages.view().len() ==> {
            let p = pages.view()[j];
            &&& typed_lock_map_contains_mode(old(lctx).page_lock_map(), p, TypedLockMode::Write)
            &&& page_lock_perms.spec_index(p).state() is WriteLock
            &&& page_lock_perms.spec_index(p).thread_id() == old(lctx).thread_id()
            &&& page_lock_perms.spec_index(p).token() == old(krnl).pg_arr.spec_index(p).view().locking_thread()->Write_lock_id
        },
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).allc_4k_mp.dom() == old(krnl).allc_4k_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(a)]
            old(krnl).allc_4k_mp.dom().contains(a) ==> final(krnl).allc_4k_mp.spec_index(a).quota.view() == old(krnl).allc_4k_mp.spec_index(a).quota.view(),
{
    if !same {
        let tracked quota_perm = quota_lock_perm.tracked_unwrap();
        krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_perm));
    }
    krnl.wunlock_allocator_cache_4k(allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
    wunlock_kill_retire_pages(krnl, pages, Tracked(&mut *lctx), Tracked(page_lock_perms));
}

/// With the zombie target and its parent write-held in a released view, unlink the target from its parent, its ancestors'
/// subtrees, and its container, and remove it from the process map, returning its page permission.
pub(crate) fn kill_retire_unlink_process(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    Tracked(target_perm): Tracked<LockPerm>, Tracked(parent_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(krnl).prc_mp.dom().contains(target),
        old(krnl).prc_mp.spec_index(target).being_killed(),
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
        old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_ptr),
        parent_ptr != target,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        parent_perm.state() is WriteLock,
        parent_perm.thread_id() == old(lctx).thread_id(),
        parent_perm.token() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
    ensures
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Process(target)),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, ..*old(krnl) }),
        process_objects_wf(final(krnl).prc_mp),
        container_objects_wf(final(krnl).ctn_mp),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom().remove(target),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)] final(krnl).prc_mp.dom().contains(p) ==> {
            let old_p = old(krnl).prc_mp.spec_index(p);
            let new_p = final(krnl).prc_mp.spec_index(p);
            &&& new_p.view() == if p == parent_ptr { Process { children: new_p.view().children, ..old_p.view() } } else { old_p.view() }
            &&& new_p.view_ghost().subtree_set.view() == if old(krnl).prc_mp.spec_index(target).view().uppertree_seq.view().contains(p) {
                old_p.view_ghost().subtree_set.view().remove(target) } else { old_p.view_ghost().subtree_set.view() }
            &&& new_p.view().uppertree_seq == old_p.view().uppertree_seq
            &&& new_p.view_rodata() == old_p.view_rodata()
            &&& new_p.locking_thread() == old_p.locking_thread()
            &&& new_p.control() == old_p.control()
            &&& new_p.view_lock() == old_p.view_lock()
            &&& new_p.is_init() == old_p.is_init()
            &&& new_p.being_killed() == old_p.being_killed()
            &&& new_p.killer_info() == old_p.killer_info()
            &&& final(krnl).prc_mp.view().spec_index(p).is_init() == old(krnl).prc_mp.view().spec_index(p).is_init()
            &&& final(krnl).prc_mp.view().spec_index(p).addr() == old(krnl).prc_mp.view().spec_index(p).addr()
        },
        ({
            let node_addr = old(krnl).prc_mp.spec_index(target).view().parent_linkedlist_node.addr();
            let old_children = old(krnl).prc_mp.spec_index(parent_ptr).view().children;
            let new_children = final(krnl).prc_mp.spec_index(parent_ptr).view().children;
            &&& old_children.map().dom().contains(node_addr)
            &&& old_children.map().spec_index(node_addr) == target
            &&& old(krnl).prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr)
            &&& new_children.view() == old_children.view().remove_value(target)
            &&& new_children.map() == old_children.map().remove(node_addr)
            &&& new_children.dom() == old_children.dom().remove(node_addr)
        }),
        final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        final(krnl).ctn_mp.unchanged_except(&old(krnl).ctn_mp, ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost {
            owned_prcs: Ghost(old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().remove(target)), ..old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        final(krnl).ctn_mp.spec_index(ctn_ptr).is_init() == old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
        ret.view().is_init(),
        ret.view().addr() == target,
{
    proof {
        let root = krnl.ctn_mp.spec_index(ctn_ptr).view().root_prc;
        let tree = krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
        process_objects_wf_at(krnl.prc_mp, target); process_objects_wf_implies_parent_node_addr(krnl.prc_mp, target); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target); container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        assert(process_tree_wf(root, tree, krnl.prc_mp)) by { container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, ctn_ptr); };
        assert(root != target && tree.contains(root)) by { process_root_wf_at(root, tree, krnl.prc_mp, target); process_children_parent_wf_parent_at(root, tree, krnl.prc_mp, target); process_children_parent_wf_at(root, tree, krnl.prc_mp, parent_ptr, target); };
        assert(krnl.prc_mp.spec_index(target).view().uppertree_seq.view().to_set().subset_of(krnl.prc_mp.dom()) && krnl.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr)) by {
            krnl.prc_mp.spec_index(target).view().uppertree_seq.view().to_set_ensures(); process_uppertree_seq_wf_implies_ancestors_in_dom(root, tree, krnl.prc_mp, target);
            container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, ctn_ptr, target); process_root_wf_at(root, tree, krnl.prc_mp, target); process_uppertree_seq_parent_wf_at(root, tree, krnl.prc_mp, target);
        };
        assert(krnl.prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(krnl.prc_mp.spec_index(target).view().parent_linkedlist_node.addr())
            && krnl.prc_mp.spec_index(parent_ptr).view().children.map().spec_index(krnl.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()) == target) by { process_linkedlist_wf_at(root, tree, krnl.prc_mp, target); };
    }
    let ghost uppers = krnl.prc_mp.spec_index(target).view().uppertree_seq.view();
    let Tracked(node_perm) = process_map_unlink_child(&mut krnl.prc_mp, parent_ptr, target, Ghost(uppers), Tracked(&*lctx), Tracked(parent_perm), Tracked(&target_perm));
    proof { container_map_remove_owned_process(&mut krnl.ctn_mp, ctn_ptr, target, lctx.container_lock_map(), lctx.thread_id()); }
    krnl.remove_process_and_reclaim_4k_page_perm(target, Tracked(node_perm), Tracked(target_perm), Tracked(&mut *lctx))
}

/// Remove the write-held page table `pagetable` and IOMMU table `iommu_table`, which hold only their root tables, from their
/// maps, returning the permissions of each table's object and root table pages.
pub(crate) fn kill_retire_remove_tables(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>,
    Tracked(pt_lock_perm): Tracked<LockPerm>, Tracked(it_lock_perm): Tracked<Option<LockPerm>>,
) -> (ret: Tracked<Map<PageIndex, PagePerm4k>>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        pagetable_objects_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_lower_backup_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        iommu_table_objects_wf(old(krnl).it_mp),
        old(krnl).pt_mp.dom().contains(pagetable),
        page_ptr_valid(pagetable),
        page_ptr_valid(old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).page_closure() =~= set![old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pt_lock_perm.state() is WriteLock,
        pt_lock_perm.thread_id() == old(lctx).thread_id(),
        pt_lock_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        it_lock_perm is Some == iommu_table is Some,
        iommu_table is Some ==> {
            let it = old(krnl).it_mp.spec_index(iommu_table->Some_0);
            &&& old(krnl).it_mp.dom().contains(iommu_table->Some_0)
            &&& page_ptr_valid(iommu_table->Some_0)
            &&& page_ptr_valid(it.view().cr3)
            &&& it.view().page_closure() =~= set![it.view().cr3]
            &&& iommu_page_unreferenced_by_iommu_caches(old(krnl).iommu_tlb, it.view().cr3)
            &&& forall|b: usize, d: usize, f: usize| #![trigger old(krnl).irt.view().spec_index_iommu_root(b, d, f)]
                pci_bdf_valid(b, d, f) ==> old(krnl).irt.view().spec_index_iommu_root(b, d, f) != Some(it.view().cr3)
            &&& typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table->Some_0, TypedLockMode::Write)
            &&& it_lock_perm->Some_0.state() is WriteLock
            &&& it_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& it_lock_perm->Some_0.token() == it.locking_thread()->Write_lock_id
        },
    ensures
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map().remove(pagetable),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == match iommu_table { Some(it) => old(lctx).iommu_table_lock_map().remove(it), None => old(lctx).iommu_table_lock_map() },
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, it_mp: final(krnl).it_mp, ..*old(krnl) }),
        pagetable_objects_wf(final(krnl).pt_mp),
        pagetable_lower_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        pagetable_lower_backup_wf(final(krnl).pt_mp, final(krnl).pt_lower.view()),
        final(krnl).pt_lower.view() == old(krnl).pt_lower.view().remove(pagetable),
        iommu_table_objects_wf(final(krnl).it_mp),
        final(krnl).pt_mp.dom() =~= old(krnl).pt_mp.dom().remove(pagetable),
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(t)] final(krnl).pt_mp.dom().contains(t) ==> final(krnl).pt_mp.spec_index(t) == old(krnl).pt_mp.spec_index(t),
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.lock_id_by_key(t)] final(krnl).pt_mp.dom().contains(t) ==> final(krnl).pt_mp.lock_id_by_key(t) == old(krnl).pt_mp.lock_id_by_key(t),
        final(krnl).it_mp.dom() =~= match iommu_table { Some(it) => old(krnl).it_mp.dom().remove(it), None => old(krnl).it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).it_mp.spec_index(t)] final(krnl).it_mp.dom().contains(t) ==> final(krnl).it_mp.spec_index(t) == old(krnl).it_mp.spec_index(t),
        forall|t: RwLockPageTableRoot| #![trigger final(krnl).it_mp.lock_id_by_key(t)] final(krnl).it_mp.dom().contains(t) ==> final(krnl).it_mp.lock_id_by_key(t) == old(krnl).it_mp.lock_id_by_key(t),
        ret.view().dom().contains(page_ptr2page_index(pagetable)),
        ret.view().dom().contains(page_ptr2page_index(old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3)),
        iommu_table is Some ==> ret.view().dom().contains(page_ptr2page_index(iommu_table->Some_0)) && ret.view().dom().contains(page_ptr2page_index(old(krnl).it_mp.spec_index(iommu_table->Some_0).view().cr3)),
        forall|i: PageIndex| #![trigger ret.view().dom().contains(i)] ret.view().dom().contains(i) ==> ret.view()[i].is_init() && ret.view()[i].addr() == page_index2page_ptr(i),
{
    let ghost entry = *krnl;
    proof { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable); page_ptr_roundtrip(); }
    let (Tracked(pt_object_perm), Tracked(pt_root_perm)) = krnl.remove_pagetable_and_reclaim_4k_page_perms(pagetable, Tracked(pt_lock_perm), Tracked(&mut *lctx));
    let tracked mut page_perms: Map<PageIndex, PagePerm4k> = Map::tracked_empty();
    proof {
        page_perms.tracked_insert(page_ptr2page_index(pagetable), pt_object_perm);
        page_perms.tracked_insert(page_ptr2page_index(entry.pt_mp.spec_index(pagetable).view().higher.cr3), pt_root_perm);
    }
    if let Some(it) = iommu_table {
        proof { iommu_table_objects_wf_implies_map_perms_wf(krnl.it_mp); iommu_table_objects_wf_at(krnl.it_mp, it); }
        let tracked it_perm = it_lock_perm.tracked_unwrap();
        let (Tracked(it_object_perm), Tracked(it_root_perm)) = krnl.remove_iommu_table_and_reclaim_4k_page_perms(it, Tracked(it_perm), Tracked(&mut *lctx));
        proof {
            page_perms.tracked_insert(page_ptr2page_index(it), it_object_perm);
            page_perms.tracked_insert(page_ptr2page_index(entry.it_mp.spec_index(it).view().cr3), it_root_perm);
        }
    }
    Tracked(page_perms)
}
} // verus!
