use vstd::prelude::*;
use super::syscall_kill_process_refund_quota::kill_refund_direct_quota;
use crate::*;
use super::syscall_kill_process_spec::*;
use super::syscall_kill_process_trace::*;
use super::syscall_kill_process_walk_spec::KillScope;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_walk_spec::kill_scope_progress;
use super::syscall_kill_process_reclaim_scoped::kill_reclaim_unmapped_iommu_4k_page_scoped;
use super::syscall_kill_process_reclaim_nonempty_scoped::kill_reclaim_nonempty_leaves_scoped;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_reclaim_spec::*;
pub(crate) use super::syscall_kill_process_reclaim_zombify::*;
#[cfg(feature = "split-crates")]
use veriflat_map_4k::map_4k::hide_user_l4_entries::hide_user_l4_entries;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::map_4k::hide_user_l4_entries::hide_user_l4_entries;
#[cfg(feature = "split-crates")]
use veriflat_map_4k::map_4k::reclaim_nonempty_leaves::reclaim_nonempty_leaves;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::map_4k::reclaim_nonempty_leaves::reclaim_nonempty_leaves;
#[cfg(feature = "split-crates")]
use veriflat_alloc_page::free_2m_page::refund_unmap_2m_quota;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::free_2m_page::refund_unmap_2m_quota;
#[cfg(feature = "split-crates")]
use veriflat_alloc_page::free_1g_page::refund_unmap_1g_quota;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::free_1g_page::refund_unmap_1g_quota;

#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_alloc_page::free_4k_page::refund_unmap_4k_quota_trace::refund_unmap_4k_steps_from_k;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::free_4k_page::refund_unmap_4k_quota_trace::refund_unmap_4k_steps_from_k;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_alloc_page::free_2m_page::refund_unmap_2m_quota_trace::refund_unmap_2m_steps_from_k;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::free_2m_page::refund_unmap_2m_quota_trace::refund_unmap_2m_steps_from_k;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_alloc_page::free_1g_page::refund_unmap_1g_quota_trace::refund_unmap_1g_steps_from_k;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::free_1g_page::refund_unmap_1g_quota_trace::refund_unmap_1g_steps_from_k;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::{kill_container_page_move_count, kill_container_own_count, kill_container_other_count};

verus! {
/// Hide every user L4 entry of the target's write-locked page table, which lists every cpu stale, each root in its own
/// step; the lower half, the window locks, and every non-empty entry under the roots stay.
pub(crate) fn kill_reclaim_hide_roots(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Ghost(entry_pt): Ghost<WholePageTable>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: false }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, None),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower == entry_pt.lower,
        old(krnl).pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..entry_pt.higher }),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        entry_pt.kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        entry_pt.lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        entry_pt.lower.all_windows_unlocked(),
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(steps).view().len() <= old(steps).view().len() + 512 - KERNEL_MEM_END_L4INDEX,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: false }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, None),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        forall|l4i: L4Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.l2_tables == entry_pt.lower.l2_tables,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
{
    proof { assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
    let ghost hide_before = steps.view();
    let ghost hide_k = *krnl;
    let ghost hide_lctx = *lctx;
    let Ghost(hidden) = hide_user_l4_entries(krnl, pagetable, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(pagetable_perm));
    proof {
        hidden_root_steps_implies_kill_trace(steps.view(), hide_before, start, pre, cpu_id, ctx, hide_k, hide_lctx, prc_ptr, thrd_ptr, target, scope, pagetable, iommu_table, hidden,
            hidden.len() as int);
        reveal(kernel_steps_prefix_unchanged);
    }
}

/// Flush the target's PCID from every cpu that publishes it and drop each cpu from the stale-CPU record of the target's
/// page table, then record the flush.
pub(crate) fn kill_reclaim_flush(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Ghost(entry_pt): Ghost<WholePageTable>,
    cr3: PageTableRoot, pcid: Pcid, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: false }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, None),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view_rodata().view().cr3 == cr3,
        old(krnl).prc_mp.spec_index(target).view_rodata().view().pcid == pcid,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_tables == entry_pt.lower.l2_tables,
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(steps).view().len() <= old(steps).view().len() + NUM_CPUS + 1,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, None),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        forall|l4i: L4Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.l2_tables == entry_pt.lower.l2_tables,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
{
    proof {
        pagetable_objects_wf_at(krnl.pt_mp, pagetable); process_objects_wf_at(krnl.prc_mp, target);
        assert({
            &&& krnl.pt_mp.spec_index(pagetable).view().higher.cr3 == cr3
            &&& krnl.pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid)
            &&& krnl.pt_mp.spec_index(pagetable).view().higher.prc_ptr == target
            &&& page_ptr_valid(cr3)
            &&& pcid_valid(pcid)
            &&& pcid != KERNEL_DEFAULT_PCID
        }) by {
            process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target); process_pcid_counter_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp, target);
            krnl.pt_mp.spec_index(pagetable).view().higher.table_pages_wf_cr3_at();
        };
    }
    let mut c: usize = 0;
    proof { held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx); }
    while c < NUM_CPUS
        invariant
            krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> krnl.ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
                &&& krnl.ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
            },
            krnl.inv(),
            forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
                old(lctx).process_lock_map().dom().contains(p) ==> krnl.prc_mp.dom().contains(p)
                    && krnl.prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
            lctx.process_lock_map() == old(lctx).process_lock_map(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.lock_phase() is Acquire,
            steps.snapshot_k() == *krnl,
            0 <= start <= old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            scope is Container ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            kill_reclaim_state(*krnl, *lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: false }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
                iommu_table, *pagetable_perm, None),
            target == chain[chain.len() - 1],
            krnl.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            krnl.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: krnl.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..old(krnl).pt_mp.spec_index(pagetable).view().higher }),
            krnl.pt_mp.spec_index(pagetable).view().lower_backup == old(krnl).pt_mp.spec_index(pagetable).view().lower_backup,
            krnl.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(c, NUM_CPUS),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower,
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
            c <= NUM_CPUS,
            steps.view().len() <= old(steps).view().len() + c,
            krnl.pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
            krnl.pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
            page_ptr_valid(cr3),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            krnl.prc_mp.spec_index(target).view_rodata().view().pcid == pcid,
        decreases NUM_CPUS - c,
    {
        let ghost iter_k = *krnl;
        let ghost iter_lctx = *lctx;
        let ghost iter_before = steps.view();
        proof { assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
        let flushed = kill_reclaim_flush_cpu_tlb(krnl, Tracked(&mut *lctx), c, cpu_id, pagetable, cr3, pcid, Tracked(cpu_perm), Tracked(pagetable_perm));
        proof {
            let tlb_k = *krnl;
            kill_tlb_flush_step_from_k(&iter_k, &tlb_k, c, pcid, flushed, target);
            if cpu_tlb_to_u(tlb_k) == cpu_tlb_to_u(iter_k) { krnl.kernel_step_boundary_user_view_unchanged(&mut *lctx, &mut *steps); }
            else { krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps); }
            kill_step_pre_from_k(&iter_k, &iter_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: false }, scope);
            kill_reclaim_pre_from_k(&iter_k, &iter_lctx, cpu_id, thrd_ptr, target, KillStage::Reclaim { flushed: false }, pagetable, iommu_table); kill_table_unmapped_pre_from_k(&iter_k, target);
            kill_trace_push_tlb_flush(&*steps, iter_before, start, pre, kernel_k_to_kernel_u(iter_k), kernel_k_to_kernel_u(tlb_k), cpu_id, ctx, pcid);
        }
        c = c + 1;
    }
    assert(Set::range(c, NUM_CPUS) =~= Set::<CpuId>::empty());
    let ghost flushed_k = *krnl;
    let ghost flushed_lctx = *lctx;
    let ghost flushed_before = steps.view();
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, target, KillStage::Reclaim { flushed: true })), Tracked(&*lctx), Tracked(thread_perm));
    proof {
        let flushed_pre = kernel_k_to_kernel_u(flushed_k);
        let flushed_post = kernel_k_to_kernel_u(*krnl);
        kill_step_pre_from_k(&flushed_k, &flushed_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: false }, scope);
        kill_reclaim_pre_from_k(&flushed_k, &flushed_lctx, cpu_id, thrd_ptr, target, KillStage::Reclaim { flushed: false }, pagetable, iommu_table); kill_table_unmapped_pre_from_k(&flushed_k, target);
        kernel_thread_syscall_progress_changed_implies_u_step(&flushed_k, &*krnl, thrd_ptr);
        kill_record_flush_step_from_u(flushed_pre, flushed_post, cpu_id, thrd_ptr, target, scope);
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kill_trace_push(&*steps, flushed_before, start, pre, flushed_pre, flushed_post, cpu_id, ctx);
        pagetable_objects_wf_at(krnl.pt_mp, pagetable);
    }
}

/// Flush `pcid` on cpu `c` under its needflush lock and drop `c` from the stale-CPU record of the write-held page table
/// `pagetable` with `cr3` and `pcid`; returns whether the hardware cr3/pcid word of `c` names the table. What `c` may
/// cache after a flush is stated in the state before the record drop, whose tables differ only in that record. A flushed
/// cpu is inside a kernel step or runs the table's process.
pub(crate) fn kill_reclaim_flush_cpu_tlb(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, c: usize, cpu_id: CpuId, pagetable: RwLockPageTableRoot, cr3: PageTableRoot, pcid: Pcid,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(pagetable_perm): Tracked<&LockPerm>,
) -> (flushed: bool)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        c < NUM_CPUS,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held)] old(lctx).cpu_lock_map().dom().contains(held) ==> !(old(krnl).cpu_arr.spec_index(held).view().view().view().state is Off),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_perm.state() is WriteLock,
        cpu_perm.thread_id() == old(lctx).thread_id(),
        cpu_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).pt_mp.dom().contains(pagetable),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pagetable_perm.state() is WriteLock,
        pagetable_perm.thread_id() == old(lctx).thread_id(),
        pagetable_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(c, NUM_CPUS),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_tlb: final(krnl).cpu_tlb, pcid_needflush: final(krnl).pcid_needflush, pt_mp: final(krnl).pt_mp, cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
        final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view(),
        forall|cpu: CpuId| #![trigger final(krnl).cpu_arr.spec_index(cpu)] index_valid(NUM_CPUS, cpu) ==> final(krnl).cpu_arr.spec_index(cpu).value.locking_thread() == old(krnl).cpu_arr.spec_index(cpu).value.locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).pt_mp.dom() == old(krnl).pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(pt)] old(krnl).pt_mp.dom().contains(pt) ==> {
            &&& final(krnl).pt_mp.spec_index(pt).view().higher == (PageTableHigher { table_stale_cpus: final(krnl).pt_mp.spec_index(pt).view().higher.table_stale_cpus, ..old(krnl).pt_mp.spec_index(pt).view().higher })
            &&& final(krnl).pt_mp.spec_index(pt).view().lower_backup == old(krnl).pt_mp.spec_index(pt).view().lower_backup
            &&& final(krnl).pt_mp.spec_index(pt).locking_thread() == old(krnl).pt_mp.spec_index(pt).locking_thread()
            &&& final(krnl).pt_mp.spec_index(pt).being_killed() == old(krnl).pt_mp.spec_index(pt).being_killed()
            &&& final(krnl).pt_mp.lock_id_by_key(pt) == old(krnl).pt_mp.lock_id_by_key(pt)
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pt).mapping_4k() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pt).mapping_2m() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pt).mapping_1g() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pt).mapping_1g()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pt).lower.pt_window_locks
        },
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range((c + 1) as usize, NUM_CPUS),
        kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &KernelK { pcid_needflush: old(krnl).pcid_needflush, ..*final(krnl) }),
        pcid_needflush_bits_unchanged_except(final(krnl).pcid_needflush, old(krnl).pcid_needflush, c, pcid),
        final(krnl).pcid_needflush.spec_index(c, pcid).view().needflush == !flushed,
        kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
        final(krnl).cpu_tlb.view() == if flushed { old(krnl).cpu_tlb.view().insert((c, pcid), final(krnl).cpu_tlb.spec_index((c, pcid))) } else { old(krnl).cpu_tlb.view() },
        (KernelK { pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, ..*final(krnl) }).inv(),
        flushed ==> cpu_tlb_subset_of_cacheable(KernelK { pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, ..*final(krnl) }, c, pcid, final(krnl).cpu_tlb.spec_index((c, pcid)),
            final(krnl).cpu_tlb.structure_cache((c, pcid))),
        flushed ==> old(krnl).cpu_op.view().view()[c as int] is InStep
            || old(krnl).cpu_arr.spec_index(c).value.view().view().current_prc == Some(old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr),
{
    hide(typed_lock_maps_aligned);
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    let Tracked(needflush_perm) = krnl.wlock_pcid_needflush(c, pcid, Tracked(&mut *lctx));
    let hw_cr3_pcid = mark_pcid_needflush_and_load(krnl, c, pcid, Tracked(&mut *lctx), Tracked(&needflush_perm));
    let flushed = hw_cr3_pcid.0 == cr3 && hw_cr3_pcid.1 == pcid;
    assert(flushed ==> old(krnl).cpu_op.view().view()[c as int] is InStep
        || old(krnl).cpu_arr.spec_index(c).value.view().view().current_prc == Some(old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr)) by {
        let cpu = old(krnl).cpu_arr.spec_index(c).value.view().view();
        cpu_hw_cr3_pcid_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), c);
        cpu_array_wf_at(old(krnl).cpu_arr, old(krnl).dflt_pt.view(), c); process_cpu_wf_at(old(krnl).prc_mp, old(krnl).cpu_arr, c);
        if flushed && cpu.current_cr3 == cr3 && cpu.current_pcid == pcid {
            let pt = old(krnl).prc_mp.spec_index(cpu.current_prc->Some_0).view().pt_ptr;
            process_pagetable_wf_process_at(old(krnl).prc_mp, old(krnl).pt_mp, cpu.current_prc->Some_0);
            pagetable_objects_wf_at(old(krnl).pt_mp, pt); pagetable_objects_wf_at(old(krnl).pt_mp, pagetable);
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pt).higher.wf_l4_cr3_at(); whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).higher.wf_l4_cr3_at();
            pagetable_pages_wf_closure_page_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(krnl).pg_arr, pt, cpu.current_cr3);
            pagetable_pages_wf_closure_page_at(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(krnl).pg_arr, pagetable, cr3);
        }
    };
    if flushed {
        if c == cpu_id {
            flush_local_pcid_and_clear(krnl, c, pcid, cr3, Tracked(&*lctx), Tracked(&needflush_perm), Tracked(cpu_perm));
        } else {
            flush_remote_pcid_and_clear(krnl, c, pcid, Tracked(&*lctx), Tracked(&needflush_perm));
        }
    }
    let ghost flush_k = *krnl;
    assert({
        let dirty_entry = krnl.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(pcid);
        let exempt = krnl.pcid_needflush.spec_index(c, pcid).view().needflush && krnl.cpu_arr.spec_index(c).view().view().view().current_pcid != pcid;
        let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
        &&& krnl.cpu_tlb.spec_index((c, pcid)).is_empty() || exempt || (dirty_entry is Some && dirty_entry.unwrap().pt_ptr != pagetable)
            || single_tlb_subset_of_present_pagetable(krnl.cpu_tlb.spec_index((c, pcid)), table)
        &&& krnl.cpu_tlb.structure_cache((c, pcid)).is_empty() || exempt || (dirty_entry is Some && dirty_entry.unwrap().pt_ptr != pagetable)
            || single_structure_cache_subset_of_present_pagetable(krnl.cpu_tlb.structure_cache((c, pcid)), table)
    }) by {
        cpu_current_pcid_pagetable_match_at(krnl.cpu_arr, krnl.dflt_pt.view(), krnl.prc_mp, krnl.pt_mp, c, pcid, pagetable);
        cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), c); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, c);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, krnl.cpu_arr.spec_index(c).view().view().view().current_prc.unwrap());
    };
    krnl.wunlock_pcid_needflush(c, pcid, Tracked(&mut *lctx), Tracked(needflush_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &KernelK { pcid_needflush: old(krnl).pcid_needflush, ..*krnl })) by {
            broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
        };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    assert(Set::range(c, NUM_CPUS).remove(c) =~= Set::range((c + 1) as usize, NUM_CPUS));
    krnl.replace_table_stale_cpus(pagetable, Ghost(TableStaleUpdate::RemoveCpu { cpu_id: c }), Tracked(&*lctx), Tracked(pagetable_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &KernelK { pcid_needflush: old(krnl).pcid_needflush, ..*krnl })) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
        };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        let cpu = flush_k.cpu_arr.spec_index(c).view().view().view();
        if cpu.current_pcid == pcid && cpu.current_pt is Some {
            assert(flush_k.pt_mp.dom().contains(cpu.current_pt->Some_0)) by {
                cpu_array_wf_at(flush_k.cpu_arr, flush_k.dflt_pt.view(), c); process_cpu_wf_at(flush_k.prc_mp, flush_k.cpu_arr, c);
                process_pagetable_wf_process_at(flush_k.prc_mp, flush_k.pt_mp, cpu.current_prc.unwrap());
            };
        }
    }
    flushed
}

/// Finish the 2M and 1G pending refunds after the 4K Reclaim refund.
#[inline(always)]
fn kill_reclaim_nonempty_refund_large_tail(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&Option<LockPerm>>,
    indirect_2m: &mut [usize; MAX_CONTAINER_TREE_DEPTH], direct_2m: &mut usize,
    indirect_1g: &mut [usize; MAX_CONTAINER_TREE_DEPTH], direct_1g: &mut usize, Ghost(entry_thread): Ghost<Thread>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        scope is Subtree,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        target == chain[chain.len() - 1],
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        entry_thread.free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            direct_free_quota_pending_2m: old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m,
            indirect_free_quota_pending_2m: old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m,
            direct_free_quota_pending_1g: old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g,
            indirect_free_quota_pending_1g: old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g, ..entry_thread }),
        *old(direct_2m) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view(),
        forall|d: int| #![trigger old(indirect_2m)[d]] 0 <= d < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> old(indirect_2m)[d] == old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m.view().spec_index(d),
        *old(direct_1g) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        forall|d: int| #![trigger old(indirect_1g)[d]] 0 <= d < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> old(indirect_1g)[d] == old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g.view().spec_index(d),
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx)
            ==> kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx) ==> {
            &&& kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            &&& kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
                == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
        },
        final(steps).view().len() <= old(steps).view().len() + 2 * (MAX_CONTAINER_TREE_DEPTH + 1),
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable),
        iommu_perm is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
{
    let ghost incoming_steps = steps.view();
    assert(krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == entry_thread.owning_ctn
        && krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == entry_thread.owning_ctn) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); };
    if *direct_2m > 0 {
        let amount = *direct_2m;
        let ghost direct_k = *krnl;
        let ghost direct_lctx = *lctx;
        kill_refund_direct_quota(krnl, prc_ptr, thrd_ptr, PageSize::SZ2m, direct_2m, Tracked(&mut *lctx), Tracked(process_perm), Tracked(thread_perm));
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            let before = steps.view();
            let post_u = kernel_k_to_kernel_u(*krnl);
            kernel_process_quota_raised_and_thread_pending_cleared_implies_u_process_quota_increased(&direct_k, &*krnl, prc_ptr, thrd_ptr, PageSize::SZ2m, amount);
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kill_trace_from_direct_refund(&*steps, before, start, pre, post_u, &direct_k, &direct_lctx, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope, PageSize::SZ2m);
        }
    }
    let ghost refund_2m_k = *krnl;
    let ghost refund_2m_lctx = *lctx;
    let ghost refund_2m_before = steps.view();
    proof {
        kill_step_pre_from_k(&refund_2m_k, &refund_2m_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope);
        kill_refund_pre_from_k(&refund_2m_k, target, entry_thread.owning_ctn); kill_refund_pre_from_k(&refund_2m_k, prc_ptr, entry_thread.owning_ctn);
    }
    let Ghost(refund_states) = refund_unmap_2m_quota(krnl, thrd_ptr, indirect_2m, direct_2m, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_perm));
    let ghost (refunds, posts) = refund_states;
    proof {
        assert(kill_partial_trace(incoming_steps.subrange(start, incoming_steps.len() as int), pre, cpu_id, ctx)
            ==> kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx)
                && kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(incoming_steps.subrange(start, incoming_steps.len() as int), cpu_id)
                && kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                    == kill_container_page_move_count(incoming_steps.subrange(start, incoming_steps.len() as int), cpu_id)) by {
            refund_unmap_2m_steps_from_k(steps.view(), refund_2m_before.len() as int, refunds, posts, &refund_2m_k, &refund_2m_lctx, thrd_ptr, refunds.len() as int);
            kill_trace_from_refund(&*steps, refund_2m_before, start, pre, refund_2m_k, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true },
                entry_thread.owning_ctn, scope);
        };
    }
    kill_reclaim_nonempty_refund_1g_tail(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm), indirect_1g, direct_1g,
        Ghost(Thread { direct_free_quota_pending_1g: entry_thread.direct_free_quota_pending_1g, indirect_free_quota_pending_1g: entry_thread.indirect_free_quota_pending_1g,
            ..krnl.thrd_mp.spec_index(thrd_ptr).view() }), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
}

/// Finish the 1G pending refunds after the 4K and 2M Reclaim refunds.
#[inline(always)]
fn kill_reclaim_nonempty_refund_1g_tail(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&Option<LockPerm>>,
    indirect_1g: &mut [usize; MAX_CONTAINER_TREE_DEPTH], direct_1g: &mut usize, Ghost(entry_thread): Ghost<Thread>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
    Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        scope is Subtree,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        target == chain[chain.len() - 1],
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        entry_thread.free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            direct_free_quota_pending_1g: old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g,
            indirect_free_quota_pending_1g: old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g, ..entry_thread }),
        *old(direct_1g) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        forall|d: int| #![trigger old(indirect_1g)[d]] 0 <= d < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> old(indirect_1g)[d] == old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g.view().spec_index(d),
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx)
            ==> kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx) ==> {
            &&& kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            &&& kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
                == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
        },
        final(steps).view().len() <= old(steps).view().len() + MAX_CONTAINER_TREE_DEPTH + 1,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable),
        iommu_perm is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
{
    let ghost incoming_steps = steps.view();
    assert(krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == entry_thread.owning_ctn
        && krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == entry_thread.owning_ctn) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); };
    if *direct_1g > 0 {
        let amount = *direct_1g;
        let ghost direct_k = *krnl;
        let ghost direct_lctx = *lctx;
        kill_refund_direct_quota(krnl, prc_ptr, thrd_ptr, PageSize::SZ1g, direct_1g, Tracked(&mut *lctx), Tracked(process_perm), Tracked(thread_perm));
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            let before = steps.view();
            let post_u = kernel_k_to_kernel_u(*krnl);
            kernel_process_quota_raised_and_thread_pending_cleared_implies_u_process_quota_increased(&direct_k, &*krnl, prc_ptr, thrd_ptr, PageSize::SZ1g, amount);
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kill_trace_from_direct_refund(&*steps, before, start, pre, post_u, &direct_k, &direct_lctx, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope, PageSize::SZ1g);
        }
    }
    let ghost refund_1g_k = *krnl;
    let ghost refund_1g_lctx = *lctx;
    let ghost refund_1g_before = steps.view();
    proof {
        kill_step_pre_from_k(&refund_1g_k, &refund_1g_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope);
        kill_refund_pre_from_k(&refund_1g_k, target, entry_thread.owning_ctn); kill_refund_pre_from_k(&refund_1g_k, prc_ptr, entry_thread.owning_ctn);
    }
    let Ghost(refund_states) = refund_unmap_1g_quota(krnl, thrd_ptr, indirect_1g, direct_1g, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_perm));
    let ghost (refunds, posts) = refund_states;
    proof {
        assert(kill_partial_trace(incoming_steps.subrange(start, incoming_steps.len() as int), pre, cpu_id, ctx)
            ==> kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx)
                && kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(incoming_steps.subrange(start, incoming_steps.len() as int), cpu_id)
                && kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                    == kill_container_page_move_count(incoming_steps.subrange(start, incoming_steps.len() as int), cpu_id)) by {
            refund_unmap_1g_steps_from_k(steps.view(), refund_1g_before.len() as int, refunds, posts, &refund_1g_k, &refund_1g_lctx, thrd_ptr, refunds.len() as int);
            kill_trace_from_refund(&*steps, refund_1g_before, start, pre, refund_1g_k, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true },
                entry_thread.owning_ctn, scope);
        };
    }
}

/// Reclaim every nonempty leaf of the hidden page table. Process kills accumulate pending refunds:
/// pages of the killer's container credit the killer's process, and foreign pages credit their owners' allocators.
/// Container kills refund each page in its own step. PCI functions are detached; the held IOMMU table is unchanged.
pub(crate) fn kill_reclaim_nonempty_leaves(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&Option<LockPerm>>,
    Ghost(entry_pt): Ghost<WholePageTable>, same: bool, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        same == (scope is Subtree),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        forall|l4i: L4Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_tables == entry_pt.lower.l2_tables,
        entry_pt.lower.hidden_l1_tables_in_locked_windows(),
        entry_pt.lower.all_windows_unlocked(),
        entry_pt.kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Subtree ==> final(steps).view().len() <= old(steps).view().len() + 3 * (MAX_CONTAINER_TREE_DEPTH + 1),
        scope is Container ==> final(steps).view().len() <= old(steps).view().len() + 68_719_214_591,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        iommu_perm is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        forall|l4i: L4Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i) is None,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
{
    if same {
        kill_reclaim_nonempty_leaves_same(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm), Ghost(entry_pt), Ghost(start),
            Ghost(pre), Ghost(scope), Ghost(ctx));
    } else {
        kill_reclaim_nonempty_leaves_scoped(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm), Ghost(entry_pt), same, Ghost(start),
            Ghost(pre), Ghost(scope), Ghost(ctx));
    }
}

/// `kill_reclaim_nonempty_leaves` for a process kill: reclaim every nonempty leaf of the hidden page table, accumulating
/// the pending refunds, then refund them to the killer's process and the owners' allocators.
#[inline(always)]
fn kill_reclaim_nonempty_leaves_same(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&Option<LockPerm>>,
    Ghost(entry_pt): Ghost<WholePageTable>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        scope is Subtree,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        forall|l4i: L4Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_tables == entry_pt.lower.l2_tables,
        entry_pt.lower.hidden_l1_tables_in_locked_windows(),
        entry_pt.lower.all_windows_unlocked(),
        entry_pt.kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Subtree ==> final(steps).view().len() <= old(steps).view().len() + 3 * (MAX_CONTAINER_TREE_DEPTH + 1),
        scope is Container ==> final(steps).view().len() <= old(steps).view().len() + 68_719_214_591,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        iommu_perm is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        forall|l4i: L4Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i) is None,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view(),
{
    let ghost entry_thread = krnl.thrd_mp.spec_index(thrd_ptr).view();
    proof {
        pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        assert(!thread_is_dangling(krnl.thrd_mp.spec_index(thrd_ptr)) && krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: cpu_id })) by { thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); };
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        assert(krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == entry_thread.owning_ctn) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); };
        assert(entry_thread.ctn_depth <= MAX_CONTAINER_TREE_DEPTH) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); container_objects_wf_at(krnl.ctn_mp, entry_thread.owning_ctn); };
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target);
    }
    let mut indirect = [0usize; MAX_CONTAINER_TREE_DEPTH];
    let mut direct = 0usize;
    let mut indirect_2m = [0usize; MAX_CONTAINER_TREE_DEPTH];
    let mut direct_2m = 0usize;
    let mut indirect_1g = [0usize; MAX_CONTAINER_TREE_DEPTH];
    let mut direct_1g = 0usize;
    reclaim_nonempty_leaves(krnl, pagetable, thrd_ptr, cpu_id, &mut indirect, &mut direct, &mut indirect_2m, &mut direct_2m, &mut indirect_1g, &mut direct_1g, Tracked(&mut *lctx),
        Tracked(&mut *steps), Tracked(pagetable_perm), Tracked(thread_perm));
    let ghost reclaimed_k = *krnl;
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if direct > 0 {
        let amount = direct;
        let ghost direct_k = *krnl;
        let ghost direct_lctx = *lctx;
        kill_refund_direct_quota(krnl, prc_ptr, thrd_ptr, PageSize::SZ4k, &mut direct, Tracked(&mut *lctx), Tracked(process_perm), Tracked(thread_perm));
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            let before = steps.view();
            let post_u = kernel_k_to_kernel_u(*krnl);
            kernel_process_quota_raised_and_thread_pending_cleared_implies_u_process_quota_increased(&direct_k, &*krnl, prc_ptr, thrd_ptr, PageSize::SZ4k, amount);
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kill_trace_from_direct_refund(&*steps, before, start, pre, post_u, &direct_k, &direct_lctx, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope, PageSize::SZ4k);
        }
    }
    let ghost refund_k = *krnl;
    let ghost refund_lctx = *lctx;
    let ghost refund_before = steps.view();
    proof {
        kill_step_pre_from_k(&refund_k, &refund_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope); kill_refund_pre_from_k(&refund_k, target, entry_thread.owning_ctn); kill_refund_pre_from_k(&refund_k, prc_ptr, entry_thread.owning_ctn);
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    }
    let Ghost(refund_states) = refund_unmap_4k_quota(krnl, thrd_ptr, &mut indirect, &mut direct, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_perm));
    let ghost (refunds, posts) = refund_states;
    proof {
        vstd::assert_seqs_equal!(krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view(), entry_thread.indirect_free_quota_pending_4k.view());
        assert(kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx)
            && kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(refund_before.subrange(start, refund_before.len() as int), cpu_id)
            && kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                == kill_container_page_move_count(refund_before.subrange(start, refund_before.len() as int), cpu_id)) by {
            refund_unmap_4k_steps_from_k(steps.view(), refund_before.len() as int, refunds, posts, &refund_k, &refund_lctx, thrd_ptr, refunds.len() as int);
            kill_trace_from_refund(&*steps, refund_before, start, pre, refund_k, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true },
                entry_thread.owning_ctn, scope);
        };
    }
    kill_reclaim_nonempty_refund_large_tail(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target,
        Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table,
        Tracked(pagetable_perm), Tracked(iommu_perm), &mut indirect_2m, &mut direct_2m, &mut indirect_1g, &mut direct_1g,
        Ghost(entry_thread), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    proof { pagetable_objects_wf_at(krnl.pt_mp, pagetable); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target); }
}

/// Reclaim IOMMU leaves after releasing their domains. Process kills refund pages of the killer's container to the
/// killer's process and foreign pages to their owners' allocators. Container kills hide and unmap
/// each leaf separately, then refund its owner. No IOTLB flush is needed after domain release.
pub(crate) fn kill_reclaim_iommu_leaves(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: RwLockPageTableRoot, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&LockPerm>, Ghost(held_pt): Ghost<WholePageTable>,
    same: bool, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        same == (scope is Subtree),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            Some(iommu_table), *pagetable_perm, Some(*iommu_perm)),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable) == held_pt,
        old(krnl).it_mp.spec_index(iommu_table).view().leaves_present(),
        old(krnl).it_mp.spec_index(iommu_table).view().did is None,
    ensures
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Subtree ==> final(steps).view().len() <= old(steps).view().len() + 68_853_694_464 + MAX_CONTAINER_TREE_DEPTH + 1,
        scope is Container ==> final(steps).view().len() <= old(steps).view().len() + 2 * 68_853_694_463,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            Some(iommu_table), *pagetable_perm, Some(*iommu_perm)),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable) == held_pt,
        final(krnl).it_mp.spec_index(iommu_table).view().leaves_present(),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost entry_thread = krnl.thrd_mp.spec_index(thrd_ptr).view();
    proof {
        iommu_table_objects_wf_implies_map_perms_wf(krnl.it_mp);
        iommu_table_objects_wf_at(krnl.it_mp, iommu_table); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        assert(same ==> krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == entry_thread.owning_ctn) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); };
        assert(entry_thread.ctn_depth <= MAX_CONTAINER_TREE_DEPTH) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); container_objects_wf_at(krnl.ctn_mp, entry_thread.owning_ctn); };
    }
    let mut indirect = [0usize; MAX_CONTAINER_TREE_DEPTH];
    let mut direct = 0usize;
    let mut cursor: (L4Index, L3Index, L2Index, L1Index) = (0, 0, 0, 0);
    let mut found = krnl.it_mp.borrow_typed(iommu_table, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), Tracked(iommu_perm)).next_mapped_4k_from(cursor);
    proof { held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx); }
    while found.is_some()
        invariant
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> krnl.ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
                &&& krnl.ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
            },
            krnl.inv(),
            forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
                old(lctx).process_lock_map().dom().contains(p) ==> krnl.prc_mp.dom().contains(p)
                    && krnl.prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
            lctx.process_lock_map() == old(lctx).process_lock_map(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.lock_phase() is Acquire,
            steps.snapshot_k() == *krnl,
            0 <= start <= old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            scope is Container ==> kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            kill_reclaim_state(*krnl, *lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
                Some(iommu_table), *pagetable_perm, Some(*iommu_perm)),
            target == chain[chain.len() - 1],
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable) == held_pt,
            entry_thread.free_quota_pending_empty(),
            same == (scope is Subtree),
            same ==> krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == entry_thread.owning_ctn,
            same ==> krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
                direct_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                indirect_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..entry_thread
            }),
            same ==> direct == krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            same ==> forall|d: int| #![trigger indirect[d]] #![trigger krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d)] 0 <= d < entry_thread.ctn_depth
                ==> indirect[d] == krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
            !same ==> krnl.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            krnl.it_mp.spec_index(iommu_table).view().did is None,
            pei_valid(cursor.0),
            pei_valid(cursor.1),
            pei_valid(cursor.2),
            cursor.3 <= 512,
            scope is Subtree ==> steps.view().len() <= old(steps).view().len() + spec_l4_index_path_rank(cursor),
            scope is Container ==> steps.view().len() <= old(steps).view().len() + 2 * spec_l4_index_path_rank(cursor),
            found is Some ==> {
                let next = found->Some_0;
                &&& pei_valid(next.0)
                &&& pei_valid(next.1)
                &&& pei_valid(next.2)
                &&& pei_valid(next.3)
                &&& spec_l4_index_path_le(cursor, next)
                &&& krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va(next))
            },
            forall|va: VAddr| #![trigger krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(va)]
                krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(va) ==> krnl.it_mp.spec_index(iommu_table).view().mapping_4k().spec_index(va).present,
            forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
                pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && (found is None || !spec_l4_index_path_le(found->Some_0, (l4i, l3i, l2i, l1i)))
                    ==> !krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        decreases 512 - cursor.0, 512 - cursor.1, 512 - cursor.2, 513 - cursor.3,
    {
        let found_next = found.unwrap();
        let next = (found_next.0, found_next.1, found_next.2, found_next.3);
        let iova = index2va(next);
        proof {
            let (l4i, l3i, l2i, l1i) = next;
            assert(spec_v2l4index(spec_index2va((l4i, l3i, l2i, l1i))) == l4i && spec_v2l3index(spec_index2va((l4i, l3i, l2i, l1i))) == l3i && spec_v2l2index(spec_index2va((l4i, l3i, l2i, l1i))) == l2i
                && spec_v2l1index(spec_index2va((l4i, l3i, l2i, l1i))) == l1i) by (bit_vector) requires l4i < 512, l3i < 512, l2i < 512, l1i < 512;
            assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
            assert(krnl.it_mp.spec_index(iommu_table).view().inv()) by { iommu_table_objects_wf_at(krnl.it_mp, iommu_table); };
        }
        let ghost leaf_before = steps.view();
        if same {
            reclaim_detached_iommu_4k_page(krnl, iommu_table, next, thrd_ptr, cpu_id, &mut indirect, &mut direct, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(iommu_perm),
                Tracked(thread_perm));
            proof {
                let snap = steps.snapshot_k();
                let leaf_post = *krnl;
                kernel_iommu_table_4k_mapping_removed_implies_u_step(&snap, &leaf_post, iommu_table, iova, thrd_ptr);
                iommu_table_least_4k_leaf_dropped_implies_kernel_u_process_iommu_leaf_removed(&snap, &leaf_post, &*lctx, iommu_table, iova, next);
                kill_step_pre_from_k(&leaf_post, &*lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope);
                kill_reclaim_pre_from_k(&leaf_post, &*lctx, cpu_id, thrd_ptr, target, KillStage::Reclaim { flushed: true }, pagetable, Some(iommu_table));
                kill_iommu_leaf_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(leaf_post), cpu_id, target, iova);
                krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
                kill_trace_push(&*steps, leaf_before, start, pre, kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(leaf_post), cpu_id, ctx);
            }
        } else {
            let ghost leaf_k = *krnl;
            clear_iommu_4k_mapping_present(krnl, iommu_table, next, Tracked(&mut *lctx), Tracked(iommu_perm));
            proof {
                let leaf_post = *krnl;
                kernel_iommu_table_4k_present_cleared_implies_u_step(&leaf_k, &leaf_post, iommu_table, iova);
                iommu_table_least_4k_leaf_dropped_implies_kernel_u_process_iommu_leaf_removed(&leaf_k, &leaf_post, &*lctx, iommu_table, iova, next);
                kill_step_pre_from_k(&leaf_post, &*lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope);
                kill_reclaim_pre_from_k(&leaf_post, &*lctx, cpu_id, thrd_ptr, target, KillStage::Reclaim { flushed: true }, pagetable, Some(iommu_table));
                kill_iommu_leaf_step_from_u(kernel_k_to_kernel_u(leaf_k), kernel_k_to_kernel_u(leaf_post), cpu_id, target, iova);
                krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
                kill_trace_push(&*steps, leaf_before, start, pre, kernel_k_to_kernel_u(leaf_k), kernel_k_to_kernel_u(leaf_post), cpu_id, ctx);
            }
            kill_reclaim_unmapped_iommu_4k_page_scoped(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, iommu_table, next, Tracked(iommu_perm),
                Ghost(KillStage::Reclaim { flushed: true }), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
        }
        cursor = (next.0, next.1, next.2, next.3 + 1);
        proof {
            index_path_successor_implies_path_le_drops_only_predecessor(next, cursor); iommu_table_objects_wf_implies_map_perms_wf(krnl.it_mp); iommu_table_objects_wf_at(krnl.it_mp, iommu_table);
            process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, target);
        }
        found = krnl.it_mp.borrow_typed(iommu_table, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), Tracked(iommu_perm)).next_mapped_4k_from(cursor);
    }
    proof { assert(krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom() =~= Set::<VAddr>::empty()) by { iommu_table_objects_wf_at(krnl.it_mp, iommu_table); broadcast use iova_4k_valid_index_roundtrip; }; }
    if same {
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
        if direct > 0 {
            let amount = direct;
            let ghost direct_k = *krnl;
            let ghost direct_lctx = *lctx;
            kill_refund_direct_quota(krnl, prc_ptr, thrd_ptr, PageSize::SZ4k, &mut direct, Tracked(&mut *lctx), Tracked(process_perm), Tracked(thread_perm));
            proof {
                enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
                let before = steps.view();
                let post_u = kernel_k_to_kernel_u(*krnl);
                kernel_process_quota_raised_and_thread_pending_cleared_implies_u_process_quota_increased(&direct_k, &*krnl, prc_ptr, thrd_ptr, PageSize::SZ4k, amount);
                krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
                kill_trace_from_direct_refund(&*steps, before, start, pre, post_u, &direct_k, &direct_lctx, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope, PageSize::SZ4k);
            }
        }
        let ghost refund_k = *krnl;
        let ghost refund_lctx = *lctx;
        let ghost refund_before = steps.view();
        proof {
            kill_step_pre_from_k(&refund_k, &refund_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true }, scope); kill_refund_pre_from_k(&refund_k, target, entry_thread.owning_ctn); kill_refund_pre_from_k(&refund_k, prc_ptr, entry_thread.owning_ctn);
            assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        }
        let Ghost(refund_states) = refund_unmap_4k_quota(krnl, thrd_ptr, &mut indirect, &mut direct, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_perm));
        let ghost (refunds, posts) = refund_states;
        proof {
            refund_unmap_4k_steps_from_k(steps.view(), refund_before.len() as int, refunds, posts, &refund_k, &refund_lctx, thrd_ptr, refunds.len() as int);
            assert(krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view() =~= entry_thread.indirect_free_quota_pending_4k.view()) by { thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); };
            kill_trace_from_refund(&*steps, refund_before, start, pre, refund_k, cpu_id, ctx, prc_ptr, thrd_ptr, target, KillStage::Reclaim { flushed: true },
                entry_thread.owning_ctn, scope);
        }
    }
    proof { iommu_table_objects_wf_at(krnl.it_mp, iommu_table); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, target); }
}
} // verus!
