use vstd::prelude::*;
use crate::*;
use super::syscall_kill_process_spec::*;
use super::syscall_kill_process_trace::*;
use super::syscall_kill_process_walk_spec::KillScope;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_walk_spec::{kill_chain_state, kill_scope_progress, kill_walk_state};
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_reclaim_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_reclaim_eof::{kill_quota_eof, kill_tables_emptied_eof, kill_zombify_eof};
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::{kill_container_page_move_count, kill_container_own_count, kill_container_other_count};

verus! {
/// Return the emptied target's quota to the killer's process in the same container, otherwise to its container; then unlock its
/// tables and zombify it.
pub(crate) fn kill_reclaim_return_quota_and_zombify(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<LockPerm>, Tracked(iommu_perm): Tracked<Option<LockPerm>>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, pagetable_perm, iommu_perm),
        (iommu_perm is Some) == (iommu_table is Some),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        forall|l4i: L4Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i) is None,
        iommu_table is Some ==> old(krnl).it_mp.spec_index(iommu_table->Some_0).view().leaves_present(),
        iommu_table is Some ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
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
        final(steps).view().len() <= old(steps).view().len() + 5,
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        final(krnl).prc_mp.spec_index(target).view().zombie,
        final(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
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
    hide(kill_chain_state);
    kill_reclaim_return_quota(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(&pagetable_perm), Tracked(&iommu_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    kill_reclaim_unlock_table(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm), Ghost(start), Ghost(pre),
        Ghost(scope), Ghost(ctx));
    kill_reclaim_zombify(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
}

/// Return the target's quota to the killer's process in the same container, otherwise to its container, one size per step.
pub(crate) fn kill_reclaim_return_quota(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&Option<LockPerm>>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Reclaim { flushed: true }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        (*iommu_perm is Some) == (iommu_table is Some),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        iommu_table is Some ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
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
        final(steps).view().len() <= old(steps).view().len() + 3,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Quota { returned: PageSize::SZ1g }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).pt_mp.spec_index(pagetable).view() == old(krnl).pt_mp.spec_index(pagetable).view(),
        final(krnl).pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable),
        iommu_table is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        final(krnl).prc_mp.spec_index(target).view().quota_4k == 0,
        final(krnl).prc_mp.spec_index(target).view().quota_2m == 0,
        final(krnl).prc_mp.spec_index(target).view().quota_1g == 0,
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
    hide(kill_reclaim_state);
    kill_reclaim_return_quota_size(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm), Ghost(KillStage::Reclaim { flushed: true }), PageSize::SZ4k, Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    kill_reclaim_return_quota_size(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm),
            Ghost(KillStage::Quota { returned: PageSize::SZ4k }), PageSize::SZ2m, Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    kill_reclaim_return_quota_size(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
        Tracked(process_perm), Tracked(thread_perm), pagetable, iommu_table, Tracked(pagetable_perm), Tracked(iommu_perm),
            Ghost(KillStage::Quota { returned: PageSize::SZ2m }), PageSize::SZ1g, Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
}

/// Return the target's whole `size` quota to the killer's process in the same container, otherwise to its container allocator.
/// Only the foreign-owner branch takes the allocator quota lock; record the return as the killer's progress.
pub(crate) fn kill_reclaim_return_quota_size(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(iommu_perm): Tracked<&Option<LockPerm>>, Ghost(stage): Ghost<KillStage>,
    size: PageSize, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        (*iommu_perm is Some) == (iommu_table is Some),
        kill_process_quota_stage_after(stage) == Some(KillStage::Quota { returned: size }),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        iommu_table is Some ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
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
        final(steps).view().len() <= old(steps).view().len() + 1,
        kill_reclaim_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Quota { returned: size }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, *pagetable_perm, *iommu_perm),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).pt_mp.spec_index(pagetable).view() == old(krnl).pt_mp.spec_index(pagetable).view(),
        final(krnl).pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable),
        iommu_table is Some ==> final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
        final(krnl).prc_mp.spec_index(target).view().quota_4k == if size is SZ4k { 0 } else { old(krnl).prc_mp.spec_index(target).view().quota_4k },
        final(krnl).prc_mp.spec_index(target).view().quota_2m == if size is SZ2m { 0 } else { old(krnl).prc_mp.spec_index(target).view().quota_2m },
        final(krnl).prc_mp.spec_index(target).view().quota_1g == if size is SZ1g { 0 } else { old(krnl).prc_mp.spec_index(target).view().quota_1g },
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
    hide(Seq::contains);
    let ghost entry_k = *krnl;
    let ghost entry_lctx = *lctx;
    let ghost entry_steps = steps.view();
    let tracked target_perm = chain_perms.tracked_borrow(target);
    proof { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); }
    kill_reclaim_return_quota_under_lock(krnl, Tracked(&mut *lctx), prc_ptr, Tracked(process_perm), target, Tracked(target_perm), size);
    let ghost returned_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, target, KillStage::Quota { returned: size })), Tracked(&*lctx), Tracked(thread_perm));
    proof {
        let pre_u = kernel_k_to_kernel_u(entry_k);
        let post_u = kernel_k_to_kernel_u(*krnl);
        container_process_wf_process_at(entry_k.ctn_mp, entry_k.prc_mp, target);
        let owner = entry_k.prc_mp.spec_index(target).view_rodata().view().owning_ctn;
        let allc = match size {
            PageSize::SZ4k => entry_k.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k,
            PageSize::SZ2m => entry_k.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_2m,
            PageSize::SZ1g => entry_k.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g,
        };
        kernel_process_quota_returned_to_killer_process_or_container_implies_u_step(&entry_k, &returned_k, prc_ptr, target, allc, size);
        process_cpu_wf_at(entry_k.prc_mp, entry_k.cpu_arr, cpu_id);
        kernel_thread_syscall_progress_changed_implies_u_step(&returned_k, &*krnl, thrd_ptr);
        kill_step_pre_from_k(&entry_k, &entry_lctx, cpu_id, prc_ptr, thrd_ptr, target, stage, scope);
        kill_reclaim_pre_from_k(&entry_k, &entry_lctx, cpu_id, thrd_ptr, target, stage, pagetable, iommu_table);
        if iommu_table is Some { kill_iommu_unmapped_pre_from_k(&entry_k, target); }
        kill_quota_step_from_u(pre_u, kernel_k_to_kernel_u(returned_k), post_u, cpu_id, thrd_ptr, target, stage, size, scope);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kill_trace_push(&*steps, entry_steps, start, pre, pre_u, post_u, cpu_id, ctx);
    }
}

/// Move the target's whole `size` quota to the held killer's process in the same container, otherwise to its allocator under
/// that allocator's quota lock.
pub(crate) fn kill_reclaim_return_quota_under_lock(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, target: RwLockProcessPtr, Tracked(target_perm): Tracked<&LockPerm>, size: PageSize,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        prc_ptr != target,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(target),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, allc_4k_mp: final(krnl).allc_4k_mp, allc_2m_mp: final(krnl).allc_2m_mp, allc_1g_mp: final(krnl).allc_1g_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) && p != target && p != prc_ptr ==> final(krnl).prc_mp.spec_index(p) == old(krnl).prc_mp.spec_index(p),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_ghost() == old(krnl).prc_mp.spec_index(prc_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).killer_info() == old(krnl).prc_mp.spec_index(prc_ptr).killer_info(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn { match size {
            PageSize::SZ4k => Process { quota_4k: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k + old(krnl).prc_mp.spec_index(target).view().quota_4k) as usize, ..old(krnl).prc_mp.spec_index(prc_ptr).view() },
            PageSize::SZ2m => Process { quota_2m: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_2m + old(krnl).prc_mp.spec_index(target).view().quota_2m) as usize, ..old(krnl).prc_mp.spec_index(prc_ptr).view() },
            PageSize::SZ1g => Process { quota_1g: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_1g + old(krnl).prc_mp.spec_index(target).view().quota_1g) as usize, ..old(krnl).prc_mp.spec_index(prc_ptr).view() },
        } } else { old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(target).view() == match size {
            PageSize::SZ4k => Process { quota_4k: 0, ..old(krnl).prc_mp.spec_index(target).view() },
            PageSize::SZ2m => Process { quota_2m: 0, ..old(krnl).prc_mp.spec_index(target).view() },
            PageSize::SZ1g => Process { quota_1g: 0, ..old(krnl).prc_mp.spec_index(target).view() },
        },
        final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata(),
        final(krnl).prc_mp.spec_index(target).view_ghost() == old(krnl).prc_mp.spec_index(target).view_ghost(),
        final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread(),
        final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control(),
        final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock(),
        final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init(),
        final(krnl).prc_mp.spec_index(target).being_killed() == old(krnl).prc_mp.spec_index(target).being_killed(),
        final(krnl).prc_mp.spec_index(target).killer_info() == old(krnl).prc_mp.spec_index(target).killer_info(),
        ({
            let container = old(krnl).ctn_mp.spec_index(old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn).view_rodata().view();
            let process = old(krnl).prc_mp.spec_index(target).view();
            &&& forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(a)]
                old(krnl).allc_4k_mp.dom().contains(a) && a != container.allc_ptr_4k ==> final(krnl).allc_4k_mp.spec_index(a).quota.view().view() == old(krnl).allc_4k_mp.spec_index(a).quota.view().view()
            &&& forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_2m_mp.spec_index(a)]
                old(krnl).allc_2m_mp.dom().contains(a) && a != container.allc_ptr_2m ==> final(krnl).allc_2m_mp.spec_index(a).quota.view().view() == old(krnl).allc_2m_mp.spec_index(a).quota.view().view()
            &&& forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_1g_mp.spec_index(a)]
                old(krnl).allc_1g_mp.dom().contains(a) && a != container.allc_ptr_1g ==> final(krnl).allc_1g_mp.spec_index(a).quota.view().view() == old(krnl).allc_1g_mp.spec_index(a).quota.view().view()
            &&& final(krnl).allc_4k_mp.spec_index(container.allc_ptr_4k).quota.view().view() as int
                == old(krnl).allc_4k_mp.spec_index(container.allc_ptr_4k).quota.view().view() as int
                    + if !(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn) && size is SZ4k { process.quota_4k as int } else { 0 }
            &&& final(krnl).allc_2m_mp.spec_index(container.allc_ptr_2m).quota.view().view() as int
                == old(krnl).allc_2m_mp.spec_index(container.allc_ptr_2m).quota.view().view() as int
                    + if !(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn) && size is SZ2m { process.quota_2m as int } else { 0 }
            &&& final(krnl).allc_1g_mp.spec_index(container.allc_ptr_1g).quota.view().view() as int
                == old(krnl).allc_1g_mp.spec_index(container.allc_ptr_1g).quota.view().view() as int
                    + if !(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn) && size is SZ1g { process.quota_1g as int } else { 0 }
        }),
{
    match size {
        PageSize::SZ4k => kill_reclaim_return_quota_4k_under_lock(krnl, Tracked(&mut *lctx), prc_ptr, Tracked(process_perm), target, Tracked(target_perm)),
        PageSize::SZ2m => kill_reclaim_return_quota_2m_under_lock(krnl, Tracked(&mut *lctx), prc_ptr, Tracked(process_perm), target, Tracked(target_perm)),
        PageSize::SZ1g => kill_reclaim_return_quota_1g_under_lock(krnl, Tracked(&mut *lctx), prc_ptr, Tracked(process_perm), target, Tracked(target_perm)),
    }
}

/// Return the target's 4K quota to the held killer's process in the same container; otherwise lock and credit its 4K allocator.
pub(crate) fn kill_reclaim_return_quota_4k_under_lock(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, target: RwLockProcessPtr, Tracked(target_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        prc_ptr != target,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(target),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) && p != target && p != prc_ptr ==> final(krnl).prc_mp.spec_index(p) == old(krnl).prc_mp.spec_index(p),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_ghost() == old(krnl).prc_mp.spec_index(prc_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).killer_info() == old(krnl).prc_mp.spec_index(prc_ptr).killer_info(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn {
            Process { quota_4k: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k + old(krnl).prc_mp.spec_index(target).view().quota_4k) as usize, ..old(krnl).prc_mp.spec_index(prc_ptr).view() }
        } else { old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(target).view() == (Process { quota_4k: 0, ..old(krnl).prc_mp.spec_index(target).view() }),
        final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata(),
        final(krnl).prc_mp.spec_index(target).view_ghost() == old(krnl).prc_mp.spec_index(target).view_ghost(),
        final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread(),
        final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control(),
        final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock(),
        final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init(),
        final(krnl).prc_mp.spec_index(target).being_killed() == old(krnl).prc_mp.spec_index(target).being_killed(),
        final(krnl).prc_mp.spec_index(target).killer_info() == old(krnl).prc_mp.spec_index(target).killer_info(),
        ({
            let allc_ptr = old(krnl).ctn_mp.spec_index(old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn).view_rodata().view().allc_ptr_4k;
            &&& forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(a)]
                old(krnl).allc_4k_mp.dom().contains(a) && a != allc_ptr ==> final(krnl).allc_4k_mp.spec_index(a).quota.view().view() == old(krnl).allc_4k_mp.spec_index(a).quota.view().view()
            &&& final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().view() as int
                + if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn { 0int } else { old(krnl).prc_mp.spec_index(target).view().quota_4k as int }
        }),
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); }
    let ctn_ptr = krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn;
    proof { process_objects_wf_at(krnl.prc_mp, prc_ptr); }
    let killer_ctn_ptr = krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn;
    if killer_ctn_ptr == ctn_ptr {
        let ghost pre = *krnl;
        proof {
            allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
            container_process_pair_membership_implies_quota_sums_bounded(&*krnl, ctn_ptr, prc_ptr, target);
        }
        let returned = {
            let victim = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
            let quota = victim.quota_4k;
            victim.quota_4k = 0;
            quota
        };
        {
            let killer_process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_perm));
            killer_process.quota_4k = killer_process.quota_4k + returned;
        }
        proof {
            assert(kill_quota_eof_transition_framing(pre, *krnl, prc_ptr, target, 0, PageSize::SZ4k)) by { reveal(kill_quota_eof_transition_framing); };
            kill_quota_eof(pre, *krnl, prc_ptr, target, 0, PageSize::SZ4k);
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        }
        return;
    }

    proof {
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
        container_process_quota_sums_bounded(&*krnl, ctn_ptr, target);
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp);
    }
    let allc_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_4k;
    proof { assert(krnl.allc_4k_mp.dom().contains(allc_ptr) && krnl.allc_4k_mp.spec_index(allc_ptr).wf()) by {
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr); allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr);
    }; }
    let Tracked(quota_perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
    let ghost locked = *krnl;
    let process_quota = {
        let process = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        let quota = process.quota_4k;
        process.quota_4k = 0;
        quota
    };
    {
        let quota = krnl.allc_4k_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
            Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(&quota_perm));
        quota.value = quota.value + process_quota;
    }
    proof {
        assert(kill_quota_eof_transition_framing(locked, *krnl, prc_ptr, target, allc_ptr, PageSize::SZ4k)) by { reveal(kill_quota_eof_transition_framing); };
        kill_quota_eof(locked, *krnl, prc_ptr, target, allc_ptr, PageSize::SZ4k);
        assert(krnl.allc_4k_mp.spec_index(allc_ptr).wf() && krnl.allc_4k_mp.spec_index(allc_ptr).quota.inv()) by { allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr); };
    }
    krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_perm));
}

/// Return the target's 2M quota to the held killer's process in the same container; otherwise lock and credit its 2M allocator.
pub(crate) fn kill_reclaim_return_quota_2m_under_lock(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, target: RwLockProcessPtr, Tracked(target_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        prc_ptr != target,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(target),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, allc_2m_mp: final(krnl).allc_2m_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) && p != target && p != prc_ptr ==> final(krnl).prc_mp.spec_index(p) == old(krnl).prc_mp.spec_index(p),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_ghost() == old(krnl).prc_mp.spec_index(prc_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).killer_info() == old(krnl).prc_mp.spec_index(prc_ptr).killer_info(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn {
            Process { quota_2m: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_2m + old(krnl).prc_mp.spec_index(target).view().quota_2m) as usize, ..old(krnl).prc_mp.spec_index(prc_ptr).view() }
        } else { old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(target).view() == (Process { quota_2m: 0, ..old(krnl).prc_mp.spec_index(target).view() }),
        final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata(),
        final(krnl).prc_mp.spec_index(target).view_ghost() == old(krnl).prc_mp.spec_index(target).view_ghost(),
        final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread(),
        final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control(),
        final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock(),
        final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init(),
        final(krnl).prc_mp.spec_index(target).being_killed() == old(krnl).prc_mp.spec_index(target).being_killed(),
        final(krnl).prc_mp.spec_index(target).killer_info() == old(krnl).prc_mp.spec_index(target).killer_info(),
        ({
            let allc_ptr = old(krnl).ctn_mp.spec_index(old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn).view_rodata().view().allc_ptr_2m;
            &&& forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_2m_mp.spec_index(a)]
                old(krnl).allc_2m_mp.dom().contains(a) && a != allc_ptr ==> final(krnl).allc_2m_mp.spec_index(a).quota.view().view() == old(krnl).allc_2m_mp.spec_index(a).quota.view().view()
            &&& final(krnl).allc_2m_mp.spec_index(allc_ptr).quota.view().view() as int == old(krnl).allc_2m_mp.spec_index(allc_ptr).quota.view().view() as int
                + if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn { 0int } else { old(krnl).prc_mp.spec_index(target).view().quota_2m as int }
        }),
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); }
    let ctn_ptr = krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn;
    proof { process_objects_wf_at(krnl.prc_mp, prc_ptr); }
    let killer_ctn_ptr = krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn;
    if killer_ctn_ptr == ctn_ptr {
        let ghost pre = *krnl;
        proof {
            allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
            container_process_pair_membership_implies_quota_sums_bounded(&*krnl, ctn_ptr, prc_ptr, target);
        }
        let returned = {
            let victim = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
            let quota = victim.quota_2m;
            victim.quota_2m = 0;
            quota
        };
        {
            let killer_process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_perm));
            killer_process.quota_2m = killer_process.quota_2m + returned;
        }
        proof {
            assert(kill_quota_eof_transition_framing(pre, *krnl, prc_ptr, target, 0, PageSize::SZ2m)) by { reveal(kill_quota_eof_transition_framing); };
            kill_quota_eof(pre, *krnl, prc_ptr, target, 0, PageSize::SZ2m);
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        }
        return;
    }

    proof {
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
        container_process_quota_sums_bounded(&*krnl, ctn_ptr, target);
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp);
    }
    let allc_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_2m;
    proof { assert(krnl.allc_2m_mp.dom().contains(allc_ptr) && krnl.allc_2m_mp.spec_index(allc_ptr).wf()) by {
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr); allocator_objects_wf_at(krnl.allc_2m_mp, allc_ptr);
    }; }
    let Tracked(quota_perm) = krnl.wlock_allocator_quota_2m(allc_ptr, Tracked(&mut *lctx));
    let ghost locked = *krnl;
    let process_quota = {
        let process = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        let quota = process.quota_2m;
        process.quota_2m = 0;
        quota
    };
    {
        let quota = krnl.allc_2m_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()),
            Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(&quota_perm));
        quota.value = quota.value + process_quota;
    }
    proof {
        assert(kill_quota_eof_transition_framing(locked, *krnl, prc_ptr, target, allc_ptr, PageSize::SZ2m)) by { reveal(kill_quota_eof_transition_framing); };
        kill_quota_eof(locked, *krnl, prc_ptr, target, allc_ptr, PageSize::SZ2m);
        assert(krnl.allc_2m_mp.spec_index(allc_ptr).wf() && krnl.allc_2m_mp.spec_index(allc_ptr).quota.inv()) by { allocator_objects_wf_at(krnl.allc_2m_mp, allc_ptr); };
    }
    krnl.wunlock_allocator_quota_2m(allc_ptr, Tracked(&mut *lctx), Tracked(quota_perm));
}

/// Return the target's 1G quota to the held killer's process in the same container; otherwise lock and credit its 1G allocator.
pub(crate) fn kill_reclaim_return_quota_1g_under_lock(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, prc_ptr: RwLockProcessPtr, Tracked(process_perm): Tracked<&LockPerm>, target: RwLockProcessPtr, Tracked(target_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        prc_ptr != target,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(target),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, allc_1g_mp: final(krnl).allc_1g_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) && p != target && p != prc_ptr ==> final(krnl).prc_mp.spec_index(p) == old(krnl).prc_mp.spec_index(p),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_ghost() == old(krnl).prc_mp.spec_index(prc_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).killer_info() == old(krnl).prc_mp.spec_index(prc_ptr).killer_info(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn {
            Process { quota_1g: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_1g + old(krnl).prc_mp.spec_index(target).view().quota_1g) as usize, ..old(krnl).prc_mp.spec_index(prc_ptr).view() }
        } else { old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(target).view() == (Process { quota_1g: 0, ..old(krnl).prc_mp.spec_index(target).view() }),
        final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata(),
        final(krnl).prc_mp.spec_index(target).view_ghost() == old(krnl).prc_mp.spec_index(target).view_ghost(),
        final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread(),
        final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control(),
        final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock(),
        final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init(),
        final(krnl).prc_mp.spec_index(target).being_killed() == old(krnl).prc_mp.spec_index(target).being_killed(),
        final(krnl).prc_mp.spec_index(target).killer_info() == old(krnl).prc_mp.spec_index(target).killer_info(),
        ({
            let allc_ptr = old(krnl).ctn_mp.spec_index(old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn).view_rodata().view().allc_ptr_1g;
            &&& forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_1g_mp.spec_index(a)]
                old(krnl).allc_1g_mp.dom().contains(a) && a != allc_ptr ==> final(krnl).allc_1g_mp.spec_index(a).quota.view().view() == old(krnl).allc_1g_mp.spec_index(a).quota.view().view()
            &&& final(krnl).allc_1g_mp.spec_index(allc_ptr).quota.view().view() as int == old(krnl).allc_1g_mp.spec_index(allc_ptr).quota.view().view() as int
                + if old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn { 0int } else { old(krnl).prc_mp.spec_index(target).view().quota_1g as int }
        }),
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); }
    let ctn_ptr = krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn;
    proof { process_objects_wf_at(krnl.prc_mp, prc_ptr); }
    let killer_ctn_ptr = krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn;
    if killer_ctn_ptr == ctn_ptr {
        let ghost pre = *krnl;
        proof {
            allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
            container_process_pair_membership_implies_quota_sums_bounded(&*krnl, ctn_ptr, prc_ptr, target);
        }
        let returned = {
            let victim = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
            let quota = victim.quota_1g;
            victim.quota_1g = 0;
            quota
        };
        {
            let killer_process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_perm));
            killer_process.quota_1g = killer_process.quota_1g + returned;
        }
        proof {
            assert(kill_quota_eof_transition_framing(pre, *krnl, prc_ptr, target, 0, PageSize::SZ1g)) by { reveal(kill_quota_eof_transition_framing); };
            kill_quota_eof(pre, *krnl, prc_ptr, target, 0, PageSize::SZ1g);
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        }
        return;
    }

    proof {
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
        container_process_quota_sums_bounded(&*krnl, ctn_ptr, target);
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_implies_map_perms_wf(krnl.allc_2m_mp);
    }
    let allc_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_1g;
    proof { assert(krnl.allc_1g_mp.dom().contains(allc_ptr) && krnl.allc_1g_mp.spec_index(allc_ptr).wf()) by {
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr); allocator_objects_wf_at(krnl.allc_1g_mp, allc_ptr);
    }; }
    let Tracked(quota_perm) = krnl.wlock_allocator_quota_1g(allc_ptr, Tracked(&mut *lctx));
    let ghost locked = *krnl;
    let process_quota = {
        let process = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        let quota = process.quota_1g;
        process.quota_1g = 0;
        quota
    };
    {
        let quota = krnl.allc_1g_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_1g_lock_map()), Ghost(lctx.allocator_cache_1g_lock_map()),
            Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(&*lctx), Tracked(&quota_perm));
        quota.value = quota.value + process_quota;
    }
    proof {
        assert(kill_quota_eof_transition_framing(locked, *krnl, prc_ptr, target, allc_ptr, PageSize::SZ1g)) by { reveal(kill_quota_eof_transition_framing); };
        kill_quota_eof(locked, *krnl, prc_ptr, target, allc_ptr, PageSize::SZ1g);
        assert(krnl.allc_1g_mp.spec_index(allc_ptr).wf() && krnl.allc_1g_mp.spec_index(allc_ptr).quota.inv()) by { allocator_objects_wf_at(krnl.allc_1g_mp, allc_ptr); };
    }
    krnl.wunlock_allocator_quota_1g(allc_ptr, Tracked(&mut *lctx), Tracked(quota_perm));
}

/// Unlock the target's emptied page table and IOMMU table.
pub(crate) fn kill_reclaim_unlock_table(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, Tracked(pagetable_perm): Tracked<LockPerm>, Tracked(iommu_perm): Tracked<Option<LockPerm>>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_reclaim_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, KillStage::Quota { returned: PageSize::SZ1g }, *cpu_perm, *process_perm, *thread_perm, *chain_perms, pagetable,
            iommu_table, pagetable_perm, iommu_perm),
        (iommu_perm is Some) == (iommu_table is Some),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        target == chain[chain.len() - 1],
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_2m().dom() =~= Set::<VAddr>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g().dom() =~= Set::<VAddr>::empty(),
        forall|l4i: L4Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) is None,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_1g_l3(l4i, l3i) is None,
        iommu_table is Some ==> old(krnl).it_mp.spec_index(iommu_table->Some_0).view().leaves_present(),
        iommu_table is Some ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        old(krnl).prc_mp.spec_index(target).view().quota_4k == 0,
        old(krnl).prc_mp.spec_index(target).view().quota_2m == 0,
        old(krnl).prc_mp.spec_index(target).view().quota_1g == 0,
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
        final(steps).view().len() <= old(steps).view().len() + 1,
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::TablesEmptied, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        !final(krnl).prc_mp.spec_index(target).view().zombie,
        final(krnl).prc_mp.spec_index(target).view().state.view() is TablesEmptied,
        final(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        final(krnl).prc_mp.spec_index(target).view().quota_4k == 0,
        final(krnl).prc_mp.spec_index(target).view().quota_2m == 0,
        final(krnl).prc_mp.spec_index(target).view().quota_1g == 0,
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
    let ghost unlock_before = steps.view();
    let ghost unlock_k = *krnl;
    let ghost unlock_lctx = *lctx;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, target, KillStage::TablesEmptied)), Tracked(&*lctx), Tracked(thread_perm));
    let ghost progressed = *krnl;
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        process_objects_wf_at(krnl.prc_mp, target);
        if let Some(it) = iommu_table {
            assert(krnl.it_mp.spec_index(it).view().mapping_4k().dom() =~= Set::<VAddr>::empty()) by {
                iommu_table_objects_wf_at(krnl.it_mp, it);
                broadcast use iova_4k_valid_index_roundtrip;
            };
        }
    }
    {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        let process = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        process.state = Ghost(ProcessState::TablesEmptied);
    }
    proof {
        assert(kill_tables_emptied_eof_transition_framing(progressed, *krnl, target)) by { reveal(kill_tables_emptied_eof_transition_framing); };
        kill_tables_emptied_eof(progressed, *krnl, target, pagetable);
    }
    if let Some(it) = iommu_table {
        krnl.wunlock_iommu_table(it, Tracked(&mut *lctx), Tracked(iommu_perm.tracked_unwrap()));
    }
    krnl.wunlock_pagetable(pagetable, Tracked(&mut *lctx), Tracked(pagetable_perm));
    proof {
        let unlocked_k = *krnl;
        let before_u = kernel_k_to_kernel_u(unlock_k);
        kill_step_pre_from_k(&unlock_k, &unlock_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Quota { returned: PageSize::SZ1g }, scope);
        kill_reclaim_pre_from_k(&unlock_k, &unlock_lctx, cpu_id, thrd_ptr, target, KillStage::Quota { returned: PageSize::SZ1g }, pagetable, iommu_table);
        kill_table_unmapped_pre_from_k(&unlock_k, target);
        if iommu_table is Some { kill_iommu_unmapped_pre_from_k(&unlock_k, target); }
        kernel_process_tables_lock_state_and_progress_changed_implies_u_step(&unlock_k, &unlocked_k, &*lctx, target, pagetable, thrd_ptr, false);
        kill_unlock_table_step_from_u(before_u, kernel_k_to_kernel_u(unlocked_k), cpu_id, thrd_ptr, target, scope);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kill_trace_push(&*steps, unlock_before, start, pre, before_u, kernel_k_to_kernel_u(unlocked_k), cpu_id, ctx);
    }
}

/// Make the unlocked reclaimed target a zombie, release its PCID to its container, and start retiring it.
pub(crate) fn kill_reclaim_zombify(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>, Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
    Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::TablesEmptied, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        !old(krnl).prc_mp.spec_index(target).view().zombie,
        old(krnl).prc_mp.spec_index(target).view().state.view() is TablesEmptied,
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        old(krnl).prc_mp.spec_index(target).view().quota_4k == 0,
        old(krnl).prc_mp.spec_index(target).view().quota_2m == 0,
        old(krnl).prc_mp.spec_index(target).view().quota_1g == 0,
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
        final(steps).view().len() <= old(steps).view().len() + 1,
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Retire, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        final(krnl).prc_mp.spec_index(target).view().zombie,
        final(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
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
    let ghost entry_k = *krnl;
    let ghost entry_lctx = *lctx;
    let ghost entry_steps = steps.view();
    proof { process_objects_wf_at(krnl.prc_mp, target); }
    let (ctn_ptr, pcid) = {
        let target_ro = krnl.prc_mp.borrow_rodata(target).borrow();
        (target_ro.owning_ctn, target_ro.pcid)
    };
    proof {
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target);
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
    }
    let pcid_allc_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().pcid_allc_ptr;
    proof {
        container_pcid_allocator_wf_container_at(krnl.ctn_mp, krnl.pcid_allc_mp, ctn_ptr);
        process_pcid_counter_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp, target);
        assert(page_ptr_2m_valid(pcid_allc_ptr)) by {
            pcid_allocator_pcid_counters_wf_at(krnl.pcid_allc_mp, krnl.pcid_counters_mp, pcid_allc_ptr);
            pcid_counters_objects_wf_at(krnl.pcid_counters_mp, pcid_counters_ptr(pcid_allc_ptr));
        };
    }
    let pcid_counters_table_ptr = pcid_counters_ptr_exec(pcid_allc_ptr);
    let Tracked(counter_perm) = krnl.wlock_pcid_counter(pcid_counters_table_ptr, pcid, Tracked(&mut *lctx));
    let last_holder = krnl.pcid_counters_mp.counter_count(pcid_counters_table_ptr, pcid, Tracked(&counter_perm)) == 1;
    let tracked mut allocator_perm: Option<LockPerm> = None;
    if last_holder {
        let Tracked(lock_perm) = krnl.wlock_pcid_allocator(pcid_allc_ptr, Tracked(&mut *lctx));
        proof { allocator_perm = Some(lock_perm); }
    }
    let ghost locked = *krnl;
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        assert(!krnl.pcid_allc_mp.spec_index(pcid_allc_ptr).view().free_stack.view().contains(pcid)) by { pcid_free_stack_wf_at(krnl.pcid_allc_mp, krnl.pcid_counters_mp, pcid_allc_ptr, pcid); };
    }
    let remaining = krnl.pcid_counters_mp.remove_holder(pcid_counters_table_ptr, pcid, Ghost(target), Tracked(&*lctx), Tracked(&counter_perm));
    if last_holder {
        let tracked lock_perm = allocator_perm.tracked_borrow();
        pcid_allocator_map_release_last_holder(&mut krnl.pcid_allc_mp, Ghost(krnl.pcid_counters_mp), pcid_allc_ptr, pcid, Tracked(&*lctx), Tracked(lock_perm));
    }
    {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        let process = krnl.prc_mp.borrow_mut_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm));
        process.zombie = true;
        process.state = Ghost(ProcessState::Zombie);
    }
    proof {
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned); };
        assert(kill_zombify_eof_transition_framing(locked, *krnl, target, pcid_allc_ptr)) by { reveal(kill_zombify_eof_transition_framing); };
        kill_zombify_eof(locked, *krnl, target, pcid_allc_ptr);
    }
    if last_holder {
        let tracked lock_perm = allocator_perm.tracked_unwrap();
        krnl.wunlock_pcid_allocator(pcid_allc_ptr, Tracked(&mut *lctx), Tracked(lock_perm));
    }
    krnl.wunlock_pcid_counter(pcid_counters_table_ptr, pcid, Tracked(&mut *lctx), Tracked(counter_perm));
    let ghost zombified_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, target, KillStage::Retire)), Tracked(&*lctx), Tracked(thread_perm));
    proof {
        let pre_u = kernel_k_to_kernel_u(entry_k);
        let post_u = kernel_k_to_kernel_u(*krnl);
        kernel_process_zombified_implies_u_step(&entry_k, &zombified_k, target, pcid_allc_ptr);
        kernel_thread_syscall_progress_changed_implies_u_step(&zombified_k, &*krnl, thrd_ptr);
        kill_step_pre_from_k(&entry_k, &entry_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::TablesEmptied, scope); kill_zombify_pre_from_k(&entry_k, target);
        kill_zombify_step_from_u(pre_u, kernel_k_to_kernel_u(zombified_k), post_u, cpu_id, thrd_ptr, target, scope);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kill_trace_push(&*steps, entry_steps, start, pre, pre_u, post_u, cpu_id, ctx);
    }
}
} // verus!
