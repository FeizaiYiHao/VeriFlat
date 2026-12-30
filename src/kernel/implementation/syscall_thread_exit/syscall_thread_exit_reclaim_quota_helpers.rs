// Module group: `syscall_thread_exit_reclaim_quota_helpers`, `syscall_thread_exit_zombie`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;
use super::syscall_thread_exit_quota::thread_exit_return_quota;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_reclaim_spec::thread_exit_tables_emptied_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_reclaim_eof::thread_exit_tables_emptied_eof;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_zombie_spec::thread_exit_running_to_zombie_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_zombie_eof::{thread_exit_running_to_zombie_eof, thread_exit_running_to_zombie_eof_fields};

// ---- syscall_thread_exit_reclaim_quota_helpers.rs ----
verus! {
/// Return the `size` quota of the exiting last thread and of its process to their container as one recorded step,
/// while the reclaimed page table and IOMMU table stay write-held.
pub(super) fn thread_exit_reclaim_return_quota_size(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, Ghost(iommu_table): Ghost<Option<RwLockPageTableRoot>>, size: PageSize,
    Tracked(process_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(root): Ghost<bool>,
)
    requires
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).cpu_id() == cpu_id,
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root ==> typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        iommu_table is Some ==> old(lctx).iommu_table_lock_map().dom().contains(iommu_table->Some_0),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        thread_exit_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == iommu_table,
        old(krnl).pt_mp.dom().contains(pagetable),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        iommu_table is Some ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> !old(krnl).it_mp.spec_index(iommu_table->Some_0).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
        thread_exit_quota_progress_after(old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0) == Some(SyscallProgress::ThreadExitQuota { returned: size }),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == cpu_id,
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        thread_exit_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        root ==> {
            let post_container = final(krnl).ctn_mp.spec_index(ctn_ptr);
            let pre_container = old(krnl).ctn_mp.spec_index(ctn_ptr);
            &&& post_container.view() == pre_container.view()
            &&& post_container.view_rodata() == pre_container.view_rodata()
            &&& post_container.locking_thread() == pre_container.locking_thread()
            &&& post_container.control() == pre_container.control()
        },
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == match size {
            PageSize::SZ4k => Process { quota_4k: 0, ..old(krnl).prc_mp.spec_index(prc_ptr).view() },
            PageSize::SZ2m => Process { quota_2m: 0, ..old(krnl).prc_mp.spec_index(prc_ptr).view() },
            PageSize::SZ1g => Process { quota_1g: 0, ..old(krnl).prc_mp.spec_index(prc_ptr).view() },
        },
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == match size {
            PageSize::SZ4k => Thread { quota_4k: 0, syscall_progress: Ghost(Some(SyscallProgress::ThreadExitQuota { returned: size })), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() },
            PageSize::SZ2m => Thread { quota_2m: 0, syscall_progress: Ghost(Some(SyscallProgress::ThreadExitQuota { returned: size })), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() },
            PageSize::SZ1g => Thread { quota_1g: 0, syscall_progress: Ghost(Some(SyscallProgress::ThreadExitQuota { returned: size })), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() },
        },
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).pt_mp.dom().contains(pagetable),
        final(krnl).pt_mp.spec_index(pagetable).view() == old(krnl).pt_mp.spec_index(pagetable).view(),
        final(krnl).pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable),
        iommu_table is Some ==> final(krnl).it_mp.dom().contains(iommu_table->Some_0) && final(krnl).it_mp.spec_index(iommu_table->Some_0) == old(krnl).it_mp.spec_index(iommu_table->Some_0),
{
    let ghost before = steps.view();
    let ghost size_k = *krnl;
    let ghost size_lctx = *lctx;
    thread_exit_return_quota(krnl, Tracked(&mut *lctx), ctn_ptr, prc_ptr, thrd_ptr, size, Tracked(process_lock_perm), Tracked(thread_lock_perm));
    proof {
        let returned_k = *krnl;
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(thread_exit_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id)) by {
            thread_exit_return_quota_step_pre_from_k(&size_k, &size_lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable, size);
            kernel_thread_exit_quota_returned_implies_u_step(&size_k, &returned_k, thrd_ptr, size);
            thread_exit_return_quota_step_from_u(kernel_k_to_kernel_u(size_k), kernel_k_to_kernel_u(returned_k), cpu_id, thrd_ptr, size);
            thread_exit_trace_push(&*steps, before, start, pre, kernel_k_to_kernel_u(size_k), kernel_k_to_kernel_u(returned_k), cpu_id);
        };
    }
}

/// Park the exiting last thread as a zombie, mark its process as having emptied its tables, and unlock the reclaimed
/// IOMMU table and page table as one recorded step.
pub(super) fn thread_exit_reclaim_release_tables(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, iommu_table: Option<RwLockPageTableRoot>, Ghost(entry_lctx): Ghost<LocalContext>,
    Ghost(table_lctx): Ghost<LocalContext>, Ghost(pt_entry): Ghost<TypedHeldLock>, Ghost(it_entry): Ghost<TypedHeldLock>,
    Ghost(emptied_pt): Ghost<WholePageTable>, Tracked(process_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(iommu_table_lock_perm): Tracked<Option<LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(root): Ghost<bool>,
)
    requires
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        typed_lock_maps_inserted(&entry_lctx, &table_lctx, KernelObjId::PageTable(pagetable), pt_entry),
        iommu_table is Some ==> typed_lock_maps_inserted(&table_lctx, old(lctx), KernelObjId::IommuTable(iommu_table->Some_0), it_entry),
        iommu_table is None ==> typed_lock_maps_unchanged(&table_lctx, old(lctx)),
        pt_entry.mode == TypedLockMode::Write,
        it_entry.mode == TypedLockMode::Write,
        entry_lctx.pagetable_lock_map().dom().is_empty(),
        entry_lctx.pagetable_window_lock_map().dom().is_empty(),
        entry_lctx.iommu_table_lock_map().dom().is_empty(),
        old(lctx).cpu_id() == cpu_id,
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(entry_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root ==> typed_lock_map_contains_mode(entry_lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(entry_lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(entry_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        thread_exit_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == iommu_table,
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitQuota { returned: PageSize::SZ1g }),
        old(krnl).pt_mp.dom().contains(pagetable),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable) == emptied_pt,
        emptied_pt.mapping_4k().dom() =~= Set::<VAddr>::empty(),
        emptied_pt.mapping_2m().dom() =~= Set::<VAddr>::empty(),
        emptied_pt.mapping_1g().dom() =~= Set::<VAddr>::empty(),
        emptied_pt.lower.pt_window_locks.dom() =~= Set::<WindowVa>::empty(),
        emptied_pt.lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        emptied_pt.higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        emptied_pt.higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        emptied_pt.kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        emptied_pt.lower.hidden_l1_tables_in_locked_windows(),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger emptied_pt.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> emptied_pt.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
        forall|l4i: L4Index| #![trigger emptied_pt.spec_resolve_mapping_l4(l4i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) ==> emptied_pt.spec_resolve_mapping_l4(l4i) is None,
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger emptied_pt.spec_nonempty_2m_l2(l4i, l3i, l2i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> emptied_pt.spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
        forall|l4i: L4Index, l3i: L3Index| #![trigger emptied_pt.spec_nonempty_1g_l3(l4i, l3i)]
            KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> emptied_pt.spec_nonempty_1g_l3(l4i, l3i) is None,
        (iommu_table_lock_perm is Some) == (iommu_table is Some),
        iommu_table is Some ==> {
            let it = old(krnl).it_mp.spec_index(iommu_table->Some_0);
            &&& old(krnl).it_mp.dom().contains(iommu_table->Some_0)
            &&& it.view().leaves_present()
            &&& it.view().mapping_4k().dom() =~= Set::<VAddr>::empty()
            &&& iommu_table_lock_perm->Some_0.state() is WriteLock
            &&& iommu_table_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& iommu_table_lock_perm->Some_0.token() == it.locking_thread()->Write_lock_id
        },
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(&entry_lctx, final(lctx)),
        final(lctx).cpu_id() == cpu_id,
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        thread_exit_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        root ==> {
            let post_container = final(krnl).ctn_mp.spec_index(ctn_ptr);
            let pre_container = old(krnl).ctn_mp.spec_index(ctn_ptr);
            &&& post_container.view() == pre_container.view()
            &&& post_container.view_rodata() == pre_container.view_rodata()
            &&& post_container.locking_thread() == pre_container.locking_thread()
            &&& post_container.control() == pre_container.control()
        },
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { state: Ghost(ProcessState::TablesEmptied), ..old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: Ghost(Some(SyscallProgress::ThreadExitTablesEmptied)), exited: Ghost(true), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
{
    let ghost unlock_before = steps.view();
    let ghost unlock_k = *krnl;
    let ghost unlock_lctx = *lctx;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::ThreadExitTablesEmptied)), Tracked(&*lctx), Tracked(thread_lock_perm));
    let ghost zombie = *krnl;
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
    }
    {
        let thread = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
        thread.exited = Ghost(true);
    }
    proof { assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }; }
    proof { assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); }; process_objects_wf_implies_map_perms_wf(zombie.prc_mp); process_objects_wf_at(zombie.prc_mp, prc_ptr); }
    {
        let process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_lock_perm));
        process.state = Ghost(ProcessState::TablesEmptied);
    }
    proof {
        process_thread_wf_thread_at(zombie.prc_mp, zombie.thrd_mp, thrd_ptr);
        assert(thread_exit_tables_emptied_eof_transition_framing(zombie, *krnl, prc_ptr, thrd_ptr)) by { reveal(thread_exit_tables_emptied_eof_transition_framing); };
        thread_exit_tables_emptied_eof(zombie, *krnl, prc_ptr, thrd_ptr, pagetable);
    }
    if let Some(it) = iommu_table {
        krnl.wunlock_iommu_table(it, Tracked(&mut *lctx), Tracked(iommu_table_lock_perm.tracked_unwrap()));
    }
    proof { process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); }
    krnl.wunlock_pagetable(pagetable, Tracked(&mut *lctx), Tracked(pagetable_lock_perm));
    proof {
        let unlocked_k = *krnl;
        let unlocked_lctx = *lctx;
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(thread_exit_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id)) by {
            thread_exit_unlock_table_step_pre_from_k(&unlock_k, &unlock_lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable, iommu_table);
            kernel_process_tables_lock_state_and_progress_changed_implies_u_step(&unlock_k, &unlocked_k, &unlocked_lctx, prc_ptr, pagetable, thrd_ptr, false);
            thread_exit_unlock_table_step_from_u(kernel_k_to_kernel_u(unlock_k), kernel_k_to_kernel_u(unlocked_k), cpu_id, thrd_ptr);
            thread_exit_trace_push(&*steps, unlock_before, start, pre, kernel_k_to_kernel_u(unlock_k), kernel_k_to_kernel_u(unlocked_k), cpu_id);
        };
        assert(lctx.pagetable_lock_map() =~= entry_lctx.pagetable_lock_map());
        assert(lctx.iommu_table_lock_map() =~= entry_lctx.iommu_table_lock_map());
    }
}
} // verus!

// ---- syscall_thread_exit_zombie.rs ----
verus! {
/// A refused exit of the running thread `thrd_ptr` of `prc_ptr` in `ctn_ptr` on the write-held cpu `cpu_id`: a killer marked the container
/// of a root process (`root`) or the process otherwise. A thread its killer has already marked stays on its cpu and the call returns
/// ErrorThreadKilled with no step; any other thread becomes a zombie, the cpu goes idle on the default page table in one recorded step,
/// and the call returns ErrorContainerKilled for a root process, else ErrorProcessKilled.
pub(super) fn thread_exit_running_to_zombie(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, Ghost(ctn_ptr): Ghost<RwLockContainerPtr>,
    Ghost(prc_ptr): Ghost<RwLockProcessPtr>, thrd_ptr: RwLockThreadPtr, root: bool, Tracked(cpu_lock_perm): Tracked<LockPerm>,
) -> (ret: RetValueType)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, ..old(steps).snapshot_k() }),
        old(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr) == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr) == old(steps).snapshot_k().prc_mp.spec_index(prc_ptr),
        root ==> old(krnl).prc_mp == old(steps).snapshot_k().prc_mp,
        !root ==> old(krnl).ctn_mp == old(steps).snapshot_k().ctn_mp,
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        thread_cpu_wf(old(steps).snapshot_k().thrd_mp, old(steps).snapshot_k().cpu_arr),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view()
            == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        old(krnl).ctn_mp.dom().contains(ctn_ptr) && old(krnl).prc_mp.dom().contains(prc_ptr) && old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr && old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().prc_depth,
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_depth,
        if root { old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed() } else { old(krnl).prc_mp.spec_index(prc_ptr).being_killed() },
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ret == thread_exit_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        !(ret is CpuIdle),
        thread_exit_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
            kernel_k_to_kernel_u(*final(krnl)), cpu_id),
{
    hide(Set::is_empty);
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    let ghost snap = steps.snapshot_k();
    let ghost entry = *krnl;
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, if root { Some(ctn_ptr) } else { None }, if root { None } else { Some(prc_ptr) }, Some(thrd_ptr), None, None, None);
            cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); thread_exit_syscall_result_from_k(&snap, cpu_id, RetValueType::ErrorThreadKilled);
            thread_exit_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), &snap, cpu_id);
        }
        return RetValueType::ErrorThreadKilled;
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    let Tracked(needflush_perm) = krnl.wlock_pcid_needflush(cpu_id, KERNEL_DEFAULT_PCID, Tracked(&mut *lctx));
    let ghost locked_k = *krnl;
    let ghost old_thread_lock_id = krnl.thrd_mp.lock_id_by_key(thrd_ptr);
    proof {
        assert(krnl.cpu_arr.inv() && krnl.cpu_arr.spec_index(cpu_id).view().is_init() && krnl.cpu_arr.spec_index(cpu_id).view().view().wf()) by {
            cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id);
        };
        cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, cpu_id); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, thrd_ptr);
        assert(krnl.thrd_mp.spec_index(thrd_ptr).view().uses_fp == krnl.cpu_arr.spec_index(cpu_id).view().view().view().fp_on) by { thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); };
    }
    let tracked frame = krnl.cpu_trap_frame.borrow_mut().take(&*lctx);
    let uses_fp = {
        let thread = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
        thread.running_to_zombie(Tracked(frame));
        thread.uses_fp
    };
    let ghost old_cpu_lock_id = krnl.cpu_arr.lock_id_by_index(cpu_id);
    let default_cr3 = krnl.dflt_pt.borrow().cr3;
    assert(page_ptr_valid(default_cr3)) by { old(krnl).default_pagetable_wf_implies_view_inv(); old(krnl).dflt_pt.view().table_pages_wf_cr3_at(); };
    krnl.cpu_arr.block_current(cpu_id, default_cr3, &mut krnl.cpu_tlb, &mut krnl.pcid_needflush, &mut krnl.cpu_hw_cr3_pcid, Tracked(krnl.cpu_op.borrow()),
        Tracked(&needflush_perm), Tracked(&mut *lctx), Tracked(&cpu_lock_perm), uses_fp, Tracked(krnl.cpu_fp.borrow_mut()));
    let ghost flushed = locked_k.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush;
    proof {
        lctx.update_lock_id(KernelObjId::Thread(thrd_ptr), old_thread_lock_id, krnl.thrd_mp.lock_id_by_key(thrd_ptr));
        lctx.update_lock_id(KernelObjId::Cpu(cpu_id), old_cpu_lock_id, krnl.cpu_arr.lock_id_by_index(cpu_id));
        assert(thread_exit_running_to_zombie_eof_transition_framing(locked_k, *krnl, cpu_id, thrd_ptr)) by { reveal(thread_exit_running_to_zombie_eof_transition_framing); };
        cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); thread_exit_running_to_zombie_eof(locked_k, *krnl, cpu_id, ctn_ptr, prc_ptr, thrd_ptr);
    }
    let ghost mid = *krnl;
    krnl.wunlock_pcid_needflush(cpu_id, KERNEL_DEFAULT_PCID, Tracked(&mut *lctx), Tracked(needflush_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        thread_exit_running_to_zombie_eof_fields(snap, entry, locked_k, mid, *krnl, cpu_id, thrd_ptr);
        assert(kernel_thread_state_changed(&snap, &*krnl, thrd_ptr)) by { reveal(kernel_thread_state_changed); };
        steps.end_kernel_step_thread_state_changed(&*krnl, &*lctx, thrd_ptr, ThreadState::RUNNING { cpu_id }, ThreadState::ZOMBIE);
        thread_exit_zombify_step_pre_from_k(&snap, cpu_id, ctn_ptr, prc_ptr, thrd_ptr);
        kernel_running_thread_to_zombie_implies_u_step(&snap, &*krnl, cpu_id, thrd_ptr, flushed);
        thread_exit_zombify_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr, flushed);
        thread_exit_trace_zombie_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(*krnl), cpu_id);
        cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); thread_exit_syscall_result_from_k(&snap, cpu_id, if root { RetValueType::ErrorContainerKilled } else { RetValueType::ErrorProcessKilled });
        no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx);
    }
    if root { RetValueType::ErrorContainerKilled } else { RetValueType::ErrorProcessKilled }
}
} // verus!
