use vstd::prelude::*;
use crate::*;
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;
use super::syscall_thread_exit_reclaim_release::*;
#[cfg(feature = "split-crates")]
use veriflat_map_4k::map_4k::hide_user_l4_entries::hide_user_l4_entries;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::map_4k::hide_user_l4_entries::hide_user_l4_entries;
use super::syscall_thread_exit_reclaim_unown::thread_exit_reclaim_unown;

verus! {
/// Reclaim the user memory of the running last thread's process inside its exit: write-lock the process's page table,
/// hide every user L4 entry of it, and flush the process's PCID from every cpu once; then give up the process's PCI
/// functions, which write-locks its IOMMU table, if any, and detaches it; reclaim the pages of the non-empty leaves; remove
/// every IOMMU 4K leaf of the detached table while refunding their quota to the thread's container chain, return the
/// thread's and the process's quota of every size to their container, and unlock the tables. Each user-visible change is
/// one middle step of the partial trace that starts at `start`.
pub(super) fn thread_exit_reclaim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, Tracked(cpu_lock_perm): Tracked<&LockPerm>, Tracked(process_lock_perm): Tracked<&LockPerm>,
    Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(root): Ghost<bool>,
)
    requires
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        thread_exit_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() },
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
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
        root ==> typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1,
        !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller is None,
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::ThreadExit { .. }),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + process_tables_step_bound(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        thread_exit_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id),
        thread_exit_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            <= thread_exit_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + process_tables_step_bound(),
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
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { state: Ghost(ProcessState::TablesEmptied), quota_4k: 0, quota_2m: 0, quota_1g: 0, ..old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view()
            == (Thread { quota_4k: 0, quota_2m: 0, quota_1g: 0, syscall_progress: Ghost(Some(SyscallProgress::ThreadExitTablesEmptied)), exited: Ghost(true), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
{
    assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
        cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
    };
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, prc_ptr); }
    let process = krnl.prc_mp.borrow_rodata(prc_ptr).borrow();
    let pagetable = process.pt_ptr;
    let cr3 = process.cr3;
    let pcid = process.pcid;
    let iommu_table = krnl.prc_mp.borrow_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_lock_perm)).it_ptr;
    let ghost entry_k = *krnl;
    let ghost entry_lctx = *lctx;
    let ghost entry_pt = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
    let (Tracked(pagetable_lock_perm), Ghost(table_lctx)) = thread_exit_reclaim_lock_table(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), Ghost(cpu_id), Ghost(ctn_ptr), prc_ptr,
        thrd_ptr, pagetable, Ghost(cr3), Ghost(pcid), Tracked(cpu_lock_perm), Tracked(process_lock_perm), Tracked(thread_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    let ghost pt_entry = TypedHeldLock { lock_id: krnl.pt_mp.lock_id_by_key(pagetable), mode: TypedLockMode::Write };
    thread_exit_reclaim_hide_roots(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), Ghost(cpu_id), Ghost(ctn_ptr), Ghost(prc_ptr), Ghost(thrd_ptr), pagetable, Ghost(cr3),
        Ghost(pcid), Ghost(entry_k), Ghost(entry_lctx), Ghost(pt_entry), Ghost(entry_pt), Ghost(table_lctx), Tracked(cpu_lock_perm), Tracked(process_lock_perm),
        Tracked(thread_lock_perm), Tracked(&pagetable_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    proof { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); }
    thread_exit_reclaim_flush(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, pagetable, cr3, pcid, Ghost(entry_k),
        Ghost(entry_lctx), Ghost(pt_entry), Ghost(entry_pt), Ghost(table_lctx), Tracked(cpu_lock_perm), Tracked(process_lock_perm), Tracked(thread_lock_perm),
        Tracked(&pagetable_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    let (Tracked(iommu_table_lock_perm), Ghost(it_entry)) = thread_exit_reclaim_unown(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr),
        Ghost(thrd_ptr), pagetable, iommu_table, Ghost(entry_lctx), Ghost(pt_entry), Ghost(table_lctx), Tracked(&pagetable_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    thread_exit_reclaim_unmap_leaves(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, pagetable, Ghost(cr3), Ghost(pcid),
        Ghost(entry_k), Ghost(entry_lctx), Ghost(pt_entry), Ghost(entry_pt), Ghost(table_lctx), Ghost(iommu_table), Ghost(it_entry), Tracked(cpu_lock_perm), Tracked(process_lock_perm),
        Tracked(thread_lock_perm), Tracked(&pagetable_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    let ghost emptied_pt = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
    let ghost locked_it = krnl.it_mp.spec_index(iommu_table->Some_0);
    if let Some(it) = iommu_table {
        proof { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); }
        thread_exit_reclaim_iommu_leaves(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, pagetable, Ghost(cr3), Ghost(pcid),
            Ghost(entry_k), Ghost(entry_lctx), Ghost(pt_entry), Ghost(emptied_pt), it, Ghost(table_lctx), Ghost(it_entry), Ghost(locked_it), Tracked(cpu_lock_perm), Tracked(process_lock_perm),
            Tracked(thread_lock_perm), Tracked(&pagetable_lock_perm), Tracked(iommu_table_lock_perm.tracked_borrow()), Ghost(start), Ghost(pre), Ghost(root));
    }
    proof { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); }
    thread_exit_reclaim_return_quota(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable, Ghost(cr3), Ghost(pcid), Ghost(entry_k),
        Ghost(entry_lctx), Ghost(pt_entry), Ghost(emptied_pt), iommu_table, Ghost(table_lctx), Ghost(it_entry), Tracked(cpu_lock_perm), Tracked(process_lock_perm),
        Tracked(thread_lock_perm), Tracked(pagetable_lock_perm), Tracked(iommu_table_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    proof {
        assert(kernel_steps_prefix_unchanged(old(steps).view(), old(steps).view())) by { reveal(kernel_steps_prefix_unchanged); };
        steps_extended_implies_thread_exit_reclaim_count_le_len_added(old(steps).view(), steps.view(), start, cpu_id);
    }
}

/// Write-lock the process's page table and record that nothing is flushed yet. Every cpu is then listed stale for the
/// page table, which leaves the user view unchanged.
fn thread_exit_reclaim_lock_table(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Ghost(cpu_id): Ghost<CpuId>,
    Ghost(ctn_ptr): Ghost<RwLockContainerPtr>, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable: RwLockPageTableRoot, Ghost(cr3): Ghost<PageTableRoot>,
    Ghost(pcid): Ghost<Pcid>, Tracked(cpu_lock_perm): Tracked<&LockPerm>, Tracked(process_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(root): Ghost<bool>,
) -> (ret: (Tracked<LockPerm>, Ghost<LocalContext>))
    requires
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        thread_exit_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() },
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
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
        root ==> typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller is None,
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::ThreadExit { .. }),
        pagetable == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr,
        cr3 == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().cr3,
        pcid == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pcid,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == cpu_id,
        final(lctx).thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        ret.0.view().state() is WriteLock,
        ret.0.view().thread_id() == old(lctx).thread_id(),
        ret.0.view().token() == final(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        final(steps).snapshot_k() == *final(krnl),
        thread_exit_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == cr3,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cr3, pcid),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        root ==> {
            let post_container = final(krnl).ctn_mp.spec_index(ctn_ptr);
            let pre_container = old(krnl).ctn_mp.spec_index(ctn_ptr);
            &&& post_container.view() == pre_container.view()
            &&& post_container.view_rodata() == pre_container.view_rodata()
            &&& post_container.locking_thread() == pre_container.locking_thread()
            &&& post_container.control() == pre_container.control()
        },
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        ({
            let post_process = final(krnl).prc_mp.spec_index(prc_ptr);
            let pre_process = old(krnl).prc_mp.spec_index(prc_ptr);
            &&& post_process.view() == pre_process.view()
            &&& post_process.view_rodata() == pre_process.view_rodata()
            &&& post_process.locking_thread() == pre_process.locking_thread()
            &&& post_process.control() == pre_process.control()
        }),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).inv(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth <= MAX_CONTAINER_TREE_DEPTH,
        final(krnl).pt_mp.dom().contains(pagetable),
        typed_lock_maps_inserted(old(lctx), &ret.1.view(), KernelObjId::PageTable(pagetable), TypedHeldLock { lock_id: final(krnl).pt_mp.lock_id_by_key(pagetable), mode: TypedLockMode::Write }),
        typed_lock_maps_unchanged(&ret.1.view(), final(lctx)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower,
        final(krnl).pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..old(krnl).pt_mp.spec_index(pagetable).view().higher }),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_locking_thread(p, i)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_tables.dom().contains(p) && pei_valid(i) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_locking_thread(p, i) is None,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 1,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
{
    assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
        cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
    };
    proof { thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr); }
    assert({
        &&& krnl.pt_mp.dom().contains(pagetable)
        &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable
        &&& krnl.pt_mp.spec_index(pagetable).view().higher.cr3 == cr3
        &&& krnl.pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid)
        &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == cr3
        &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid
        &&& page_ptr_valid(cr3)
        &&& pcid_valid(pcid)
        &&& pcid != KERNEL_DEFAULT_PCID
    }) by {
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
        process_pcid_counter_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp, prc_ptr); pagetable_objects_wf_at(krnl.pt_mp, pagetable); krnl.pt_mp.spec_index(pagetable).view().higher.table_pages_wf_cr3_at();
    };
    assert({
        &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
        &&& krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable
        &&& krnl.pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr
    }) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); };
    proof { krnl.default_pagetable_wf_at(pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable); }
    assert({
        &&& krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)
        &&& krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr)
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr
    }) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); };
    assert(old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth <= MAX_CONTAINER_TREE_DEPTH) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); container_objects_wf_at(krnl.ctn_mp, ctn_ptr); };
    let ghost lock_k = *krnl;
    let ghost lock_lctx = *lctx;
    let ghost lock_before = steps.view();
    let Tracked(pagetable_lock_perm) = krnl.wlock_pagetable(pagetable, Tracked(&mut *lctx));
    let ghost table_lctx = *lctx;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::ThreadExitReclaim { flushed: false })), Tracked(&*lctx), Tracked(thread_lock_perm));
    let ghost locked_k = *krnl;
    proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); }
    krnl.replace_table_stale_cpus(pagetable, Ghost(TableStaleUpdate::Set { cpus: Set::range(0usize, NUM_CPUS) }), Tracked(&*lctx), Tracked(&pagetable_lock_perm));
    proof {
        let stale_k = *krnl;
        assert(lctx.pagetable_lock_map().dom().contains(pagetable));
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(thread_exit_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id)) by {
            thread_exit_lock_table_step_pre_from_k(&lock_k, &lock_lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, pagetable);
            kernel_cpu_nonlock_fields_unchanged_for_equal(locked_k.cpu_arr, stale_k.cpu_arr); kernel_cpu_tlb_updated_implies_u_step(&locked_k, &stale_k);
            thread_exit_lock_table_step_from_k(&lock_k, &locked_k, &stale_k, &lock_lctx, &table_lctx, cpu_id, prc_ptr, thrd_ptr, pagetable);
            thread_exit_trace_push(&*steps, lock_before, start, pre, kernel_k_to_kernel_u(lock_k), kernel_k_to_kernel_u(stale_k), cpu_id);
        };
        pagetable_objects_wf_at(krnl.pt_mp, pagetable);
    }
    (Tracked(pagetable_lock_perm), Ghost(table_lctx))
}

/// Hide every resolving user L4 entry of the locked page table, one table-hidden step each, while every cpu is listed
/// stale for it: afterwards no user L4 entry resolves and the table maps nothing.
fn thread_exit_reclaim_hide_roots(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Ghost(cpu_id): Ghost<CpuId>,
    Ghost(ctn_ptr): Ghost<RwLockContainerPtr>, Ghost(prc_ptr): Ghost<RwLockProcessPtr>, Ghost(thrd_ptr): Ghost<RwLockThreadPtr>,
    pagetable: RwLockPageTableRoot, Ghost(cr3): Ghost<PageTableRoot>, Ghost(pcid): Ghost<Pcid>, Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
    Ghost(pt_entry): Ghost<TypedHeldLock>, Ghost(entry_pt): Ghost<WholePageTable>, Ghost(table_lctx): Ghost<LocalContext>, Tracked(cpu_lock_perm): Tracked<&LockPerm>,
    Tracked(process_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>,
    Ghost(pre): Ghost<KernelU>, Ghost(root): Ghost<bool>,
)
    requires
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_inserted(&entry_lctx, &table_lctx, KernelObjId::PageTable(pagetable), pt_entry),
        typed_lock_maps_unchanged(&table_lctx, old(lctx)),
        pt_entry.mode == TypedLockMode::Write,
        old(lctx).cpu_id() == cpu_id,
        old(lctx).thread_id() == entry_lctx.thread_id(),
        index_valid(NUM_CPUS, cpu_id),
        entry_lctx.cpu_lock_map().dom() =~= set![cpu_id],
        entry_lctx.container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() },
        entry_lctx.process_lock_map().dom() =~= set![prc_ptr],
        entry_lctx.thread_lock_map().dom() =~= set![thrd_ptr],
        entry_lctx.page_lock_map().dom().is_empty(),
        entry_lctx.scheduler_lock_map().dom().is_empty(),
        entry_lctx.cpu_set_lock_map().dom().is_empty(),
        entry_lctx.pagetable_lock_map().dom().is_empty(),
        entry_lctx.pagetable_window_lock_map().dom().is_empty(),
        entry_lctx.holds_no_allocator_locks(PageSize::SZ4k),
        entry_lctx.holds_no_allocator_locks(PageSize::SZ2m),
        entry_lctx.holds_no_allocator_locks(PageSize::SZ1g),
        entry_lctx.pcid_needflush_lock_map().dom().is_empty(),
        entry_lctx.cpu_offline_flag_lock_map().dom().is_empty(),
        entry_lctx.endpoint_lock_map().dom().is_empty(),
        entry_lctx.pcid_counter_lock_map().dom().is_empty(),
        entry_lctx.pcid_allocator_lock_map().dom().is_empty(),
        entry_lctx.iommu_table_lock_map().dom().is_empty(),
        entry_lctx.iommu_root_table_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(entry_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root ==> typed_lock_map_contains_mode(entry_lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(entry_lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(entry_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == entry_lctx.thread_id(),
        process_lock_perm.token() == entry_k.prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == entry_lctx.thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == entry_lctx.thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == entry_lctx.thread_id(),
        pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        old(steps).snapshot_k() == *old(krnl),
        thread_exit_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view() == entry_k.cpu_arr.spec_index(cpu_id).view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == entry_k.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == entry_k.cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == entry_k.cpu_arr.spec_index(cpu_id).view().killer_info(),
        entry_k.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        entry_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        entry_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry_k.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        entry_k.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == cr3,
        entry_k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        root ==> {
            let post_container = old(krnl).ctn_mp.spec_index(ctn_ptr);
            let pre_container = entry_k.ctn_mp.spec_index(ctn_ptr);
            &&& post_container.view() == pre_container.view()
            &&& post_container.view_rodata() == pre_container.view_rodata()
            &&& post_container.locking_thread() == pre_container.locking_thread()
            &&& post_container.control() == pre_container.control()
        },
        entry_k.ctn_mp.dom().contains(ctn_ptr),
        entry_k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        entry_k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view().contains(thrd_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        ({
            let post_process = old(krnl).prc_mp.spec_index(prc_ptr);
            let pre_process = entry_k.prc_mp.spec_index(prc_ptr);
            &&& post_process.view() == pre_process.view()
            &&& post_process.view_rodata() == pre_process.view_rodata()
            &&& post_process.locking_thread() == pre_process.locking_thread()
            &&& post_process.control() == pre_process.control()
        }),
        entry_k.prc_mp.dom().contains(prc_ptr),
        entry_k.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        entry_k.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1,
        !entry_k.prc_mp.spec_index(prc_ptr).view().zombie,
        entry_k.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        entry_k.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == entry_k.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == entry_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        entry_k.thrd_mp.dom().contains(thrd_ptr),
        entry_k.thrd_mp.spec_index(thrd_ptr).inv(),
        entry_k.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        entry_k.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        entry_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        entry_k.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        entry_k.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        entry_k.thrd_mp.spec_index(thrd_ptr).view().caller is None,
        forall|j: int| #![trigger entry_k.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> entry_k.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        entry_k.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        entry_k.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        entry_k.thrd_mp.spec_index(thrd_ptr).view().ctn_depth <= MAX_CONTAINER_TREE_DEPTH,
        old(krnl).pt_mp.dom().contains(pagetable),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..entry_k.thrd_mp.spec_index(thrd_ptr).view() }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
        0 <= start <= old(steps).view().len(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { table_stale_cpus: old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus, ..entry_pt.higher }),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower == entry_pt.lower,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::range(0usize, NUM_CPUS),
        entry_pt.kernel_l4_end() == KERNEL_MEM_END_L4INDEX,
        entry_pt.lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        forall|p: PageMapPtr, i: L2Index| #![trigger entry_pt.lower.l2_locking_thread(p, i)] entry_pt.lower.l2_tables.dom().contains(p) && pei_valid(i) ==> entry_pt.lower.l2_locking_thread(p, i) is None,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_unchanged(&table_lctx, final(lctx)),
        final(lctx).cpu_id() == cpu_id,
        final(lctx).thread_id() == entry_lctx.thread_id(),
        cpu_lock_perm.token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        pagetable_lock_perm.token() == final(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        final(steps).snapshot_k() == *final(krnl),
        thread_exit_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == entry_k.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == entry_k.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == entry_k.cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == entry_k.cpu_arr.spec_index(cpu_id).view().killer_info(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cr3, pcid),
        root ==> final(krnl).ctn_mp.dom().contains(ctn_ptr),
        root ==> {
            let post_container = final(krnl).ctn_mp.spec_index(ctn_ptr);
            let pre_container = entry_k.ctn_mp.spec_index(ctn_ptr);
            &&& post_container.view() == pre_container.view()
            &&& post_container.view_rodata() == pre_container.view_rodata()
            &&& post_container.locking_thread() == pre_container.locking_thread()
            &&& post_container.control() == pre_container.control()
        },
        final(krnl).prc_mp.dom().contains(prc_ptr),
        ({
            let post_process = final(krnl).prc_mp.spec_index(prc_ptr);
            let pre_process = entry_k.prc_mp.spec_index(prc_ptr);
            &&& post_process.view() == pre_process.view()
            &&& post_process.view_rodata() == pre_process.view_rodata()
            &&& post_process.locking_thread() == pre_process.locking_thread()
            &&& post_process.control() == pre_process.control()
        }),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == entry_k.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == entry_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).pt_mp.dom().contains(pagetable),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..entry_k.thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::ThreadExitReclaim { flushed: false }),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 512 - KERNEL_MEM_END_L4INDEX,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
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
{
    assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
        cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
    };
    proof {
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        assert(lctx.pagetable_window_lock_map() =~= entry_lctx.pagetable_window_lock_map());
    }
    let ghost hide_before = steps.view();
    let ghost hide_k = *krnl;
    let ghost hide_lctx = *lctx;
    let Ghost(hidden) = hide_user_l4_entries(krnl, pagetable, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(pagetable_lock_perm));
    proof {
        assert(steps.view().subrange(start, hide_before.len() as int) =~= hide_before.subrange(start, hide_before.len() as int));
        thread_exit_table_hidden_steps_implies_partial_trace(steps.view(), start, hide_before.len() as int, pre, hidden, &hide_k, &hide_lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr,
            pagetable, hidden.len() as int);
        reveal(kernel_steps_prefix_unchanged);
    }
}
} // verus!
