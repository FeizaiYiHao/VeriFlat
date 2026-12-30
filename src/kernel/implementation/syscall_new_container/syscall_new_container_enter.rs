// Module group: `syscall_new_container_enter`, `syscall_new_container_commit_share`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::*;
use super::syscall_new_container_spec::*;
use super::syscall_new_container_trace::*;
use super::syscall_new_container_share::{create_new_container_root_thread_and_finish, share_new_container_range};

// ---- syscall_new_container_enter.rs ----
verus! {
/// Records the new-container progress on the caller thread and ends the enter step, after the container lock step recorded at
/// `start` from `pre`.
pub(super) fn enter_new_container_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, caller_cpu_id: CpuId,
    parent_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot,
    source_range: &VaRange4k, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, parent_cpu_set: RwLockCpuSetPtr,
    endpoint: Option<RwLockEndpointPtr>, edp_idx: EndpointIdx, Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Ghost(regs): Ghost<Registers>, Ghost(uses_fp): Ghost<bool>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
)
    requires
        index_valid(NUM_CPUS, caller_cpu_id),
        0 <= start && start + 1 == old(steps).view().len(),
        old(steps).view()[start].old_u == pre,
        container_lock_step_pre(pre, caller_cpu_id),
        container_lock_step(pre, old(steps).view()[start].new_u, caller_cpu_id),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp,
            thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp, pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, cpu_set_mp: old(krnl).cpu_set_mp, ..old(steps).snapshot_k() }),
        match endpoint { Some(e) => old(krnl).edp_mp.unchanged_except(&old(steps).snapshot_k().edp_mp, e), None => old(krnl).edp_mp == old(steps).snapshot_k().edp_mp },
        endpoint is Some ==> old(steps).snapshot_k().edp_mp.spec_index(endpoint->Some_0).locking_thread() is None,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, caller_cpu_id),
        old(krnl).cpu_op == old(steps).snapshot_k().cpu_op,
        old(steps).snapshot_k().cpu_op.view().view()[caller_cpu_id as int] is InStep,
        old(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, parent_ctn_ptr),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, parent_prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, source_pagetable_ptr),
        old(krnl).pt_lower.view() =~= old(steps).snapshot_k().pt_lower.view().insert(source_pagetable_ptr, old(krnl).pt_lower.view().spec_index(source_pagetable_ptr)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range, caller_cpu_id),
        pagetable_range_windows_unlocked(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range),
        old(steps).snapshot_k().cpu_arr.spec_index(caller_cpu_id).value.wlocked_by_thread(caller_cpu_id),
        old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).wlocked_by_thread(caller_cpu_id),
        old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(steps).snapshot_k().prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        old(steps).snapshot_k().prc_mp.spec_index(parent_prc_ptr).locking_thread() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
        !(old(steps).snapshot_k().pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Write),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).lock_state_u() == old(steps).snapshot_k().pt_mp.spec_index(source_pagetable_ptr).lock_state_u().with_reader(caller_cpu_id),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().state == CpuState::Running,
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &KernelK { cpu_set_mp: old(steps).snapshot_k().cpu_set_mp, ..*old(krnl) }),
        old(krnl).cpu_set_mp.unchanged_except(&old(steps).snapshot_k().cpu_set_mp, parent_cpu_set),
        old(steps).snapshot_k().cpu_set_mp.spec_index(parent_cpu_set).locking_thread() is None,
        !old(steps).snapshot_k().cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !old(krnl).cpu_set_mp.spec_index(parent_cpu_set).being_killed(),
        caller_cpu_id == old(lctx).cpu_id(),
        process_quota_4k <= funding_page_count,
        funding_page_count <= usize::MAX - 9 - 3 * source_range.len,
        source_range.wf(),
        source_range.len > 0,
        source_range.len <= (usize::MAX - 9) / 3,
        index_valid(NUM_CPUS, transfer_cpu_id),
        old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off,
        old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == parent_ctn_ptr,
        transfer_cpu_id != caller_cpu_id,
        old(krnl).cpu_set_mp.dom().contains(parent_cpu_set),
        old(krnl).cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set == parent_cpu_set,
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), parent_cpu_set, TypedLockMode::Write),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).is_io
        },
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            &&& edp_idx_valid(edp_idx)
            &&& old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf()
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == endpoint
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& old(krnl).edp_mp.spec_index(edp_ptr).is_init()
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& !old(krnl).edp_mp.spec_index(edp_ptr).being_killed()
            &&& old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((current_thrd_ptr, edp_idx))
        },
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom() =~= set![parent_cpu_set],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().owning_ctn == parent_ctn_ptr,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().zombie,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Zombie,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == source_pagetable_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 9 + funding_page_count + 3 * source_range.len,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_2m >= 2,
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view().len() == old(steps).view().len() + 1,
        final(steps).view().last().old_u == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        new_container_trace_after_enter(final(steps).view().subrange(start, final(steps).view().len() as int), pre, caller_cpu_id,
            *source_range, funding_page_count, process_quota_4k, transfer_cpu_id, regs, uses_fp, if endpoint is Some { Some(edp_idx) } else { None }),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(krnl)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_lock() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_lock(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().is_init() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().is_init(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_rodata(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().control() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[caller_cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[caller_cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        final(krnl).prc_mp.dom().contains(parent_prc_ptr),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).is_init() == old(krnl).prc_mp.spec_index(parent_prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).control() == old(krnl).prc_mp.spec_index(parent_prc_ptr).control(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(parent_prc_ptr).view().uppertree_seq,
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
            syscall_progress: Ghost(Some(SyscallProgress::NewContainer(NewContainerProgress {
                range: *source_range, funding: funding_page_count, prc_quota: process_quota_4k, transfer_cpu_id, regs, uses_fp,
                edp_idx: if endpoint is Some { Some(edp_idx) } else { None }, child_ctn: None,
            }))),
            ..old(krnl).thrd_mp.spec_index(current_thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        final(krnl).cpu_set_mp.dom().contains(parent_cpu_set),
        final(krnl).cpu_set_mp.spec_index(parent_cpu_set) == old(krnl).cpu_set_mp.spec_index(parent_cpu_set),
        endpoint is Some ==> final(krnl).edp_mp.dom().contains(endpoint->Some_0) && final(krnl).edp_mp.spec_index(endpoint->Some_0) == old(krnl).edp_mp.spec_index(endpoint->Some_0),
{
    let ghost endpoint_index_opt: Option<EndpointIdx> = if endpoint is Some { Some(edp_idx) } else { None };
    let ghost record = NewContainerProgress {
        range: *source_range, funding: funding_page_count, prc_quota: process_quota_4k, transfer_cpu_id, regs, uses_fp,
        edp_idx: endpoint_index_opt, child_ctn: None,
    };
    let ghost progress = SyscallProgress::NewContainer(record);
    krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(Some(progress)), Tracked(&*lctx), Tracked(current_thread_lock_perm));
    proof {
        let ghost entered_k = *krnl;
        assert(steps.snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); };
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, current_thrd_ptr);
        assert(new_container_trace_after_enter(steps.view().subrange(start, steps.view().len() as int), pre, caller_cpu_id,
            *source_range, funding_page_count, process_quota_4k, transfer_cpu_id, regs, uses_fp, endpoint_index_opt)) by {
            let snap = old(steps).snapshot_k();
            kernel_cpu_projection_at(&snap, caller_cpu_id); kernel_container_projection_at(&snap, parent_ctn_ptr); kernel_process_projection_at(&snap, parent_prc_ptr);
            cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, caller_cpu_id);
            process_thread_wf_thread_at(old(krnl).prc_mp, old(krnl).thrd_mp, current_thrd_ptr); thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr,
                caller_cpu_id); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
            kernel_cpu_process_thread_endpoint_wlocked_pagetable_rlocked_implies_u_step(&old(steps).snapshot_k(), old(krnl), old(lctx), caller_cpu_id, parent_prc_ptr,
                current_thrd_ptr, endpoint, Some(parent_ctn_ptr), Some(KernelK { cpu_set_mp: old(steps).snapshot_k().cpu_set_mp, ..*old(krnl) }), None);
            kernel_thread_syscall_progress_changed_implies_u_step(old(krnl), &entered_k, current_thrd_ptr);
            new_container_enter_step_from_u(old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(entered_k), old(krnl), caller_cpu_id, parent_prc_ptr,
                current_thrd_ptr, parent_ctn_ptr, endpoint, *source_range, funding_page_count, process_quota_4k, transfer_cpu_id, regs, uses_fp, endpoint_index_opt,
                whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks,
                whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks);
            new_container_trace_enter_step(&*steps, old(steps).view(), start, pre, old(steps).snapshot_u(), kernel_k_to_kernel_u(entered_k), caller_cpu_id, *source_range,
                funding_page_count, process_quota_4k, transfer_cpu_id, regs, uses_fp, endpoint_index_opt);
        };
    }
}
} // verus!

// ---- syscall_new_container_commit_share.rs ----
verus! {
/// Shares the parent's range into the published child and finishes the call: the share steps, the finish step, the child
/// release step, and the container release step after the partial trace that starts at `start`.
pub(super) fn commit_new_container_share_and_finish(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, caller_cpu_id: CpuId,
    source_range: &VaRange4k, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr,
    child_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot,
    child_pagetable_ptr: RwLockPageTableRoot, child_allocator_4k_ptr: RwLockPageAllocatorPtr, child_sched_ptr: RwLockSchedulerPtr,
    thread_pg_ptr: PagePtr, endpoint: Option<RwLockEndpointPtr>, edp_idx: EndpointIdx, caller_cpu_lock_perm: Tracked<LockPerm>,
    parent_container_lock_perm: Tracked<LockPerm>, child_container_lock_perm: Tracked<LockPerm>, parent_process_lock_perm: Tracked<LockPerm>,
    child_process_lock_perm: Tracked<LockPerm>, current_thread_lock_perm: Tracked<LockPerm>, source_pagetable_lock_perm: Tracked<LockPerm>,
    child_pagetable_lock_perm: Tracked<LockPerm>, thread_page_lock_perm: Tracked<LockPerm>, endpoint_lock_perm: Tracked<Option<LockPerm>>,
    initial_regs: &Registers, uses_fp: bool, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(record): Ghost<NewContainerProgress>,
    Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>, Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
) -> (new_thrd_ptr: RwLockThreadPtr)
    requires
        0 <= start <= old(steps).view().len(),
        new_container_trace_after_publish(old(steps).view().subrange(start, old(steps).view().len() as int), pre, caller_cpu_id, *source_range, record.funding,
            record.prc_quota, record.transfer_cpu_id, *initial_regs, uses_fp, record.edp_idx),
        record.range == *source_range,
        record.regs == *initial_regs,
        record.uses_fp == uses_fp,
        record.edp_idx == if endpoint is Some { Some(edp_idx) } else { None },
        old(steps).snapshot_k() == *old(krnl),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().children.view().len() > 0,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().children.view().last() == child_ctn_ptr,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, caller_cpu_id),
        caller_cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[caller_cpu_id as int] is InStep,
        page_ptr_valid(thread_pg_ptr),
        parent_ctn_ptr != child_ctn_ptr,
        source_pagetable_ptr != child_pagetable_ptr,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thread_pg_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            &&& edp_idx_valid(edp_idx)
            &&& old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& old(krnl).edp_mp.spec_index(edp_ptr).is_init()
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& !old(krnl).edp_mp.spec_index(edp_ptr).being_killed()
            &&& old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((current_thrd_ptr, edp_idx))
            &&& endpoint_lock_perm.view() is Some
            &&& endpoint_lock_perm.view()->Some_0.state() is WriteLock
            &&& endpoint_lock_perm.view()->Some_0.thread_id() == old(lctx).thread_id()
            &&& endpoint_lock_perm.view()->Some_0.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
        },
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        caller_cpu_lock_perm.view().state() is WriteLock,
        caller_cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        caller_cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(thread_pg_ptr), TypedLockMode::Write),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().owning_ctn == child_ctn_ptr,
        thread_page_lock_perm.view().state() is WriteLock,
        thread_page_lock_perm.view().thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().parent == Some(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().allc_ptr_4k == child_allocator_4k_ptr,
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().sched_ptr == child_sched_ptr,
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq.view() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().push(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().root_prc == child_prc_ptr,
        parent_container_lock_perm.view().state() is WriteLock,
        parent_container_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_container_lock_perm.view().token() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        child_container_lock_perm.view().state() is WriteLock,
        child_container_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_container_lock_perm.view().token() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Zombie,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr,
        !old(krnl).prc_mp.spec_index(child_prc_ptr).being_killed(),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Creating,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().owning_ctn == child_ctn_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().pt_ptr == child_pagetable_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().it_ptr is None,
        parent_process_lock_perm.view().state() is WriteLock,
        parent_process_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_process_lock_perm.view().token() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread()->Write_lock_id,
        child_process_lock_perm.view().state() is WriteLock,
        child_process_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_process_lock_perm.view().token() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == source_pagetable_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![thread_pg_ptr],
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k {
            source_range: *source_range, target_range: *source_range, shared: 0,
            directory: Map4kDirectory::None, origin: Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child_ctn_ptr), ..record }),
        }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 1 + 3 * source_range.len,
        current_thread_lock_perm.view().state() is WriteLock,
        current_thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        old(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        source_pagetable_lock_perm.view().state() is ReadLock,
        source_pagetable_lock_perm.view().thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.view().token()),
        child_pagetable_lock_perm.view().state() is WriteLock,
        child_pagetable_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_pagetable_lock_perm.view().token() == old(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).is_empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        source_range.wf(),
        source_range.len > 0,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        entry_k.pt_mp.dom().contains(source_pagetable_ptr),
        whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).wf(),
        entry_k.pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).is_io
        },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger source_window_perms.dom().contains(w)] source_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(entry_lctx.pagetable_window_lock_map(), (source_pagetable_ptr, w), TypedLockMode::Write)
            &&& source_window_perms.index(w).state() is WriteLock
            &&& source_window_perms.index(w).thread_id() == entry_lctx.thread_id()
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: source_window_perms.index(w).thread_id(), lock_id: source_window_perms.index(w).token() })
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_leaves_present(w)
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.window_stale_cpus.dom().contains((
                whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable_ptr && source_window_perms.dom().contains(w)),
        held_pagetable_windows_unchanged(entry_k.pt_mp, entry_k.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &entry_lctx),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == entry_k.pt_mp.spec_index(source_pagetable_ptr).view(),
        old(lctx).pagetable_window_lock_map() == entry_lctx.pagetable_window_lock_map(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
    ensures
        old(steps).view().len() as int + source_range.len as int + 3 <= final(steps).view().len() as int,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_container_commit_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, caller_cpu_id, *source_range, record.funding,
            record.prc_quota, record.transfer_cpu_id, *initial_regs, uses_fp, record.edp_idx),
        final(steps).view().last().new_u == kernel_k_to_kernel_u(*final(krnl)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
{
    let tracked parent_container_lock_perm = parent_container_lock_perm.get();
    let tracked child_container_lock_perm = child_container_lock_perm.get();
    let tracked current_thread_lock_perm = current_thread_lock_perm.get();
    let tracked source_pagetable_lock_perm = source_pagetable_lock_perm.get();
    let tracked child_pagetable_lock_perm = child_pagetable_lock_perm.get();
    let tracked endpoint_lock_perm = endpoint_lock_perm.get();
    let ghost share_before = steps.view();
    let Tracked(child_window_perms) = share_new_container_range(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), caller_cpu_id, source_range, parent_ctn_ptr, child_ctn_ptr,
        parent_prc_ptr, child_prc_ptr, current_thrd_ptr, source_pagetable_ptr, child_pagetable_ptr, child_allocator_4k_ptr, thread_pg_ptr,
        Tracked(&parent_container_lock_perm), Tracked(&child_container_lock_perm), Tracked(&current_thread_lock_perm),
        Tracked(&source_pagetable_lock_perm), Tracked(&child_pagetable_lock_perm), Ghost(record), Ghost(entry_k), Ghost(entry_lctx),
    );
    proof {
        assert(new_container_trace_after_share(steps.view(), start, pre, caller_cpu_id, *source_range, record.funding, record.prc_quota, record.transfer_cpu_id,
            *initial_regs, uses_fp, record.edp_idx)) by {
            new_container_trace_share_steps(&*steps, share_before, start, pre, caller_cpu_id, *source_range, record.funding, record.prc_quota,
                record.transfer_cpu_id, *initial_regs, uses_fp, record.edp_idx);
        };
        assert(krnl.cpu_op.view().view()[caller_cpu_id as int] is InStep) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, caller_cpu_id); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, caller_cpu_id); };
        if let Some(edp_ptr) = endpoint {
            assert({
                &&& krnl.edp_mp.dom().contains(edp_ptr)
                &&& krnl.edp_mp.spec_index(edp_ptr).is_init()
                &&& typed_lock_map_contains_mode(lctx.endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
                &&& !krnl.edp_mp.spec_index(edp_ptr).being_killed()
                &&& krnl.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((current_thrd_ptr, edp_idx))
                &&& endpoint_lock_perm->Some_0.token() == krnl.edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
            }) by { endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); };
            assert(krnl.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf() && krnl.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr)) by {
                thread_endpoint_descriptors_wf_endpoint_at(krnl.thrd_mp, krnl.edp_mp, edp_ptr, current_thrd_ptr, edp_idx);
            };
        }
    }
    let ghost finish_before = steps.view();
    let new_thrd_ptr = create_new_container_root_thread_and_finish(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), caller_cpu_id, parent_ctn_ptr, child_ctn_ptr, parent_prc_ptr,
        child_prc_ptr, current_thrd_ptr, source_pagetable_ptr, child_pagetable_ptr, child_sched_ptr, thread_pg_ptr, endpoint, edp_idx,
        caller_cpu_lock_perm, Tracked(parent_container_lock_perm), Tracked(child_container_lock_perm), parent_process_lock_perm,
        child_process_lock_perm, Tracked(current_thread_lock_perm), Tracked(source_pagetable_lock_perm), Tracked(child_pagetable_lock_perm),
        thread_page_lock_perm, Tracked(endpoint_lock_perm), initial_regs, uses_fp, source_range, Tracked(source_window_perms), Tracked(child_window_perms), Ghost(entry_k),
        Ghost(entry_lctx),
    );
    proof {
        assert(new_container_commit_trace(steps.view().subrange(start, steps.view().len() as int), pre, caller_cpu_id, *source_range, record.funding,
            record.prc_quota, record.transfer_cpu_id, *initial_regs, uses_fp, record.edp_idx)) by {
            new_container_trace_finish_steps(steps.view(), finish_before, start, pre, caller_cpu_id, *source_range, record.funding, record.prc_quota,
                record.transfer_cpu_id, *initial_regs, uses_fp, record.edp_idx);
        };
    }
    new_thrd_ptr
}
}
