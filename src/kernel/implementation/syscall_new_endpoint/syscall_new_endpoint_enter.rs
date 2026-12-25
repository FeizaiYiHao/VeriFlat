use vstd::prelude::*;
use crate::*;
use super::syscall_new_endpoint_spec::*;
use super::syscall_new_endpoint_trace::*;

verus! {
/// Records the new-endpoint progress on the caller thread and ends the enter step, the second step of the trace that starts
/// at `start` on `pre` with the container lock step.
pub(super) fn enter_new_endpoint_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        edp_idx_valid(edp_idx),
        old(krnl).inv(),
        0 <= start && old(steps).view().len() == start + 1,
        old(steps).view()[start].old_u == pre,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, old(steps).view()[start].new_u, cpu_id),
        *old(krnl) == (KernelK { prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        old(krnl).ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).locking_thread() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed() == false,
        old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        !old(krnl).ctn_mp.spec_index(ctn_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).being_killed() == false,
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 1,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.spec_index(edp_idx) is None,
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view().len() == old(steps).view().len() + 1,
        new_endpoint_trace_after_enter(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, edp_idx),
        final(steps).view()[start + 1].old_u == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        final(steps).snapshot_k() == *final(krnl),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_lock() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_lock(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).is_init() == old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            syscall_progress: Ghost(Some(SyscallProgress::NewEndpoint { edp_idx })), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
{
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::NewEndpoint { edp_idx })), Tracked(&*lctx), Tracked(thread_lock_perm));
    proof {
        assert(steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); };
        let ghost entered_k = *krnl;
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(new_endpoint_trace_after_enter(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, edp_idx)
            && steps.view()[start + 1].old_u == kernel_k_to_kernel_u(old(steps).snapshot_k())) by {
            let snap = old(steps).snapshot_k();
            kernel_cpu_process_thread_endpoint_lock_modes_changed_implies_u_step(&snap, old(krnl), old(lctx), cpu_id, prc_ptr, thrd_ptr, None, true, None, false, None);
            kernel_thread_syscall_progress_changed_implies_u_step(old(krnl), &entered_k, thrd_ptr);
            kernel_cpu_and_container_held_implies_u_cpu_and_container_held(&snap, cpu_id, ctn_ptr);
            kernel_cpu_projection_at(&snap, cpu_id); kernel_container_projection_at(&snap, ctn_ptr); cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id);
            new_endpoint_enter_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(entered_k), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, edp_idx);
            new_endpoint_trace_enter_step(&*steps, old(steps).view(), start, pre, kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(entered_k), cpu_id, edp_idx);
        };
    }
}
} // verus!
