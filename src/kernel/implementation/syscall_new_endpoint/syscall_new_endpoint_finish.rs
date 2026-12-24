use vstd::prelude::*;
use crate::*;
use super::syscall_new_endpoint_spec::*;
use super::syscall_new_endpoint_trace::*;

verus! {
/// Creates the endpoint on the staged page, releases the endpoint, the page, the thread, and the process, and ends the exit
/// step of the trace that starts at `start` on `pre`; then releases the container first and the cpu in the release step.
pub(super) fn finish_new_endpoint_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx, pg_ptr: PagePtr,
    Tracked(page_lock_perm): Tracked<LockPerm>, Tracked(container_lock_perm): Tracked<LockPerm>, Tracked(process_lock_perm): Tracked<LockPerm>,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
)
    requires
        0 <= start <= old(steps).view().len(),
        new_endpoint_trace_after_enter(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, edp_idx),
        old(steps).snapshot_k() == *old(krnl),
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        edp_idx_valid(edp_idx),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed() == false,
        old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().prc_depth)),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        container_lock_perm.state() is WriteLock && container_lock_perm.thread_id() == old(lctx).thread_id(),
        container_lock_perm.token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        old(krnl).prc_mp.spec_index(prc_ptr).being_killed() == false,
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
        process_lock_perm.state() is WriteLock && process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::NewEndpoint { edp_idx }),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.spec_index(edp_idx) is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view() =~= Set::<PagePtr>::empty().insert(pg_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_2m.view().len() == 0,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view().len() == 0,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 1,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        page_ptr_valid(pg_ptr),
        !old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().being_killed(),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write),
        page_lock_perm.state() is WriteLock && page_lock_perm.thread_id() == old(lctx).thread_id(),
        page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(pg_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
    ensures
        final(steps).view().len() == old(steps).view().len() + 2,
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        new_endpoint_syscall_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, RetValueType::Success),
        second_section_state(final(steps).view().subrange(start, final(steps).view().len() as int), pre) == old(steps).view()[start + 1].old_u,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
{
    let pg_idx = page_ptr2page_index(pg_ptr);
    proof { new_endpoint_exit_step_pre_from_k(&*krnl, &*lctx, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, edp_idx); }
    let Tracked(endpoint_lock_perm) = create_endpoint_from_staged_page(
        krnl, pg_ptr, ctn_ptr, thrd_ptr, edp_idx, Tracked(&mut *lctx), Tracked(&page_lock_perm), Tracked(&container_lock_perm), Tracked(&thread_lock_perm),
    );
    krnl.wunlock_endpoint(pg_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_lock_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
    let ghost finish_k = steps.snapshot_k();
    let ghost finish_before = steps.view();
    let ghost exited_k = *krnl;
    proof {
        let exit_lctx = *lctx;
        assert(kernel_new_endpoint_fields(&finish_k, krnl, ctn_ptr, thrd_ptr, edp_idx, pg_ptr, None)) by {
            reveal(kernel_new_endpoint_fields); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
        };
        kernel_new_endpoint_fields_and_process_thread_unlocks_implies_u_step(&finish_k, &*krnl, ctn_ptr, prc_ptr, thrd_ptr, edp_idx, pg_ptr);
        new_endpoint_exit_step_from_u(kernel_k_to_kernel_u(finish_k), kernel_k_to_kernel_u(*krnl), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, edp_idx, pg_ptr);
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        assert(exit_lctx.cpu_lock_map().dom().contains(cpu_id) && exit_lctx.container_lock_map().dom().contains(ctn_ptr));
        assert(krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
        krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
        process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
    }
    let ghost release_k = *krnl;
    krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&release_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&release_k, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
        new_endpoint_trace_exit_step(&*steps, finish_before, start, pre, kernel_k_to_kernel_u(finish_k), kernel_k_to_kernel_u(exited_k), kernel_k_to_kernel_u(release_k),
            kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx);
    }
}
} // verus!
