use vstd::prelude::*;
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept};
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_call_trace::*;
use super::syscall_ipc_reply_spec::*;
use super::syscall_ipc_reply_trace::*;

verus! {
    /// Under the reply's cpu and running-thread locks, held since the entry snapshot `entry_lctx` was aligned with and unchanged since
    /// `held_k`, and the lock of the dangling caller taken after `held_k`: take the dangling thread over and mark the running thread's
    /// progress `ReplyDangling`; reclaim the dangling thread and the killed callers it takes over; then clear the progress and release
    /// the cpu and the running thread, one step per change.
    fn ipc_reply_wake_dangling_caller(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
        thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, Ghost(entry_lctx): Ghost<LocalContext>, Ghost(held_k): Ghost<KernelK>,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    )
        requires
            other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).inv(),
            old(lctx).kernel_view_locking_state() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(steps).snapshot_k().inv(),
            typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
            held_k == (KernelK { cpu_arr: held_k.cpu_arr, cpu_op: held_k.cpu_op, thrd_mp: held_k.thrd_mp, ..old(steps).snapshot_k() }),
            held_k.cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            held_k.cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            held_k.cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
            held_k.cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
            held_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
            wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), held_k.thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_lock_perm),
            *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..held_k }),
            old(krnl).thrd_mp.unchanged_except(&held_k.thrd_mp, caller_ptr),
            wlock_ensures(held_k.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), held_k.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_lock_perm),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.lock_id() }),
            !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
            old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            caller_ptr != thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_container == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).endpoint_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).kernel_view_locking_state() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ({
                let n = old(steps).view().len() as int;
                let trace = final(steps).view();
                let last = trace.len() - 1;
                &&& trace.len() >= n + 3
                &&& trace[n].old_u == kernel_k_to_kernel_u(old(steps).snapshot_k())
                &&& ipc_reply_wake_dangling_caller_step_pre(trace[n].old_u, cpu_id)
                &&& ipc_reply_dangling_caller_taken_over_step(trace[n].old_u, trace[n].new_u, cpu_id)
                &&& forall|j: int| #![trigger trace[j]] n < j < last ==> ipc_reply_dangling_caller_held_step_pre(trace[j].old_u, cpu_id)
                    && killed_thread_reclaim_within_container(trace[j].old_u, trace[j].new_u, cpu_id, trace[j].old_u.thread_map[trace[j].old_u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container)
                &&& ipc_reply_dangling_caller_held_step_pre(trace[last].old_u, cpu_id)
                &&& ipc_reply_dangling_caller_released_step(trace[last].old_u, trace[last].new_u, cpu_id)
                &&& trace[last].new_u == kernel_k_to_kernel_u(*final(krnl))
            }),
    {
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        proof { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); }
        take_over_dangling_caller(krnl, Tracked(&mut *lctx), thrd_ptr, caller_ptr, Tracked(&thread_lock_perm), Tracked(&caller_lock_perm));
        let ghost taken_k = *krnl;
        krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::ReplyDangling { caller: caller_ptr })), Tracked(&*lctx), Tracked(&thread_lock_perm));
        proof {
            let pre_k = steps.snapshot_k();
            kernel_cpu_thread_lock_states_changed_implies_u_step(&pre_k, &held_k, &entry_lctx, cpu_id, thrd_ptr, None);
            kernel_dangling_caller_taken_over_implies_u_step(&held_k, &taken_k, thrd_ptr, caller_ptr, None, cpu_id);
            kernel_thread_syscall_progress_changed_implies_u_step(&taken_k, &*krnl, thrd_ptr);
            ipc_reply_wake_dangling_caller_step_pre_from_k(&pre_k, cpu_id, prc_ptr, thrd_ptr, caller_ptr);
            ipc_reply_wake_dangling_caller_taken_over_step_from_u(kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(held_k), kernel_k_to_kernel_u(taken_k), kernel_k_to_kernel_u(*krnl), cpu_id,
                thrd_ptr, caller_ptr);
            assert(kernel_thread_state_changed(&pre_k, &*krnl, caller_ptr)) by { reveal(kernel_thread_state_changed); };
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            krnl.kernel_step_boundary_thread_state_changed(&mut *lctx, &mut *steps, caller_ptr, ThreadState::DANGLING, ThreadState::KILLED);
        }
        let ghost reclaim_k = *krnl;
        let ghost reclaim_lctx = *lctx;
        let ghost reclaim_before = steps.view();
        proof {
            process_cpu_wf_at(reclaim_k.prc_mp, reclaim_k.cpu_arr, cpu_id);
            ipc_reply_dangling_caller_held_step_pre_from_k(&reclaim_k, &reclaim_lctx, cpu_id, prc_ptr, thrd_ptr);
        }
        reclaim_killed_thread_chain(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, caller_ptr, Tracked(caller_lock_perm));
        let ghost release_k = *krnl;
        let ghost release_lctx = *lctx;
        let ghost release_before = steps.view();
        proof {
            process_cpu_wf_at(release_k.prc_mp, release_k.cpu_arr, cpu_id);
            ipc_reply_dangling_caller_held_step_pre_from_k(&release_k, &release_lctx, cpu_id, prc_ptr, thrd_ptr);
            reclaim_steps_keep_running_thread_implies_dangling_held_reclaim_steps(release_before, reclaim_before.len() as int, kernel_k_to_kernel_u(reclaim_k), cpu_id,
                reclaim_k.thrd_mp.spec_index(caller_ptr).view().owning_container);
        }
        krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_lock_perm));
        let ghost cleared_k = *krnl;
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, thrd_ptr);
            kernel_thread_syscall_progress_changed_implies_u_step(&release_k, &cleared_k, thrd_ptr);
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&cleared_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            kernel_cpu_and_thread_unlocked_implies_u_step(&cleared_k, &*krnl, cpu_id, thrd_ptr);
            ipc_reply_dangling_caller_released_step_from_u(kernel_k_to_kernel_u(release_k), kernel_k_to_kernel_u(cleared_k), kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr,
                krnl.cpu_op.view().view()[cpu_id as int]);
            assert(release_before[reclaim_before.len() - 1] == reclaim_before[reclaim_before.len() - 1]) by { kernel_steps_prefix_unchanged_index(reclaim_before, release_before, reclaim_before.len() - 1); };
        }
    }

    /// Under the reply's cpu and running-thread locks, held since the entry snapshot `entry_lctx` was aligned with, with the recorded
    /// caller `caller_ptr`: reject a killed caller, reclaim the dangling thread of a killed caller and fail with `ErrorIpcCallerKilled`,
    /// or schedule the live caller on shard `cpu_id` of its container's scheduler with the reply result of `payload` for it and keep running.
    fn ipc_reply_wake_entry_locked(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, payload: IPCPayLoad,
        prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, Ghost(entry_lctx): Ghost<LocalContext>,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            payload is Empty || payload is Usize,
            old(krnl).inv(),
            old(lctx).kernel_view_locking_state() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(steps).snapshot_k().inv(),
            typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.lock_id() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
            old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
            wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), old(krnl).thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_lock_perm),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).endpoint_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).kernel_view_locking_state() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ipc_reply_wake_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, payload, ret),
            ipc_rejection(ret) == ipc_reply_wake_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
            ret is Success || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled,
    {
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        let ghost held_k = *krnl;
        proof { thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr); }
        let caller_res = krnl.wlock_reply_waiting_caller_unless_killed(caller_ptr, Tracked(&mut *lctx));
        if caller_res.is_none() {
            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            }
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl); };
                ipc_reply_wake_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, Some(RetValueType::ErrorIpcPeerKilled));
                ipc_reply_wake_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, payload,
                    RetValueType::ErrorIpcPeerKilled);
            }
            return RetValueType::ErrorIpcPeerKilled;
        }
        let Tracked(caller_lock_perm) = caller_res.unwrap();
        proof {
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, caller_ptr); ipc_reply_wake_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, None);
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        let caller_ref = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
        let (caller_dangling, caller_in_interrupt) = match caller_ref.state {
            ThreadState::DANGLING => (true, false),
            ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
            _ => (false, false),
        };
        let ctn_ptr = caller_ref.owning_container;
        if caller_dangling {
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            ipc_reply_wake_dangling_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, caller_ptr, Ghost(entry_lctx), Ghost(held_k),
                Tracked(cpu_lock_perm), Tracked(thread_lock_perm), Tracked(caller_lock_perm));
            proof { ipc_reply_wake_trace_from_dangling(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, payload); }
            return RetValueType::ErrorIpcCallerKilled;
        }
        let result = if caller_in_interrupt {
            match payload { IPCPayLoad::Usize { .. } => RetValueType::EndThread, _ => RetValueType::ResumeUnchanged, }
        } else {
            match payload { IPCPayLoad::Usize { value } => RetValueType::SuccessUsize { value }, _ => RetValueType::Success, }
        };
        wake_waiting_reply_caller(krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, thrd_ptr, caller_ptr, result, Tracked(&thread_lock_perm), Tracked(caller_lock_perm));
        let ghost woken_k = *krnl;
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_thread_state_changed(&steps.snapshot_k(), &*krnl, caller_ptr)) by { reveal(kernel_thread_state_changed); };
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_thread_state_changed(&*krnl, &*lctx, caller_ptr, old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).view().state, ThreadState::SCHEDULED { cpu_id });
            kernel_cpu_thread_lock_states_changed_implies_u_step(&old(steps).snapshot_k(), &held_k, &entry_lctx, cpu_id, thrd_ptr, None);
            kernel_caller_woken_implies_u_step(&held_k, &woken_k, cpu_id, thrd_ptr, caller_ptr, result);
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&woken_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            kernel_cpu_and_thread_unlocked_implies_u_step(&woken_k, &*krnl, cpu_id, thrd_ptr);
            ipc_reply_wake_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, prc_ptr, thrd_ptr, caller_ptr);
            ipc_reply_wake_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(held_k), kernel_k_to_kernel_u(woken_k), kernel_k_to_kernel_u(*krnl), cpu_id,
                thrd_ptr, caller_ptr, old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).view().state, payload);
            ipc_reply_wake_trace_wake_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, payload);
        }
        RetValueType::Success
    }

    /// `reply()` / `reply_usize(v)`: reply `payload` to the recorded caller by scheduling it on shard `cpu_id` of its container's
    /// scheduler and keep running; reclaim the dangling thread of a killed caller and fail with `ErrorIpcCallerKilled`; otherwise
    /// stutter with the rejection.
    pub fn syscall_reply(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, payload: IPCPayLoad) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            payload is Empty || payload is Usize,
            old(krnl).inv(),
            old(lctx).kernel_view_locking_state() is Acquire,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).kernel_view_locking_state() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            !(ret is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ipc_reply_wake_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, payload, ret),
            ipc_rejection(ret) == ipc_reply_wake_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id),
            ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled,
    {
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        let ghost entry_lctx = *lctx;
        let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
        if cpu_lock_res.is_none() {
            proof {
                ipc_reply_wake_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::CpuIdle));
                ipc_reply_wake_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, payload, RetValueType::CpuIdle);
            }
            return RetValueType::CpuIdle;
        }
        let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
        let cpu_ref = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
        let prc_ptr = cpu_ref.current_process().unwrap();
        let thrd_ptr = cpu_ref.current_thread().unwrap();
        proof {
            process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
            process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        }
        let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
        if thread_res.is_none() {
            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            }
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            release_cpu_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Tracked(cpu_lock_perm));
            proof {
                assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(thrd_ptr), None, None); };
                ipc_reply_wake_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorThreadKilled));
                ipc_reply_wake_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, payload, RetValueType::ErrorThreadKilled);
            }
            return RetValueType::ErrorThreadKilled;
        }
        let Tracked(thread_lock_perm) = thread_res.unwrap();
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        let caller = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm)).caller;
        let caller_ptr = match caller {
            Some(caller_ptr) => caller_ptr,
            None => {
                proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
                proof {
                    assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
                    assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(thrd_ptr), None, None); };
                    ipc_reply_wake_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorReplyOutOfPhase));
                    ipc_reply_wake_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, payload,
                        RetValueType::ErrorReplyOutOfPhase);
                }
                return RetValueType::ErrorReplyOutOfPhase;
            },
        };
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        ipc_reply_wake_entry_locked(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, payload, prc_ptr, thrd_ptr, caller_ptr, Ghost(entry_lctx),
            Tracked(cpu_lock_perm), Tracked(thread_lock_perm))
    }
} // verus!
