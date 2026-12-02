use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
use super::super::syscall_new_thread::syscall_new_thread_helpers::create_thread_from_staged_page_merged;
#[cfg(verus_keep_ghost)]
use super::super::syscall_new_thread::syscall_new_thread_helpers::kernel_u_new_thread_changed;
use super::super::syscall_new_thread::syscall_new_thread_spec::*;
use super::super::syscall_new_thread::syscall_new_thread_trace::*;
use super::syscall_new_thread_with_endpoint_release_helpers::attach_endpoint_and_release_new_thread_locks;

verus! {
        pub(super) fn add_new_thread_with_endpoint(
            krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
            prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, sched_ptr: RwLockSchedulerPtr,
            ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx, process_lock_perm: Tracked<LockPerm>,
            current_thread_lock_perm: Tracked<LockPerm>, cpu_lock_perm: Tracked<LockPerm>, scheduler_lock_perm: Tracked<LockPerm>,
            endpoint_lock_perm: Tracked<LockPerm>, initial_regs: &Registers,
        )
            requires
                other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
                index_valid(NUM_CPUS, cpu_id),
                cpu_id == old(lctx).cpu_id(),
                old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
                edp_idx_valid(ep_idx),
                old(krnl).inv(),
                *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, ep_mp: old(krnl).ep_mp, sched_mp: old(krnl).sched_mp, ..old(steps).snapshot_k() }),
                old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
                old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
                old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
                old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
                old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
                old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
                old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).locking_thread() is None,
                old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
                old(krnl).ep_mp.unchanged_except(&old(steps).snapshot_k().ep_mp, ep_ptr),
                old(steps).snapshot_k().ep_mp.spec_index(ep_ptr).locking_thread() is None,
                old(lctx).kernel_view_locking_state() is Acquire,
                kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
                kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
                kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
                old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
                old(krnl).ctn_mp.dom().contains(ctn_ptr),
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
                cpu_lock_perm.view().state() is WriteLock,
                cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
                cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
                old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == false,
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running,
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(current_thrd_ptr),
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == ctn_ptr,
                old(krnl).ep_mp.dom().contains(ep_ptr),
                scheduler_lock_perm.view().state() is WriteLock,
                scheduler_lock_perm.view().thread_id() == old(lctx).thread_id(),
                scheduler_lock_perm.view().lock_id() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
                old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().scheduler == sched_ptr,
                endpoint_lock_perm.view().state() is WriteLock,
                endpoint_lock_perm.view().thread_id() == old(lctx).thread_id(),
                endpoint_lock_perm.view().lock_id() == old(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write),
                old(krnl).ep_mp.spec_index(ep_ptr).being_killed() == false,
                process_lock_perm.view().state() is WriteLock,
                process_lock_perm.view().thread_id() == old(lctx).thread_id(),
                process_lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
                old(krnl).prc_mp.spec_index(prc_ptr).being_killed() == false,
                old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
                old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container == ctn_ptr,
                current_thread_lock_perm.view().state() is WriteLock,
                current_thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
                current_thread_lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_proc == prc_ptr,
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container == ctn_ptr,
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_clean(),
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
                !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_clean(),
                old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 1,
                old(lctx).page_lock_map().dom().is_empty(),
                old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
                old(lctx).container_lock_map().dom().is_empty(),
                old(lctx).process_lock_map().dom() =~= set![prc_ptr],
                old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
                old(lctx).endpoint_lock_map().dom() =~= set![ep_ptr],
                old(lctx).scheduler_lock_map().dom() =~= set![(sched_ptr, cpu_id)],
                old(lctx).pcid_allocator_lock_map().dom().is_empty(),
                old(lctx).cpu_set_lock_map().dom().is_empty(),
                old(lctx).pagetable_lock_map().dom().is_empty(),
                old(lctx).pagetable_window_lock_map().dom().is_empty(),
                old(lctx).iommu_table_lock_map().dom().is_empty(),
                old(lctx).iommu_root_table_lock_map().dom().is_empty(),
                held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
                typed_lock_maps_aligned(old(krnl), old(lctx)),
            ensures
                crate::kernel::other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
                final(steps).view().len() == old(steps).view().len() + 2,
                final(lctx).cpu_id() == old(lctx).cpu_id(),
                typed_lock_maps_aligned(final(krnl), final(lctx)),
                final(lctx).no_locks_held(),
                final(steps).snapshot_k() == *final(krnl),
                final(krnl).inv(),
                new_thread_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, *initial_regs, Some(ep_idx), true),
                forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        {
            let tracked mut process_lock_perm = process_lock_perm.get();
            let tracked mut current_thread_lock_perm = current_thread_lock_perm.get();
            let tracked cpu_lock_perm = cpu_lock_perm.get();
            let tracked scheduler_lock_perm = scheduler_lock_perm.get();
            let tracked endpoint_lock_perm = endpoint_lock_perm.get();
            krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(Some(SyscallProgress::NewThread { regs: *initial_regs, endpoint_index: Some(ep_idx) })), Tracked(&*lctx), Tracked(&current_thread_lock_perm));
            proof {
                assert(steps.snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); };
                let ghost enter_lctx = *lctx;
                let ghost enter_before = steps.view();
                let ghost entered_k = *krnl;
                enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
                assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
                krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, current_thrd_ptr);
                kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, old(lctx).thread_id());
                assert(new_thread_trace_after_enter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, *initial_regs, Some(ep_idx))) by {
                    kernel_cpu_process_thread_endpoint_lock_modes_changed_implies_u_step(&old(steps).snapshot_k(), old(krnl), &enter_lctx, cpu_id, prc_ptr, current_thrd_ptr, Some(ep_ptr), true, None, false, None);
                    kernel_thread_syscall_progress_changed_implies_u_step(old(krnl), &entered_k, current_thrd_ptr);
                    new_thread_enter_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(entered_k), cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, Some(ep_ptr), *initial_regs, Some(ep_idx));
                    new_thread_trace_enter_step(&*steps, enter_before, kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(entered_k), cpu_id, *initial_regs, Some(ep_idx));
                };
            }
            let (pg_ptr, Tracked(page_lock_perm)) = allocate_free_4k_page(krnl, current_thrd_ptr, ctn_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(&current_thread_lock_perm));
            proof { new_thread_finish_step_pre_from_k(&*krnl, &*lctx, cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, Some(ep_ptr), *initial_regs, Some(ep_idx)); }

            let (new_thrd_ptr, Tracked(new_thread_lock_perm)) = create_thread_from_staged_page_merged(
                krnl, pg_ptr, prc_ptr, current_thrd_ptr, ctn_ptr, sched_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&page_lock_perm),
                Tracked(&process_lock_perm), Tracked(&current_thread_lock_perm), Tracked(&scheduler_lock_perm), initial_regs,
            );
            proof {
                assert({
                    ||| krnl.ep_mp.spec_index(ep_ptr).view().owning_container == ctn_ptr
                    ||| krnl.ctn_mp.spec_index(krnl.ep_mp.spec_index(ep_ptr).view().owning_container).view_ghost().subtree_set.view().contains(ctn_ptr)
                }) by { container_endpoint_wf_endpoint_at(krnl.ctn_mp, krnl.ep_mp, ep_ptr); container_thread_endpoint_wf_at(krnl.ctn_mp, krnl.thrd_mp, krnl.ep_mp, current_thrd_ptr, ep_idx); };
            }
            attach_endpoint_and_release_new_thread_locks(
                krnl, Tracked(&mut *lctx), Ghost(steps.snapshot_k()), cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, sched_ptr, new_thrd_ptr, ep_ptr,
                Ghost(ep_idx), Ghost(*initial_regs), Tracked(cpu_lock_perm), Tracked(process_lock_perm), Tracked(current_thread_lock_perm), Tracked(new_thread_lock_perm),
                Tracked(page_lock_perm), Tracked(scheduler_lock_perm), Tracked(endpoint_lock_perm),
            );
            proof {
                let ghost finish_k = steps.snapshot_k();
                let ghost finish_before = steps.view();
                assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
                steps.end_kernel_step_new_thread(&*krnl, &*lctx, prc_ptr, current_thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, *initial_regs, Some(ep_ptr), None);
                assert(new_thread_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
                    kernel_k_to_kernel_u(*krnl), cpu_id, *initial_regs, Some(ep_idx), true)) by {
                    kernel_new_thread_fields_and_unlocks_implies_u_step(&finish_k, &*krnl, cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, new_thrd_ptr, *initial_regs, Some(ep_ptr), None, None);
                    new_thread_finish_step_from_u(kernel_k_to_kernel_u(finish_k), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, new_thrd_ptr, Some(ep_ptr), *initial_regs, Some(ep_idx));
                    new_thread_trace_finish_step(&*steps, finish_before, old(steps).view().len() as int, kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(finish_k), kernel_k_to_kernel_u(*krnl), cpu_id, *initial_regs, Some(ep_idx));
                };
            }
        }
}
