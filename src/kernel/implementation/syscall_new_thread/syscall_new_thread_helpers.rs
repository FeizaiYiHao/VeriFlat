use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::other_threads_holdings_kept;
use super::syscall_new_thread_spec::*;
use super::syscall_new_thread_trace::*;
use super::syscall_new_thread_enter::enter_new_thread_commit;
use super::syscall_new_thread_finish::finish_new_thread_commit;
#[cfg(feature = "split-crates")]
pub use veriflat_kernel_core::{create_thread_from_staged_page_merged, kernel_u_new_thread_changed};
#[cfg(not(feature = "split-crates"))]
pub use crate::kernel::implementation::create_thread_from_staged_page::create_thread_from_staged_page_merged;
#[cfg(all(not(feature = "split-crates"), verus_keep_ghost))]
pub use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
verus! {
        /// Commit path: allocate 4k page, create thread, release all locks.
        pub(super) fn add_new_thread_to_proc_container_and_scheduler(
            krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
            prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, sched_ptr: RwLockSchedulerPtr,
            process_lock_perm: Tracked<LockPerm>, current_thread_lock_perm: Tracked<LockPerm>, cpu_lock_perm: Tracked<LockPerm>,
            scheduler_lock_perm: Tracked<LockPerm>, initial_regs: &Registers,
        )
            requires
                other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
                index_valid(NUM_CPUS, cpu_id),
                cpu_id == old(lctx).cpu_id(),
                old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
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
                old(krnl).ep_mp == old(steps).snapshot_k().ep_mp,
                lctx.kernel_view_locking_state() is Acquire,
                kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
                kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
                kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
                old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
                old(krnl).ctn_mp.dom().contains(ctn_ptr),
                cpu_lock_perm.view().state() is WriteLock,
                cpu_lock_perm.view().thread_id() == lctx.thread_id(),
                cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
                old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == false,
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running,
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(current_thrd_ptr),
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == ctn_ptr,
                scheduler_lock_perm.view().state() is WriteLock,
                scheduler_lock_perm.view().thread_id() == lctx.thread_id(),
                scheduler_lock_perm.view().lock_id() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
                old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().scheduler == sched_ptr,
                process_lock_perm.view().state() is WriteLock,
                process_lock_perm.view().thread_id() == lctx.thread_id(),
                process_lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
                old(krnl).prc_mp.spec_index(prc_ptr).being_killed() == false,
                old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
                old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container == ctn_ptr,
                current_thread_lock_perm.view().state() is WriteLock,
                current_thread_lock_perm.view().thread_id() == lctx.thread_id(),
                current_thread_lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
                typed_lock_map_contains_mode(lctx.thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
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
                old(lctx).endpoint_lock_map().dom().is_empty(),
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
                final(krnl).all_objects_unlocked(final(lctx)),
                final(steps).snapshot_k() == *final(krnl),
                final(krnl).inv(),
                new_thread_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, *initial_regs, None, true),
                forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        {
            broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
            let tracked current_thread_lock_perm = current_thread_lock_perm.get();
            enter_new_thread_commit(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, sched_ptr, Tracked(&current_thread_lock_perm), initial_regs);
            proof { assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
            let (pg_ptr, Tracked(page_lock_perm)) = allocate_free_4k_page(krnl, current_thrd_ptr, ctn_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(&current_thread_lock_perm));
            finish_new_thread_commit(
                krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, ctn_ptr, sched_ptr, pg_ptr, Tracked(page_lock_perm),
                process_lock_perm, Tracked(current_thread_lock_perm), cpu_lock_perm, scheduler_lock_perm, initial_regs, Ghost(old(steps).view().len() as int),
                Ghost(kernel_k_to_kernel_u(old(steps).snapshot_k())),
            );
        }
}
