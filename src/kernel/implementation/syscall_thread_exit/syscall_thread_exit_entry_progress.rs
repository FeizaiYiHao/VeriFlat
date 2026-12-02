use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;

verus! {
/// Progress step of the thread-exit entry: `held_k`/`held_lctx` hold cpu `cpu_id`, for its container's root process (`root`) the
/// container, the process, and the running thread write-locked since `pre`, and the current state has woken the thread's caller
/// `caller` or, when `dangling`, taken over its dangling thread. Records `ThreadExit { next: 0 }` on the thread and the enter step on `pre`.
pub(super) fn thread_exit_enter_record_progress(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, thrd_ptr: RwLockThreadPtr, Ghost(cpu_id): Ghost<CpuId>,
    Ghost(ctn_ptr): Ghost<RwLockContainerPtr>, Ghost(prc_ptr): Ghost<RwLockProcessPtr>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(pre): Ghost<KernelK>,
    Ghost(held_k): Ghost<KernelK>, Ghost(held_lctx): Ghost<LocalContext>, Ghost(caller): Ghost<Option<RwLockThreadPtr>>, Ghost(dangling): Ghost<bool>,
    Ghost(root): Ghost<bool>,
)
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Release,
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root == (pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        root ==> typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        caller is Some && dangling ==> old(lctx).thread_lock_map().dom().contains(caller->Some_0),
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(steps).snapshot_k() == pre,
        held_k.inv(),
        typed_lock_maps_aligned(&held_k, &held_lctx),
        typed_lock_map_contains_mode(held_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root ==> typed_lock_map_contains_mode(held_lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held_lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        held_k.ctn_mp.dom().contains(ctn_ptr) && held_k.prc_mp.dom().contains(prc_ptr) && held_k.thrd_mp.dom().contains(thrd_ptr),
        root ==> held_k.ctn_mp.spec_index(ctn_ptr).lock_process_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        held_k == (KernelK { cpu_arr: held_k.cpu_arr, cpu_op: held_k.cpu_op, ctn_mp: held_k.ctn_mp, prc_mp: held_k.prc_mp, thrd_mp: held_k.thrd_mp, ..pre }),
        held_k.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        !(pre.cpu_op.view().view()[cpu_id as int] is User),
        held_k.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        held_k.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        !root ==> held_k.ctn_mp == pre.ctn_mp,
        held_k.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        held_k.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        held_k.thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &held_k),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &held_k),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, held_k.ep_mp),
        ({
            let cpu = pre.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& cpu.locking_thread() is None
            &&& c.state is Running
            &&& !cpu.being_killed()
            &&& c.current_process == Some(prc_ptr)
            &&& c.current_thread == Some(thrd_ptr)
            &&& c.owning_container == ctn_ptr
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& root ==> pre.ctn_mp.spec_index(ctn_ptr).locking_thread() is None
            &&& root ==> !pre.ctn_mp.spec_index(ctn_ptr).being_killed()
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.prc_mp.spec_index(prc_ptr).locking_thread() is None
            &&& !pre.prc_mp.spec_index(prc_ptr).being_killed()
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is None
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().owning_proc == prc_ptr
            &&& thread.view().owning_container == ctn_ptr
            &&& thread.view().caller == caller
        }),
        caller matches Some(caller_ptr) ==> {
            let caller_thread = pre.thrd_mp.spec_index(caller_ptr);
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& caller_thread.locking_thread() is None
            &&& !caller_thread.being_killed()
            &&& caller_thread.view().state.is_reply_waiting()
            &&& (caller_thread.view().state is DANGLING) == dangling
        },
        caller is None ==> *old(krnl) == held_k,
        caller matches Some(caller_ptr) ==> {
            &&& held_k.thrd_mp.dom().contains(caller_ptr)
            &&& caller_ptr != thrd_ptr
            &&& old(krnl).thrd_mp.dom() == held_k.thrd_mp.dom()
            &&& forall|t: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(t)]
                held_k.thrd_mp.dom().contains(t) && t != thrd_ptr && t != caller_ptr ==> old(krnl).thrd_mp.spec_index(t) == held_k.thrd_mp.spec_index(t)
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, ..held_k.thrd_mp.spec_index(thrd_ptr).view() })
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == held_k.thrd_mp.spec_index(thrd_ptr).locking_thread()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == held_k.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == held_k.thrd_mp.spec_index(caller_ptr).being_killed()
        },
        caller is Some && dangling ==> {
            let caller_ptr = caller->Some_0;
            &&& *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..held_k })
            &&& old(krnl).thrd_mp.spec_index(caller_ptr).view() == (Thread { state: ThreadState::KILLED, callee: None, ..held_k.thrd_mp.spec_index(caller_ptr).view() })
            &&& old(krnl).thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id)
        },
        caller is Some && !dangling ==> {
            let caller_ptr = caller->Some_0;
            &&& *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, sched_mp: old(krnl).sched_mp, ..held_k })
            &&& old(krnl).thrd_mp.spec_index(caller_ptr).view() == (Thread {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(held_k.thrd_mp.spec_index(caller_ptr).view().state)),
                scheduler_linkedlist_node: old(krnl).thrd_mp.spec_index(caller_ptr).view().scheduler_linkedlist_node, ..held_k.thrd_mp.spec_index(caller_ptr).view()
            })
            &&& old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread() == held_k.thrd_mp.spec_index(caller_ptr).locking_thread()
            &&& old(krnl).sched_mp.dom() == held_k.sched_mp.dom()
            &&& forall|s: RwLockSchedulerPtr| #![trigger old(krnl).sched_mp.spec_index(s)] held_k.sched_mp.dom().contains(s) ==>
                scheduler_shards_of(old(krnl).sched_mp.spec_index(s)) == if s == held_k.ctn_mp.spec_index(held_k.thrd_mp.spec_index(caller_ptr).view().owning_container).view_rodata().view().scheduler {
                    scheduler_shards_of(held_k.sched_mp.spec_index(s)).update(cpu_id as int, scheduler_shards_of(held_k.sched_mp.spec_index(s))[cpu_id as int].push(caller_ptr))
                } else { scheduler_shards_of(held_k.sched_mp.spec_index(s)) }
        },
    ensures
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(steps).view().len() == old(steps).view().len() + 1,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).snapshot_k() == *final(krnl),
        thread_exit_partial_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(pre), cpu_id),
        thread_exit_reclaim_count(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id) == 0,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        root ==> {
            let post_container = final(krnl).ctn_mp.spec_index(ctn_ptr);
            let pre_container = old(krnl).ctn_mp.spec_index(ctn_ptr);
            &&& post_container.view() == pre_container.view()
            &&& post_container.view_rodata() == pre_container.view_rodata()
            &&& post_container.locking_thread() == pre_container.locking_thread()
            &&& post_container.control() == pre_container.control()
        },
        final(krnl).prc_mp.dom().contains(prc_ptr) && ({
            let post_process = final(krnl).prc_mp.spec_index(prc_ptr);
            let pre_process = old(krnl).prc_mp.spec_index(prc_ptr);
            &&& post_process.view() == pre_process.view()
            &&& post_process.view_rodata() == pre_process.view_rodata()
            &&& post_process.locking_thread() == pre_process.locking_thread()
            &&& post_process.control() == pre_process.control()
        }),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: Ghost(Some(SyscallProgress::ThreadExit { next: 0 })), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        caller is Some && dangling ==> {
            let post_caller = final(krnl).thrd_mp.spec_index(caller->Some_0);
            let pre_caller = old(krnl).thrd_mp.spec_index(caller->Some_0);
            &&& final(krnl).thrd_mp.dom().contains(caller->Some_0)
            &&& post_caller.view() == pre_caller.view()
            &&& post_caller.locking_thread() == pre_caller.locking_thread()
            &&& post_caller.being_killed() == pre_caller.being_killed()
        },
{
    let ghost woken_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::ThreadExit { next: 0 })), Tracked(&*lctx), Tracked(thread_lock_perm));
    proof {
        let entered_k = *krnl;
        let enter_before = steps.view();
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, old(lctx).thread_id());
        assert(thread_exit_partial_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(pre), cpu_id)
            && thread_exit_reclaim_count(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id) == 0) by {
            thread_exit_enter_step_pre_from_k(&pre, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, caller, dangling);
            kernel_cpu_process_thread_endpoint_lock_modes_changed_implies_u_step(&pre, &held_k, &held_lctx, cpu_id, prc_ptr, thrd_ptr, None, true, if root { Some(ctn_ptr) } else { None }, false, None);
            if let Some(caller_ptr) = caller {
                if dangling { kernel_dangling_caller_taken_over_implies_u_step(&held_k, &woken_k, thrd_ptr, caller_ptr, None, cpu_id); }
                else { kernel_caller_woken_implies_u_step(&held_k, &woken_k, cpu_id, thrd_ptr, caller_ptr, callee_exited_result(held_k.thrd_mp.spec_index(caller_ptr).view().state)); }
            }
            kernel_thread_syscall_progress_changed_implies_u_step(&woken_k, &entered_k, thrd_ptr);
            thread_exit_enter_step_from_u(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(held_k), kernel_k_to_kernel_u(woken_k), kernel_k_to_kernel_u(entered_k), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, caller, dangling);
            thread_exit_trace_enter_step(&*steps, enter_before, kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(entered_k), cpu_id);
        };
    }
}
} // verus!
