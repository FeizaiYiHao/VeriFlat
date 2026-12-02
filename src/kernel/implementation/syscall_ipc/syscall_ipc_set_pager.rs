use vstd::prelude::*;
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept};
use super::syscall_ipc_set_pager_spec::*;
use super::syscall_ipc_set_pager_trace::*;

verus! {
    /// `set_pager(slot)`: the running thread names descriptor slot `pager_endpoint` (or none) as the endpoint its page faults
    /// are forwarded to as calls; a cpu no longer Running or marked, or a killed thread, stutters with the rejection.
    pub fn syscall_set_pager(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        pager_endpoint: Option<EndpointIdx>) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            pager_endpoint matches Some(i) ==> edp_idx_valid(i),
            old(krnl).inv(),
            old(lctx).kernel_view_locking_state() is Acquire,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).kernel_view_locking_state() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            !(ret is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ret == set_pager_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id),
            set_pager_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, pager_endpoint, ret),
    {
        let ghost entry_lctx = *lctx;
        let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
        if cpu_lock_res.is_none() {
            proof {
                set_pager_result_from_k(&*old(krnl), cpu_id, RetValueType::CpuIdle);
                set_pager_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, pager_endpoint, RetValueType::CpuIdle);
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
                assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
                assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(thrd_ptr), None, None); };
                set_pager_result_from_k(&*old(krnl), cpu_id, RetValueType::ErrorThreadKilled);
                set_pager_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, pager_endpoint,
                    RetValueType::ErrorThreadKilled);
            }
            return RetValueType::ErrorThreadKilled;
        }
        let Tracked(thread_lock_perm) = thread_res.unwrap();
        let ghost held_k = *krnl;
        krnl.set_thread_pager_endpoint_index(thrd_ptr, pager_endpoint, Tracked(&*lctx), Tracked(&thread_lock_perm));
        let ghost set_k = *krnl;
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.thread_pager_endpoint_written_implies_user_view_change_recorded(&*krnl, &*lctx, thrd_ptr, pager_endpoint);
            set_pager_result_from_k(&*old(krnl), cpu_id, RetValueType::Success);
            assert(set_pager_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*krnl), cpu_id, pager_endpoint, RetValueType::Success)) by {
                kernel_cpu_thread_lock_states_changed_implies_u_step(&old(steps).snapshot_k(), &held_k, &entry_lctx, cpu_id, thrd_ptr, None);
                kernel_thread_pager_endpoint_changed_implies_u_step(&held_k, &set_k, thrd_ptr);
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&set_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                kernel_cpu_and_thread_unlocked_implies_u_step(&set_k, &*krnl, cpu_id, thrd_ptr);
                set_pager_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, prc_ptr, thrd_ptr);
                set_pager_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(held_k), kernel_k_to_kernel_u(set_k), kernel_k_to_kernel_u(*krnl), cpu_id,
                    thrd_ptr, pager_endpoint);
                set_pager_trace_set_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, pager_endpoint);
            };
        }
        RetValueType::Success
    }
} // verus!
