use vstd::prelude::*;
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept};
use super::syscall_ipc_dispatch::{ipc_lock_entry_endpoint, IpcEntryLocked};
use super::syscall_ipc_transition::ipc_block_current;
use super::syscall_ipc_call::ipc_call_rendezvous_from_queue;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_call_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_trace::ipc_entry_result_from_k;
use super::syscall_ipc_page_fault_spec::*;
use super::syscall_ipc_page_fault_trace::*;

verus! {
    /// The page fault of the thread running on `cpu_id`, given by the trap glue as untrusted values: a call carrying
    /// `IPCPayLoad::PageFault { error_code, addr, rip }` in the CALLING state marked `in_interrupt` on the thread's pager endpoint slot;
    /// without a pager endpoint, or with an empty slot, the call is rejected before any endpoint is locked.
    pub fn syscall_page_fault(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        error_code: u32, addr: VAddr, rip: VAddr) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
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
            page_fault_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, error_code, addr, rip, ipc_block_flushes_default_pcid(*old(krnl), cpu_id),
                context_switch_flushed_pcid(*old(krnl), cpu_id, ipc_queue_head(*old(krnl), cpu_id, page_fault_pager_endpoint_index(*old(krnl), cpu_id))), ret),
            ipc_rejection(ret) == page_fault_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id),
            ret is CpuIdle || ret is SuccessThreeUsize || ret is ErrorThreadKilled || ret is ErrorNoPager || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers,
    {
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
        let ghost flushed_default_pcid = ipc_block_flushes_default_pcid(*old(krnl), cpu_id);
        let ghost flushed_pcid = context_switch_flushed_pcid(*old(krnl), cpu_id, ipc_queue_head(*old(krnl), cpu_id, page_fault_pager_endpoint_index(*old(krnl), cpu_id)));
        let payload = IPCPayLoad::PageFault { error_code, addr, rip };
        let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
        if cpu_lock_res.is_none() {
            proof {
                page_fault_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::CpuIdle));
                page_fault_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), *old(krnl), cpu_id, error_code, addr, rip, flushed_default_pcid,
                    flushed_pcid, RetValueType::CpuIdle);
            }
            proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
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
                page_fault_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorThreadKilled));
                page_fault_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), *old(krnl), cpu_id, error_code, addr, rip, flushed_default_pcid,
                    flushed_pcid, RetValueType::ErrorThreadKilled);
            }
            proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            return RetValueType::ErrorThreadKilled;
        }
        let Tracked(thread_lock_perm) = thread_res.unwrap();
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); thread_perms_wf_at(krnl.thrd_mp, thrd_ptr);
        }
        let thread_ref = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
        let ep_idx = match thread_ref.pager_endpoint_index {
            Some(ep_idx) => ep_idx,
            None => {
                proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
                proof {
                    assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
                    assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(thrd_ptr), None, None); };
                    page_fault_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorNoPager));
                    page_fault_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), *old(krnl), cpu_id, error_code, addr, rip, flushed_default_pcid,
                        flushed_pcid, RetValueType::ErrorNoPager);
                }
                proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                return RetValueType::ErrorNoPager;
            },
        };
        let ep_ptr = match *thread_ref.endpoint_descriptors.get(ep_idx) {
            Some(ep_ptr) => ep_ptr,
            None => {
                proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
                proof {
                    assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
                    assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(thrd_ptr), None, None); };
                    ipc_entry_result_from_k(&*old(krnl), cpu_id, ep_idx, ThreadState::CALLING { in_interrupt: true }, true, Some(RetValueType::ErrorInvalidEndpoint));
                    page_fault_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorInvalidEndpoint));
                    page_fault_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), *old(krnl), cpu_id, error_code, addr, rip, flushed_default_pcid,
                        flushed_pcid, RetValueType::ErrorInvalidEndpoint);
                }
                proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                return RetValueType::ErrorInvalidEndpoint;
            },
        };
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        let entry = match ipc_lock_entry_endpoint(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ep_idx, ThreadState::CALLING { in_interrupt: true }, payload, true, false, prc_ptr,
            thrd_ptr, ep_ptr, Tracked(cpu_lock_perm), Tracked(thread_lock_perm)) {
            Ok(entry) => entry,
            // Unreachable: `ipc_lock_entry_endpoint` rejects only a non-blocking entry.
            Err(ret) => {
                proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                return ret;
            },
        };
        let IpcEntryLocked { process_ptr: prc_ptr, current_thread_ptr: current_thrd_ptr, endpoint_ptr: ep_ptr, queue_len, queue_is_send, cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm } = entry;
        if queue_len == 0 || queue_is_send {
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            let ret = ipc_block_current(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, ep_ptr, ep_idx, ThreadState::CALLING { in_interrupt: true }, payload,
                cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm);
            proof {
                ipc_call_trace_block_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, ep_idx, true, payload, flushed_default_pcid, flushed_pcid);
                page_fault_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::CpuIdle));
                ipc_call_trace_implies_page_fault_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), *old(krnl), kernel_k_to_kernel_u(*krnl), cpu_id, ep_idx,
                    error_code, addr, rip, flushed_default_pcid, flushed_pcid, ret);
            }
            proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            return ret;
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        let ret = ipc_call_rendezvous_from_queue(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, ep_ptr, ep_idx, ThreadState::CALLING { in_interrupt: true },
            payload, cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm);
        proof {
            page_fault_entry_result_from_k(&*old(krnl), cpu_id, ipc_rejection(ret));
            ipc_call_trace_implies_page_fault_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), *old(krnl), kernel_k_to_kernel_u(*krnl), cpu_id, ep_idx,
                error_code, addr, rip, flushed_default_pcid, flushed_pcid, ret);
        }
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        ret
    }
} // verus!
