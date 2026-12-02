use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::cpu_and_page_slots_kept;
use super::syscall_ipc_dispatch::{ipc_lock_entry, IpcEntryLocked};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_dispatch::running_thread_not_in_endpoint_queue;
use super::syscall_ipc_queue::ipc_enqueue_endpoint_waiter;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_call_trace::*;
use super::syscall_ipc_call_helpers::{ipc_handoff_switch_to_thread, ipc_reply_handoff_release_and_end_step};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_call_eof::ipc_reply_handoff_eof;

verus! {
    /// Under cpu, callee, endpoint, and caller locks: switch the CPU to the recorded caller's process and
    /// resume it, and park the replying callee at the endpoint tail as a receive-call waiter.
    fn ipc_reply_handoff(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
        caller_ptr: RwLockThreadPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(callee_lock_perm): Tracked<LockPerm>,
        Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    )
        requires
            other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
            old(krnl).inv(),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ep_mp: old(krnl).ep_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            forall|p: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && old(krnl).ctn_mp.dom().contains(p) ==> if old(lctx).container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() },
            forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)] #![trigger old(steps).snapshot_k().prc_mp.spec_index(p)]
                old(steps).snapshot_k().prc_mp.dom().contains(p) && old(krnl).prc_mp.dom().contains(p) ==> if old(lctx).process_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
            forall|p: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(p)] #![trigger old(steps).snapshot_k().thrd_mp.spec_index(p)]
                old(steps).snapshot_k().thrd_mp.dom().contains(p) && old(krnl).thrd_mp.dom().contains(p) ==> if old(lctx).thread_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).thrd_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() },
            forall|p: RwLockEndpointPtr| #![trigger old(krnl).ep_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ep_mp.spec_index(p)]
                old(steps).snapshot_k().ep_mp.dom().contains(p) && old(krnl).ep_mp.dom().contains(p) ==> if old(lctx).endpoint_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ep_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() },
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(p)] #![trigger old(steps).snapshot_k().pt_mp.spec_index(p)]
                old(steps).snapshot_k().pt_mp.dom().contains(p) && old(krnl).pt_mp.dom().contains(p) ==> if old(lctx).pagetable_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).pt_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() },
            old(krnl).pt_lower == old(steps).snapshot_k().pt_lower,
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(p)] #![trigger old(steps).snapshot_k().it_mp.spec_index(p)]
                old(steps).snapshot_k().it_mp.dom().contains(p) && old(krnl).it_mp.dom().contains(p) ==> if old(lctx).iommu_table_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).it_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() },
            forall|i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(i)] #![trigger old(steps).snapshot_k().cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> if old(lctx).cpu_lock_map().dom().contains(i) {
                    old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() is None
                } else { old(krnl).cpu_arr.spec_index(i).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() },
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            edp_idx_valid(ep_idx),
            old(lctx).kernel_view_locking_state() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == false,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(callee_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), callee_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(callee_ptr).being_killed() == false,
            callee_lock_perm.state() is WriteLock,
            callee_lock_perm.thread_id() == old(lctx).thread_id(),
            callee_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(callee_ptr).locking_thread()->Write_lock_id,
            old(krnl).ep_mp.dom().contains(ep_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.lock_id() == old(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == false,
            caller_lock_perm.state() is WriteLock,
            caller_lock_perm.thread_id() == old(lctx).thread_id(),
            caller_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
            old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_proc == prc_ptr,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_container == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(callee_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_container == old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_container,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
            old(krnl).ep_mp.spec_index(ep_ptr).view().queue.len() == 0 || old(krnl).ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![callee_ptr, caller_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![ep_ptr],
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
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).kernel_view_locking_state() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
            ipc_reply_handoff_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, ep_idx),
            ipc_reply_handoff_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, ep_idx, context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr)),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
    {
        proof {
            thread_perms_wf_at(krnl.thrd_mp, caller_ptr); thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); thread_perms_wf_at(krnl.thrd_mp, callee_ptr);
            cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, cpu_id); thread_perms_wf_implies_node_slot_addrs(krnl.thrd_mp, callee_ptr);
            running_thread_not_in_endpoint_queue(&*krnl, ep_ptr, callee_ptr);
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, callee_ptr);
            assert(krnl.cpu_arr.inv()) by { cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); };
            assert(krnl.ep_mp.spec_index(ep_ptr).view().queue.length != usize::MAX) by { endpoint_queue_len_bounded(&*krnl, ep_ptr); };
            assert(krnl.ep_mp.spec_index(ep_ptr).view().queue.view().len() == krnl.ep_mp.spec_index(ep_ptr).view().queue.length) by { endpoint_perms_wf_at(krnl.ep_mp, ep_ptr); reveal(LinkedList::wf_value_list); };
        }
        let caller = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
        let next_process = caller.owning_proc;
        assert({
            &&& krnl.prc_mp.dom().contains(next_process)
            &&& !krnl.prc_mp.spec_index(next_process).view().zombie
            &&& krnl.prc_mp.spec_index(next_process).is_init()
            &&& krnl.prc_mp.view().spec_index(next_process).is_init()
            &&& krnl.prc_mp.view().spec_index(next_process).addr() == next_process
        }) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); process_perms_wf_at(krnl.prc_mp, next_process); };
        let (switched_pcid, Ghost(before_switch), Tracked(needflush_perm)) = ipc_handoff_switch_to_thread(krnl, Tracked(&mut *lctx), cpu_id, prc_ptr, next_process, caller_ptr, Tracked(&cpu_lock_perm));
        let callee = krnl.thrd_mp.borrow_mut_typed(callee_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&callee_lock_perm));
        callee.release_caller();
        let tracked callee_frame = krnl.cpu_trap_frame.borrow_mut().take(&*lctx);
        let (endpoint_node_addr, endpoint_node_perm) = callee.block_on_endpoint(callee_ptr, ep_ptr, ep_idx, ThreadState::RECEIVING_CALL, IPCPayLoad::Empty, Tracked(callee_frame));
        proof { lctx.update_lock_id(KernelObjId::Thread(callee_ptr), before_switch.thrd_mp.lock_id_by_key(callee_ptr), krnl.thrd_mp.lock_id_by_key(callee_ptr)); }
        ipc_enqueue_endpoint_waiter(&mut krnl.ep_mp, Tracked(&*lctx), ep_ptr, callee_ptr, ThreadState::RECEIVING_CALL, endpoint_node_addr, endpoint_node_perm, Tracked(&endpoint_lock_perm));
        let caller = krnl.thrd_mp.borrow_mut_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
        let (_, Tracked(caller_frame)) = caller.waiting_reply_to_running(cpu_id);
        proof {
            krnl.cpu_trap_frame.borrow_mut().put(&*lctx, caller_frame);
            lctx.update_lock_id(KernelObjId::Thread(caller_ptr), before_switch.thrd_mp.lock_id_by_key(caller_ptr), krnl.thrd_mp.lock_id_by_key(caller_ptr));
            assert(ipc_reply_handoff_eof_transition_framing(before_switch, *krnl, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr)) by {
                reveal(ipc_reply_handoff_eof_transition_framing); assert(krnl.cpu_trap_frame.view().view() =~= before_switch.cpu_trap_frame.view().view().insert(cpu_id, krnl.cpu_trap_frame.view().view()[cpu_id]));
            };
            let actor = old(lctx).thread_id();
            assert(before_switch.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(actor)
                && before_switch.thrd_mp.spec_index(callee_ptr).wlocked_by_thread(actor)
                && before_switch.ep_mp.spec_index(ep_ptr).wlocked_by_thread(actor)) by {
                before_switch.thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), actor, caller_ptr);
                before_switch.thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), actor, callee_ptr);
                before_switch.ep_mp.typed_lock_map_aligned_write_at(old(lctx).endpoint_lock_map(), actor, ep_ptr);
            };
            assert(cpu_and_page_slots_kept(before_switch, *krnl, actor)) by {
                kernel_invariant_implies_other_threads_holdings_kept_reflexive(before_switch, actor);
                reveal(other_threads_holdings_kept);
                reveal(ipc_reply_handoff_eof_transition_framing);
                cpu_array_wf_implies_array_inv(before_switch.cpu_arr, before_switch.dflt_pt.view());
                pcid_needflush_wf_implies_array_inv(before_switch.pcid_needflush);
            };
            ipc_reply_handoff_eof(before_switch, *krnl, cpu_id, callee_ptr, ep_ptr, ep_idx, caller_ptr, actor);
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&before_switch, &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        ipc_reply_handoff_release_and_end_step(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, switched_pcid, callee_ptr, ep_ptr, ep_idx, caller_ptr,
            Ghost(*old(krnl)), Ghost(*old(lctx)), Ghost(before_switch), Tracked(cpu_lock_perm), Tracked(callee_lock_perm), Tracked(endpoint_lock_perm),
            Tracked(caller_lock_perm), Tracked(needflush_perm),
        );
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    }

    /// Under cpu, callee, endpoint, and dangling-thread locks with a dangling caller: take the dangling thread over, release the endpoint,
    /// and mark the callee's progress `ReplyDangling`; reclaim the dangling thread and the killed callers it takes over; then clear the
    /// progress and release the cpu and the running thread, one step per change.
    fn ipc_reply_dangling_caller(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
        caller_ptr: RwLockThreadPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(callee_lock_perm): Tracked<LockPerm>,
        Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    )
        requires
            other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
            old(krnl).inv(),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ep_mp: old(krnl).ep_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            forall|p: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && old(krnl).ctn_mp.dom().contains(p) ==> if old(lctx).container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() },
            forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)] #![trigger old(steps).snapshot_k().prc_mp.spec_index(p)]
                old(steps).snapshot_k().prc_mp.dom().contains(p) && old(krnl).prc_mp.dom().contains(p) ==> if old(lctx).process_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
            forall|p: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(p)] #![trigger old(steps).snapshot_k().thrd_mp.spec_index(p)]
                old(steps).snapshot_k().thrd_mp.dom().contains(p) && old(krnl).thrd_mp.dom().contains(p) ==> if old(lctx).thread_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).thrd_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() },
            forall|p: RwLockEndpointPtr| #![trigger old(krnl).ep_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ep_mp.spec_index(p)]
                old(steps).snapshot_k().ep_mp.dom().contains(p) && old(krnl).ep_mp.dom().contains(p) ==> if old(lctx).endpoint_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ep_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() },
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(p)] #![trigger old(steps).snapshot_k().pt_mp.spec_index(p)]
                old(steps).snapshot_k().pt_mp.dom().contains(p) && old(krnl).pt_mp.dom().contains(p) ==> if old(lctx).pagetable_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).pt_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() },
            old(krnl).pt_lower == old(steps).snapshot_k().pt_lower,
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(p)] #![trigger old(steps).snapshot_k().it_mp.spec_index(p)]
                old(steps).snapshot_k().it_mp.dom().contains(p) && old(krnl).it_mp.dom().contains(p) ==> if old(lctx).iommu_table_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).it_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() },
            forall|i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(i)] #![trigger old(steps).snapshot_k().cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> if old(lctx).cpu_lock_map().dom().contains(i) {
                    old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() is None
                } else { old(krnl).cpu_arr.spec_index(i).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() },
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            edp_idx_valid(ep_idx),
            old(lctx).kernel_view_locking_state() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(callee_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), callee_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(callee_ptr).being_killed() == false,
            callee_lock_perm.state() is WriteLock,
            callee_lock_perm.thread_id() == old(lctx).thread_id(),
            callee_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(callee_ptr).locking_thread()->Write_lock_id,
            old(krnl).ep_mp.dom().contains(ep_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.lock_id() == old(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == false,
            caller_lock_perm.state() is WriteLock,
            caller_lock_perm.thread_id() == old(lctx).thread_id(),
            caller_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_proc == prc_ptr,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_container == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(callee_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
            old(krnl).ep_mp.spec_index(ep_ptr).view().queue.len() == 0 || old(krnl).ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![callee_ptr, caller_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![ep_ptr],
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
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
            !old(krnl).ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
            caller_ptr != callee_ptr,
            old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == false,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_container == old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_container,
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
                &&& ipc_reply_dangling_caller_step_pre(trace[n].old_u, cpu_id, ep_idx)
                &&& ipc_reply_dangling_caller_taken_over_step(trace[n].old_u, trace[n].new_u, cpu_id)
                &&& forall|j: int| #![trigger trace[j]] n < j < last ==> ipc_reply_dangling_caller_held_step_pre(trace[j].old_u, cpu_id)
                    && killed_thread_reclaim_within_container(trace[j].old_u, trace[j].new_u, cpu_id, trace[j].old_u.thread_map[trace[j].old_u.cpu_array[cpu_id as int].current_thread->Some_0].owning_container)
                &&& ipc_reply_dangling_caller_held_step_pre(trace[last].old_u, cpu_id)
                &&& ipc_reply_dangling_caller_released_step(trace[last].old_u, trace[last].new_u, cpu_id)
                &&& trace[last].new_u == kernel_k_to_kernel_u(*final(krnl))
            }),
    {
        hide(Set::is_empty);
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        proof {
            thread_perms_wf_at(krnl.thrd_mp, caller_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, callee_ptr);
            thread_caller_callee_wf_at(krnl.thrd_mp, callee_ptr);
        }
        let ghost locked_k = *krnl;
        let ghost locked_lctx = *lctx;
        take_over_dangling_caller(krnl, Tracked(&mut *lctx), callee_ptr, caller_ptr, Tracked(&callee_lock_perm), Tracked(&caller_lock_perm));
        krnl.wunlock_endpoint(ep_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
        let ghost taken_k = *krnl;
        krnl.set_thread_syscall_progress(callee_ptr, Ghost(Some(SyscallProgress::ReplyDangling { caller: caller_ptr })), Tracked(&*lctx), Tracked(&callee_lock_perm));
        proof {
            let pre_k = steps.snapshot_k();
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_endpoint_nonlock_fields_unchanged);
            reveal(kernel_thread_state_changed);
            locked_k.thrd_mp.typed_lock_map_aligned_write_at(locked_lctx.thread_lock_map(), locked_lctx.thread_id(), caller_ptr);
            kernel_cpu_and_two_threads_lock_modes_changed_implies_u_step(&pre_k, &locked_k, &locked_lctx, cpu_id, callee_ptr, caller_ptr, ep_ptr, None);
            kernel_dangling_caller_taken_over_implies_u_step(&locked_k, &taken_k, callee_ptr, caller_ptr, Some(ep_ptr), cpu_id);
            kernel_thread_syscall_progress_changed_implies_u_step(&taken_k, &*krnl, callee_ptr);
            endpoint_perms_wf_at(locked_k.ep_mp, ep_ptr); locked_k.ep_mp.spec_index(ep_ptr).view().queue.wf_implies_view_len_eq_len();
            ipc_reply_dangling_caller_step_pre_from_k(&pre_k, cpu_id, ep_idx, prc_ptr, callee_ptr, ep_ptr, caller_ptr);
            ipc_reply_dangling_caller_taken_over_step_from_u(kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(locked_k), kernel_k_to_kernel_u(taken_k), kernel_k_to_kernel_u(*krnl), cpu_id,
                callee_ptr, caller_ptr, ep_ptr);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            krnl.kernel_step_boundary_thread_state_changed(&mut *lctx, &mut *steps, caller_ptr, ThreadState::DANGLING, ThreadState::KILLED);
        }
        let ghost reclaim_k = *krnl;
        let ghost reclaim_lctx = *lctx;
        let ghost reclaim_before = steps.view();
        proof {
            assert(kernel_steps_prefix_unchanged(reclaim_before, reclaim_before)) by { reveal(kernel_steps_prefix_unchanged); };
            process_cpu_wf_at(reclaim_k.prc_mp, reclaim_k.cpu_arr, cpu_id);
            ipc_reply_dangling_caller_held_step_pre_from_k(&reclaim_k, &reclaim_lctx, cpu_id, prc_ptr, callee_ptr);
        }
        reclaim_killed_thread_chain(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, caller_ptr, Tracked(caller_lock_perm));
        let ghost release_k = *krnl;
        let ghost release_lctx = *lctx;
        let ghost release_before = steps.view();
        proof {
            process_cpu_wf_at(release_k.prc_mp, release_k.cpu_arr, cpu_id);
            ipc_reply_dangling_caller_held_step_pre_from_k(&release_k, &release_lctx, cpu_id, prc_ptr, callee_ptr);
            reclaim_steps_keep_running_thread_implies_dangling_held_reclaim_steps(release_before, reclaim_before.len() as int, kernel_k_to_kernel_u(reclaim_k), cpu_id,
                reclaim_k.thrd_mp.spec_index(caller_ptr).view().owning_container);
        }
        krnl.set_thread_syscall_progress(callee_ptr, Ghost(None), Tracked(&*lctx), Tracked(&callee_lock_perm));
        let ghost cleared_k = *krnl;
        krnl.wunlock_thread(callee_ptr, Tracked(&mut *lctx), Tracked(callee_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, callee_ptr);
            kernel_thread_syscall_progress_changed_implies_u_step(&release_k, &cleared_k, callee_ptr);
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&cleared_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            kernel_cpu_and_thread_unlocked_implies_u_step(&cleared_k, &*krnl, cpu_id, callee_ptr);
            ipc_reply_dangling_caller_released_step_from_u(kernel_k_to_kernel_u(release_k), kernel_k_to_kernel_u(cleared_k), kernel_k_to_kernel_u(*krnl), cpu_id, callee_ptr,
                krnl.cpu_op.view().view()[cpu_id as int]);
            assert(release_before[reclaim_before.len() - 1] == reclaim_before[reclaim_before.len() - 1]) by { kernel_steps_prefix_unchanged_index(reclaim_before, release_before, reclaim_before.len() - 1); };
        }
    }

    /// Under cpu, callee, endpoint, and caller locks with the callee's recorded reply-waiting caller: reclaim a dangling caller
    /// and fail with `ErrorIpcCallerKilled`, or hand the CPU to the live caller and wait for the next call.
    fn ipc_reply_locked_caller(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, callee_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, ep_idx: EndpointIdx,
        caller_ptr: RwLockThreadPtr, payload: IPCPayLoad, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(callee_lock_perm): Tracked<LockPerm>,
        Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
            old(krnl).inv(),
            old(krnl).thrd_mp.perms_wf(),
            payload is Empty || payload is Usize,
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ep_mp: old(krnl).ep_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            forall|p: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && old(krnl).ctn_mp.dom().contains(p) ==> if old(lctx).container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() },
            forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)] #![trigger old(steps).snapshot_k().prc_mp.spec_index(p)]
                old(steps).snapshot_k().prc_mp.dom().contains(p) && old(krnl).prc_mp.dom().contains(p) ==> if old(lctx).process_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
            forall|p: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(p)] #![trigger old(steps).snapshot_k().thrd_mp.spec_index(p)]
                old(steps).snapshot_k().thrd_mp.dom().contains(p) && old(krnl).thrd_mp.dom().contains(p) ==> if old(lctx).thread_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).thrd_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() },
            forall|p: RwLockEndpointPtr| #![trigger old(krnl).ep_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ep_mp.spec_index(p)]
                old(steps).snapshot_k().ep_mp.dom().contains(p) && old(krnl).ep_mp.dom().contains(p) ==> if old(lctx).endpoint_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ep_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() },
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(p)] #![trigger old(steps).snapshot_k().pt_mp.spec_index(p)]
                old(steps).snapshot_k().pt_mp.dom().contains(p) && old(krnl).pt_mp.dom().contains(p) ==> if old(lctx).pagetable_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).pt_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() },
            old(krnl).pt_lower == old(steps).snapshot_k().pt_lower,
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(p)] #![trigger old(steps).snapshot_k().it_mp.spec_index(p)]
                old(steps).snapshot_k().it_mp.dom().contains(p) && old(krnl).it_mp.dom().contains(p) ==> if old(lctx).iommu_table_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).it_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() },
            forall|i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(i)] #![trigger old(steps).snapshot_k().cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> if old(lctx).cpu_lock_map().dom().contains(i) {
                    old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() is None
                } else { old(krnl).cpu_arr.spec_index(i).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() },
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            edp_idx_valid(ep_idx),
            old(lctx).kernel_view_locking_state() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == false,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(callee_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), callee_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(callee_ptr).being_killed() == false,
            callee_lock_perm.state() is WriteLock,
            callee_lock_perm.thread_id() == old(lctx).thread_id(),
            callee_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(callee_ptr).locking_thread()->Write_lock_id,
            old(krnl).ep_mp.dom().contains(ep_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.lock_id() == old(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == false,
            caller_lock_perm.state() is WriteLock,
            caller_lock_perm.thread_id() == old(lctx).thread_id(),
            caller_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
            old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_proc == prc_ptr,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_container == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(callee_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state.is_reply_waiting(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_container == old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_container,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
            old(krnl).ep_mp.spec_index(ep_ptr).view().queue.len() == 0 || old(krnl).ep_mp.spec_index(ep_ptr).view().queue_state is RECEIVE,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![callee_ptr, caller_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![ep_ptr],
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
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
            !old(krnl).ep_mp.spec_index(ep_ptr).view().queue.view().contains(callee_ptr),
            caller_ptr != callee_ptr,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            old(steps).view().len() <= final(steps).view().len(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).kernel_view_locking_state() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ret is ErrorIpcCallerKilled || ret == ipc_reply_result(old(krnl).thrd_mp.spec_index(caller_ptr).view().state, payload),
            ipc_reply_and_receive_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, ep_idx, payload, context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr), ret),
    {
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        proof { thread_perms_wf_at(krnl.thrd_mp, caller_ptr); }
        let (caller_dangling, caller_in_interrupt) = match krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).state {
            ThreadState::DANGLING => (true, false),
            ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
            _ => (false, false),
        };
        if caller_dangling {
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            ipc_reply_dangling_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, callee_ptr, ep_ptr, ep_idx, caller_ptr,
                Tracked(cpu_lock_perm), Tracked(callee_lock_perm), Tracked(endpoint_lock_perm), Tracked(caller_lock_perm));
            proof {
                ipc_reply_and_receive_trace_from_dangling(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, ep_idx, payload,
                    context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr));
            }
            return RetValueType::ErrorIpcCallerKilled;
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        ipc_reply_handoff(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, callee_ptr, ep_ptr, ep_idx, caller_ptr,
            Tracked(cpu_lock_perm), Tracked(callee_lock_perm), Tracked(endpoint_lock_perm), Tracked(caller_lock_perm));
        let ret = if caller_in_interrupt {
            match payload { IPCPayLoad::Usize { .. } => RetValueType::EndThread, _ => RetValueType::ResumeUnchanged, }
        } else {
            match payload { IPCPayLoad::Usize { value } => RetValueType::SuccessUsize { value }, _ => RetValueType::Success, }
        };
        proof {
            assert({
                &&& old(steps).snapshot_k().thrd_mp.dom().contains(callee_ptr) && old(steps).snapshot_k().thrd_mp.dom().contains(caller_ptr)
                &&& ipc_recorded_caller(old(steps).snapshot_k(), cpu_id) == caller_ptr
                &&& old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).view().state == old(krnl).thrd_mp.spec_index(caller_ptr).view().state
            }) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); };
            ipc_reply_and_receive_trace_handoff_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, ep_idx, payload,
                context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr), ret, old(steps).snapshot_k(), caller_ptr);
        }
        ret
    }

    /// Under the reply entry's cpu, current-thread, and endpoint locks: reject a send-direction queue or a killed caller,
    /// otherwise lock the recorded caller and reply to it.
    fn ipc_reply_entry_locked(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ep_idx: EndpointIdx,
        payload: IPCPayLoad, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, queue_len: usize, queue_is_send: bool,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            edp_idx_valid(ep_idx),
            payload is Empty || payload is Usize,
            old(krnl).inv(),
            old(lctx).kernel_view_locking_state() is Acquire,
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ep_mp: old(krnl).ep_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
            old(krnl).ep_mp.unchanged_except(&old(steps).snapshot_k().ep_mp, ep_ptr),
            old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
            old(steps).snapshot_k().ep_mp.spec_index(ep_ptr).locking_thread() is None,
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed() && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            forall|p: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && old(krnl).ctn_mp.dom().contains(p) ==> if old(lctx).container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() },
            forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)] #![trigger old(steps).snapshot_k().prc_mp.spec_index(p)]
                old(steps).snapshot_k().prc_mp.dom().contains(p) && old(krnl).prc_mp.dom().contains(p) ==> if old(lctx).process_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
            forall|p: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(p)] #![trigger old(steps).snapshot_k().thrd_mp.spec_index(p)]
                old(steps).snapshot_k().thrd_mp.dom().contains(p) && old(krnl).thrd_mp.dom().contains(p) ==> if old(lctx).thread_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).thrd_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() },
            forall|p: RwLockEndpointPtr| #![trigger old(krnl).ep_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ep_mp.spec_index(p)]
                old(steps).snapshot_k().ep_mp.dom().contains(p) && old(krnl).ep_mp.dom().contains(p) ==> if old(lctx).endpoint_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ep_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ep_mp.spec_index(p).locking_thread() },
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(p)] #![trigger old(steps).snapshot_k().pt_mp.spec_index(p)]
                old(steps).snapshot_k().pt_mp.dom().contains(p) && old(krnl).pt_mp.dom().contains(p) ==> if old(lctx).pagetable_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).pt_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() },
            old(krnl).pt_lower == old(steps).snapshot_k().pt_lower,
            forall|p: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(p)] #![trigger old(steps).snapshot_k().it_mp.spec_index(p)]
                old(steps).snapshot_k().it_mp.dom().contains(p) && old(krnl).it_mp.dom().contains(p) ==> if old(lctx).iommu_table_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).it_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() },
            forall|i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(i)] #![trigger old(steps).snapshot_k().cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> if old(lctx).cpu_lock_map().dom().contains(i) {
                    old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() is None
                } else { old(krnl).cpu_arr.spec_index(i).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() },
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            current_thread_lock_perm.state() is WriteLock && current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            current_thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock && endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.lock_id() == old(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr) && !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
            old(krnl).ep_mp.dom().contains(ep_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            ({
                let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
                let thread = old(krnl).thrd_mp.spec_index(current_thrd_ptr).view();
                let endpoint = old(krnl).ep_mp.spec_index(ep_ptr).view();
                &&& cpu.state is Running && cpu.current_process == Some(prc_ptr) && cpu.current_thread == Some(current_thrd_ptr)
                &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_proc == prc_ptr && thread.owning_container == cpu.owning_container
                &&& thread.endpoint_descriptors.wf() && thread.endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr)
                &&& thread.free_quota_pending_clean() && thread.temp_alloc_clean() && thread.syscall_progress.view() is None
                &&& !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view()
                &&& thread.caller is Some
                &&& old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
                &&& !endpoint.queue.view().contains(current_thrd_ptr)
                &&& queue_len == endpoint.queue.len() && queue_is_send == (endpoint.queue_state is SEND)
                &&& ipc_reply_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, ep_idx) == if queue_len != 0 && queue_is_send { Some(RetValueType::ErrorIpcSameDirection) }
                    else if old(steps).snapshot_k().thrd_mp.spec_index(thread.caller->Some_0).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) } else { None }
            }),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![ep_ptr],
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
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ipc_reply_and_receive_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)),
                cpu_id, ep_idx, payload, context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, ipc_recorded_caller(old(steps).snapshot_k(), cpu_id)), ret),
            ipc_rejection(ret) == ipc_reply_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, ep_idx),
            ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled,
    {
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        if queue_len != 0 && queue_is_send {
            krnl.wunlock_endpoint(ep_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            }
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, current_thrd_ptr, Tracked(current_thread_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by {
                    kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl);
                };
                ipc_reply_and_receive_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, ep_idx, payload,
                    context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, ipc_recorded_caller(old(steps).snapshot_k(), cpu_id)), RetValueType::ErrorIpcSameDirection);
            }
            return RetValueType::ErrorIpcSameDirection;
        }
        proof { thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); thread_perms_wf_at(krnl.thrd_mp, current_thrd_ptr); }
        let callee_ref = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&current_thread_lock_perm));
        let caller_ptr = callee_ref.caller.unwrap();
        proof {
            assert({
                &&& krnl.thrd_mp.dom().contains(caller_ptr)
                &&& caller_ptr != current_thrd_ptr
                &&& krnl.thrd_mp.spec_index(caller_ptr).view().state.is_reply_waiting()
                &&& krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(current_thrd_ptr)
                &&& krnl.thrd_mp.spec_index(caller_ptr).view().owning_container == krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_container
            }) by { thread_caller_callee_wf_at(krnl.thrd_mp, current_thrd_ptr); };
            assert({
                &&& ipc_recorded_caller(old(steps).snapshot_k(), cpu_id) == caller_ptr
                &&& old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).being_killed() == krnl.thrd_mp.spec_index(caller_ptr).being_killed()
            }) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); };
        }
        let caller_res = krnl.wlock_reply_waiting_caller_unless_killed(caller_ptr, Tracked(&mut *lctx));
        if caller_res.is_none() {
            krnl.wunlock_endpoint(ep_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            }
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, current_thrd_ptr, Tracked(current_thread_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by {
                    kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl);
                };
                ipc_reply_and_receive_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, ep_idx, payload,
                    context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, ipc_recorded_caller(old(steps).snapshot_k(), cpu_id)), RetValueType::ErrorIpcPeerKilled);
            }
            return RetValueType::ErrorIpcPeerKilled;
        }
        let Tracked(caller_lock_perm) = caller_res.unwrap();
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        ipc_reply_locked_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, ep_ptr, ep_idx, caller_ptr, payload,
            Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(caller_lock_perm))
    }

    /// `reply_and_receive(ep)` / `reply_and_receive_usize(ep, v)`: reply `payload` to the recorded caller by
    /// handing it the CPU and wait for the next call on the endpoint; reclaim the dangling thread of a killed caller and fail with
    /// `ErrorIpcCallerKilled`; otherwise stutter with the rejection.
    pub fn syscall_reply_and_receive(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ep_idx: EndpointIdx, payload: IPCPayLoad) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            edp_idx_valid(ep_idx),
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
            ipc_reply_and_receive_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)),
                cpu_id, ep_idx, payload, context_switch_flushed_pcid(*old(krnl), cpu_id, ipc_recorded_caller(*old(krnl), cpu_id)), ret),
            ipc_rejection(ret) == ipc_reply_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, ep_idx),
            ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase
                || ret is ErrorInvalidEndpoint || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled,
    {
        broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
        let entry = match ipc_lock_entry(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ep_idx, ThreadState::RECEIVING_CALL, IPCPayLoad::Empty, true, true) {
            Ok(entry) => entry,
            Err(ret) => {
                proof {
                    ipc_rejection_trace_stutters(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, ep_idx,
                        ThreadState::RECEIVING_CALL, IPCPayLoad::Empty, ipc_block_flushes_default_pcid(*old(krnl), cpu_id), ret);
                    ipc_reply_and_receive_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, ep_idx, payload,
                        context_switch_flushed_pcid(*old(krnl), cpu_id, ipc_recorded_caller(*old(krnl), cpu_id)), ret);
                }
                return ret;
            },
        };
        let IpcEntryLocked { process_ptr: prc_ptr, current_thread_ptr: current_thrd_ptr, endpoint_ptr: ep_ptr, queue_len, queue_is_send, cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm } = entry;
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        ipc_reply_entry_locked(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ep_idx, payload, prc_ptr, current_thrd_ptr, ep_ptr, queue_len, queue_is_send,
            cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm)
    }
} // verus!
