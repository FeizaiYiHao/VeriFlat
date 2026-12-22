use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_dispatch::ipc_lock_entry_thread;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_dispatch::running_thread_not_in_endpoint_queue;
use super::syscall_ipc_queue::ipc_enqueue_endpoint_waiter;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;
use super::syscall_ipc_call_trace::*;
use super::syscall_ipc_call_helpers::{ipc_handoff_switch_to_thread, ipc_reply_handoff_release_and_end_step};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_call_eof::ipc_reply_handoff_eof;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_reply_trace::{ipc_reply_dangling_caller_locked_step_from_u, ipc_reply_dangling_caller_freed_step_from_u};

verus! {
    /// Under cpu, callee, endpoint, and caller locks: switch the CPU to the recorded caller's process and
    /// resume it, and park the replying callee at the endpoint tail as a receive-call waiter.
    fn ipc_reply_handoff(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
        caller_ptr: RwLockThreadPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(callee_lock_perm): Tracked<LockPerm>,
        Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    )
        requires
            old(krnl).inv(),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp, ..old(steps).snapshot_k() }),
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
            forall|p: RwLockEndpointPtr| #![trigger old(krnl).edp_mp.spec_index(p)] #![trigger old(steps).snapshot_k().edp_mp.spec_index(p)]
                old(steps).snapshot_k().edp_mp.dom().contains(p) && old(krnl).edp_mp.dom().contains(p) ==> if old(lctx).endpoint_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().edp_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).edp_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().edp_mp.spec_index(p).locking_thread() },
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
            edp_idx_valid(edp_idx),
            old(lctx).lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(callee_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), callee_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(callee_ptr).being_killed() == false,
            callee_lock_perm.state() is WriteLock,
            callee_lock_perm.thread_id() == old(lctx).thread_id(),
            callee_lock_perm.token() == old(krnl).thrd_mp.spec_index(callee_ptr).locking_thread()->Write_lock_id,
            old(krnl).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == false,
            caller_lock_perm.state() is WriteLock,
            caller_lock_perm.thread_id() == old(lctx).thread_id(),
            caller_lock_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(callee_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_ctn,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() == 0 || old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state is RECEIVE,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![callee_ptr, caller_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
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
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
            ipc_reply_handoff_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx),
            ipc_reply_handoff_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr)),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
    {
        assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
        proof {
            thread_objects_wf_at(krnl.thrd_mp, caller_ptr); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, callee_ptr);
            cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, cpu_id); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, callee_ptr);
            assert({
                &&& krnl.thrd_mp.spec_index(callee_ptr).view().uses_fp == krnl.cpu_arr.spec_index(cpu_id).view().view().view().fp_on
                &&& fp_state_wf(krnl.cpu_fp.view().view().spec_index(cpu_id as int))
                &&& page_ptr_valid(caller_ptr)
                &&& page_ptr_valid(callee_ptr)
                &&& krnl.thrd_mp.spec_index(caller_ptr).view().fp_area.addr() == thread_fp_area_addr(caller_ptr)
                &&& krnl.cpu_arr.spec_index(cpu_id).view().is_init()
            }) by {
                thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); cpu_fp_wf_at(krnl.cpu_fp.view().view(), krnl.cpu_arr, cpu_id); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, caller_ptr);
                thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, caller_ptr); thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, callee_ptr); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id);
            };
            running_thread_not_in_endpoint_queue(&*krnl, edp_ptr, callee_ptr);
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, callee_ptr);
            assert(krnl.cpu_arr.inv()) by { cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); };
            assert(krnl.edp_mp.spec_index(edp_ptr).view().queue.length != usize::MAX) by { endpoint_queue_len_bounded(&*krnl, edp_ptr); };
            assert(krnl.edp_mp.spec_index(edp_ptr).view().queue.view().len() == krnl.edp_mp.spec_index(edp_ptr).view().queue.length) by { endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); reveal(LinkedList::wf_value_list); };
        }
        let caller = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
        let next_process = caller.owning_prc;
        assert({
            &&& krnl.prc_mp.dom().contains(next_process)
            &&& !krnl.prc_mp.spec_index(next_process).view().zombie
            &&& krnl.prc_mp.spec_index(next_process).is_init()
            &&& krnl.prc_mp.view().spec_index(next_process).is_init()
            &&& krnl.prc_mp.view().spec_index(next_process).addr() == next_process
        }) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); process_objects_wf_at(krnl.prc_mp, next_process); };
        let (switched_pcid, Ghost(before_switch), Tracked(needflush_perm)) = ipc_handoff_switch_to_thread(krnl, Tracked(&mut *lctx), cpu_id, prc_ptr, next_process, caller_ptr, Tracked(&cpu_lock_perm));
        let callee = krnl.thrd_mp.borrow_mut_typed(callee_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&callee_lock_perm));
        let callee_fp = krnl.cpu_arr.fp_save_own(cpu_id, callee_ptr, callee, Tracked(krnl.cpu_fp.borrow()), Tracked(krnl.cpu_op.borrow()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
        callee.release_caller();
        let tracked callee_frame = krnl.cpu_trap_frame.borrow_mut().take(&*lctx);
        let (endpoint_node_addr, endpoint_node_perm) = callee.block_on_endpoint(callee_ptr, edp_ptr, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty, Tracked(callee_frame));
        proof { lctx.update_lock_id(KernelObjId::Thread(callee_ptr), before_switch.thrd_mp.lock_id_by_key(callee_ptr), krnl.thrd_mp.lock_id_by_key(callee_ptr)); }
        ipc_enqueue_endpoint_waiter(&mut krnl.edp_mp, Tracked(&*lctx), edp_ptr, callee_ptr, ThreadState::RECEIVING_CALL, endpoint_node_addr, endpoint_node_perm, Tracked(&endpoint_lock_perm));
        let caller = krnl.thrd_mp.borrow_mut_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
        let (_, Tracked(caller_frame)) = caller.waiting_reply_to_running(cpu_id);
        krnl.cpu_arr.fp_switch_own(cpu_id, callee_fp, caller.uses_fp, caller_ptr, &caller.fp_area, Tracked(krnl.cpu_fp.borrow_mut()), Tracked(krnl.cpu_op.borrow()), Tracked(&*lctx),
            Tracked(&cpu_lock_perm));
        proof {
            krnl.cpu_trap_frame.borrow_mut().put(&*lctx, caller_frame);
            lctx.update_lock_id(KernelObjId::Thread(caller_ptr), before_switch.thrd_mp.lock_id_by_key(caller_ptr), krnl.thrd_mp.lock_id_by_key(caller_ptr));
            assert(krnl.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(ipc_reply_handoff_eof_transition_framing(before_switch, *krnl, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr)) by {
                reveal(ipc_reply_handoff_eof_transition_framing); assert(krnl.cpu_trap_frame.view().view() =~= before_switch.cpu_trap_frame.view().view().insert(cpu_id, krnl.cpu_trap_frame.view().view()[cpu_id]));
            };
            ipc_reply_handoff_eof(before_switch, *krnl, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr);
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&before_switch, &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        }
        ipc_reply_handoff_release_and_end_step(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, switched_pcid, callee_ptr, edp_ptr, edp_idx, caller_ptr,
            Ghost(*old(krnl)), Ghost(*old(lctx)), Ghost(before_switch), Tracked(cpu_lock_perm), Tracked(callee_lock_perm), Tracked(endpoint_lock_perm),
            Tracked(caller_lock_perm), Tracked(needflush_perm),
        );
    }

    /// Under the reply_and_receive's cpu and running-thread locks, held since the entry snapshot `entry_lctx` was aligned with and unchanged
    /// since `held_k`, and the lock of the dead caller taken after `held_k`: free the dead caller in this section and release the cpu and the
    /// running thread. That is one step, after a step that shows the three locks when the 4K cache had to be drained first.
    fn ipc_reply_and_receive_dangling_caller(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, edp_idx: EndpointIdx,
        prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, Ghost(entry_lctx): Ghost<LocalContext>, Ghost(held_k): Ghost<KernelK>,
        Ghost(payload): Ghost<IpcPayload>, Ghost(flushed_pcid): Ghost<Option<Pcid>>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
        Tracked(caller_lock_perm): Tracked<LockPerm>,
    )
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            edp_idx_valid(edp_idx),
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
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
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&held_k, old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[edp_idx as int] is Some,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            caller_ptr != thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).endpoint_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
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
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(steps).view().len() <= final(steps).view().len(),
            ipc_reply_and_receive_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, payload, flushed_pcid, RetValueType::ErrorIpcCallerKilled),
    {
        let ghost pre_k = steps.snapshot_k();
        proof { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); }
        let Ghost(entry) = free_dead_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, caller_ptr, Tracked(&thread_lock_perm), Tracked(caller_lock_perm),
            None, Tracked(None));
        let ghost freed_k = *krnl;
        let ghost free_steps = steps.view();
        let ghost free_snap = steps.snapshot_k();
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            steps.end_kernel_step_thread_removed(&*krnl, &*lctx, caller_ptr);
            kernel_dead_caller_freed_implies_u_step(&entry, &freed_k, thrd_ptr, caller_ptr, None);
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&freed_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            kernel_cpu_and_thread_unlocked_implies_u_step(&freed_k, &*krnl, cpu_id, thrd_ptr);
            kernel_cpu_thread_lock_states_changed_implies_u_step(&pre_k, &held_k, &entry_lctx, cpu_id, thrd_ptr, None);
            cpu_op_wf_at(pre_k.cpu_op.view().view(), pre_k.cpu_arr, cpu_id); ipc_reply_and_receive_take_over_step_pre_from_k(&pre_k, cpu_id, edp_idx, prc_ptr, thrd_ptr, caller_ptr, false);
            if free_steps == old(steps).view() {
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&held_k, &entry)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                kernel_thread_wlocked_and_page_locks_implies_u_eq(&held_k, &entry, cpu_id, caller_ptr);
            } else {
                kernel_thread_wlocked_and_page_locks_implies_u_eq(&held_k, old(krnl), cpu_id, caller_ptr);
                ipc_reply_dangling_caller_locked_step_from_u(kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(held_k), kernel_k_to_kernel_u(*old(krnl)), cpu_id, thrd_ptr, caller_ptr);
                container_thread_wf_thread_at(entry.ctn_mp, entry.thrd_mp, thrd_ptr); process_cpu_wf_at(entry.prc_mp, entry.cpu_arr, cpu_id);
                assert(kernel_endpoint_nonlock_fields_unchanged(free_snap.edp_mp, entry.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
                kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&free_snap, &entry);
                ipc_reply_and_receive_take_over_step_pre_from_k(&free_snap, cpu_id, edp_idx, prc_ptr, thrd_ptr, caller_ptr, true);
            }
            ipc_reply_dangling_caller_freed_step_from_u(kernel_k_to_kernel_u(free_snap), kernel_k_to_kernel_u(entry), kernel_k_to_kernel_u(freed_k), kernel_k_to_kernel_u(*krnl), cpu_id,
                thrd_ptr, caller_ptr);
            ipc_reply_and_receive_trace_from_dangling(steps.view(), old(steps).view(), kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, payload, flushed_pcid);
        }
    }

    /// Under the reply_and_receive's cpu and running-thread locks, held since the entry snapshot and unchanged since `held_k`, and the lock
    /// of the live recorded caller taken after `held_k`: lock the endpoint and reject a queue of waiting senders or callers, or hand the cpu
    /// to the caller and wait for the next call on the endpoint.
    fn ipc_reply_and_receive_live_caller(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, edp_idx: EndpointIdx,
        payload: IpcPayload, prc_ptr: RwLockProcessPtr, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, caller_ptr: RwLockThreadPtr, caller_in_interrupt: bool,
        Ghost(held_k): Ghost<KernelK>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(callee_lock_perm): Tracked<LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            edp_idx_valid(edp_idx),
            payload is Empty || payload is Usize,
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            held_k == (KernelK { cpu_arr: held_k.cpu_arr, cpu_op: held_k.cpu_op, thrd_mp: held_k.thrd_mp, ..old(steps).snapshot_k() }),
            held_k.cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            held_k.cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            held_k.cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
            held_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, callee_ptr),
            wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(callee_ptr), held_k.thrd_mp.spec_index(callee_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(callee_ptr), old(lctx),
                callee_lock_perm),
            *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..held_k }),
            old(krnl).thrd_mp.unchanged_except(&held_k.thrd_mp, caller_ptr),
            wlock_ensures(held_k.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), held_k.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_lock_perm),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(callee_ptr),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(callee_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), callee_ptr, TypedLockMode::Write),
            !old(krnl).thrd_mp.spec_index(callee_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().caller == Some(caller_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(callee_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(callee_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(callee_ptr).view().exited.view(),
            old(krnl).thrd_mp.dom().contains(caller_ptr),
            caller_ptr != callee_ptr,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
            !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: caller_in_interrupt }),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(callee_ptr).view().owning_ctn,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
            old(krnl).edp_mp.dom().contains(edp_ptr),
            ipc_reply_and_receive_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx) == if old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view().len() != 0
                && old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).view().queue_state is SEND { Some(RetValueType::ErrorIpcSameDirection) } else { None },
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).thread_lock_map().dom() =~= set![callee_ptr, caller_ptr],
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).endpoint_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            old(steps).view().len() <= final(steps).view().len(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ret is ErrorIpcSameDirection || ret == ipc_reply_result(old(krnl).thrd_mp.spec_index(caller_ptr).view().state, payload),
            ipc_reply_and_receive_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, payload, context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr), ret),
            ipc_entry_result_of_ret(ret) == ipc_reply_and_receive_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx),
    {
        let Tracked(endpoint_lock_perm) = krnl.wlock_endpoint(edp_ptr, Tracked(&mut *lctx));
        proof { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); }
        let endpoint_ref = krnl.edp_mp.borrow_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
        let same_direction = endpoint_ref.queue.len() != 0 && endpoint_ref.queue_state.is_send();
        proof {
            assert(same_direction == (steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view().len() != 0 && steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue_state is SEND)) by {
                endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); krnl.edp_mp.spec_index(edp_ptr).view().queue.wf_implies_view_len_eq_len();
            };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        }
        if same_direction {
            krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
            krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_lock_perm));
            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, callee_ptr, Tracked(callee_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl); };
                ipc_reply_and_receive_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, payload,
                    context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr), RetValueType::ErrorIpcSameDirection);
            }
            return RetValueType::ErrorIpcSameDirection;
        }
        ipc_reply_handoff(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, callee_ptr, edp_ptr, edp_idx, caller_ptr,
            Tracked(cpu_lock_perm), Tracked(callee_lock_perm), Tracked(endpoint_lock_perm), Tracked(caller_lock_perm));
        let ret = if caller_in_interrupt {
            match payload { IpcPayload::Usize { .. } => RetValueType::EndThread, _ => RetValueType::ResumeUnchanged, }
        } else {
            match payload { IpcPayload::Usize { value } => RetValueType::SuccessUsize { value }, _ => RetValueType::Success, }
        };
        proof {
            ipc_reply_and_receive_trace_handoff_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, payload,
                context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr), ret, old(steps).snapshot_k(), caller_ptr);
        }
        ret
    }

    /// Under the reply_and_receive's cpu and running-thread locks, held since the entry snapshot `entry_lctx` was aligned with: lock the
    /// recorded caller; free a dead caller and fail with `ErrorIpcCallerKilled`; reject a queue of waiting senders or callers or a killed
    /// caller; otherwise hand the cpu to the live caller and wait for the next call on the endpoint.
    fn ipc_reply_and_receive_entry_locked(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, edp_idx: EndpointIdx,
        payload: IpcPayload, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, Ghost(entry_lctx): Ghost<LocalContext>,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            edp_idx_valid(edp_idx),
            payload is Empty || payload is Usize,
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(steps).snapshot_k().inv(),
            typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
            old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
            wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), old(krnl).thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_lock_perm),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller is Some,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
            old(krnl).edp_mp.dom().contains(edp_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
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
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            ipc_reply_and_receive_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)),
                cpu_id, edp_idx, payload, context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, ipc_recorded_caller(old(steps).snapshot_k(), cpu_id)), ret),
            ipc_entry_result_of_ret(ret) == ipc_reply_and_receive_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx),
            ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled,
    {
        hide(Set::is_empty);
        let ghost held_k = *krnl;
        proof { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); }
        let caller_ptr = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm)).caller.unwrap();
        proof {
            thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr); cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id);
        }
        let caller_res = krnl.wlock_reply_waiting_caller_unless_killed(caller_ptr, Tracked(&mut *lctx));
        if caller_res.is_none() {
            let Tracked(endpoint_lock_perm) = krnl.wlock_endpoint(edp_ptr, Tracked(&mut *lctx));
            proof { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); }
            let endpoint_ref = krnl.edp_mp.borrow_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
            let same_direction = endpoint_ref.queue.len() != 0 && endpoint_ref.queue_state.is_send();
            proof {
                assert(same_direction == (steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view().len() != 0 && steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue_state is SEND)) by {
                    endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); krnl.edp_mp.spec_index(edp_ptr).view().queue.wf_implies_view_len_eq_len();
                };
            }
            krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
            let ret = if same_direction { RetValueType::ErrorIpcSameDirection } else { RetValueType::ErrorIpcPeerKilled };
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl); };
                ipc_reply_and_receive_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, edp_idx, Some(ret));
                ipc_reply_and_receive_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, payload,
                    context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr), ret);
            }
            return ret;
        }
        let Tracked(caller_lock_perm) = caller_res.unwrap();
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        let (caller_dangling, caller_in_interrupt) = match krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).state {
            ThreadState::DANGLING => (true, false),
            ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
            _ => (false, false),
        };
        if caller_dangling {
            proof { ipc_reply_and_receive_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, edp_idx, None); }
            ipc_reply_and_receive_dangling_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, prc_ptr, thrd_ptr, caller_ptr, Ghost(entry_lctx), Ghost(held_k),
                Ghost(payload), Ghost(context_switch_flushed_pcid(old(steps).snapshot_k(), cpu_id, caller_ptr)), Tracked(cpu_lock_perm), Tracked(thread_lock_perm), Tracked(caller_lock_perm));
            return RetValueType::ErrorIpcCallerKilled;
        }
        proof {
            ipc_reply_and_receive_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, edp_idx, if old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view().len() != 0
                && old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).view().queue_state is SEND { Some(RetValueType::ErrorIpcSameDirection) } else { None });
        }
        ipc_reply_and_receive_live_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, payload, prc_ptr, thrd_ptr, edp_ptr, caller_ptr, caller_in_interrupt,
            Ghost(held_k), Tracked(cpu_lock_perm), Tracked(thread_lock_perm), Tracked(caller_lock_perm))
    }

    /// `reply_and_receive(edp_idx)` / `reply_and_receive_usize(edp_idx, v)`: reply `payload` to the recorded caller by handing it the CPU and
    /// wait for the next call on the endpoint; free the dead thread of a killed caller and fail with `ErrorIpcCallerKilled`; otherwise stutter
    /// with the rejection.
    pub fn syscall_reply_and_receive(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
            edp_idx_valid(edp_idx),
            payload is Empty || payload is Usize,
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            reply_and_receive_syscall_ensures(old(krnl), final(krnl),
                final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, edp_idx, payload, ret),
    {
        let ghost entry_lctx = *lctx;
        let (prc_ptr, thrd_ptr, edp_ptr, cpu_lock_perm, thread_lock_perm) =
            match ipc_lock_entry_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty, true, true) {
            Ok(entry) => entry,
            Err(ret) => {
                proof {
                    ipc_entry_result_of_ret_trace_stutters(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx,
                        ThreadState::RECEIVING_CALL, IpcPayload::Empty, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), ret);
                    ipc_reply_and_receive_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, payload,
                        context_switch_flushed_pcid(*old(krnl), cpu_id, ipc_recorded_caller(*old(krnl), cpu_id)), ret);
                }
                return ret;
            },
        };
        proof { thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, thrd_ptr, edp_idx); }
        ipc_reply_and_receive_entry_locked(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, payload, prc_ptr, thrd_ptr, edp_ptr, Ghost(entry_lctx),
            cpu_lock_perm, thread_lock_perm)
    }
} // verus!
