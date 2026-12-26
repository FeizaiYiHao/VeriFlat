use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_endpoint::ipc_finish_endpoint_transit;
use super::syscall_ipc_endpoint_lock_copy::ipc_endpoint_lock_and_copy;
use super::syscall_ipc_spec::*;

verus! {
/// Locked phase of `ipc_rendezvous_endpoint` after the transit step: write-locks the payload endpoint, copies the reference when
/// the receiver may hold it, write-locks the peer's scheduler shard, and finishes the transit step with the owner-check result.
pub(super) fn ipc_endpoint_copy_and_finish_transit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, receiver_thrd_ptr: RwLockThreadPtr,
    payload_edp_ptr: RwLockEndpointPtr, source_edp_idx: EndpointIdx, target_edp_idx: EndpointIdx,
    Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(peer_thread_lock_perm): Tracked<LockPerm>,
) -> (ret: RetValueType)
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        current_thrd_ptr != peer_thrd_ptr,
        receiver_thrd_ptr == current_thrd_ptr || receiver_thrd_ptr == peer_thrd_ptr,
        edp_idx_valid(source_edp_idx),
        edp_idx_valid(target_edp_idx),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IpcEndpoint {
            peer: peer_thrd_ptr, caller_sends: receiver_thrd_ptr == peer_thrd_ptr,
            payload_edp_idx: if receiver_thrd_ptr == peer_thrd_ptr { source_edp_idx } else { target_edp_idx },
        }),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).is_init(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state->IPC_TRANSIT_partner == current_thrd_ptr,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == (IpcPayload::Endpoint { edp_idx: if receiver_thrd_ptr == peer_thrd_ptr { target_edp_idx } else { source_edp_idx } }),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(if receiver_thrd_ptr == peer_thrd_ptr { current_thrd_ptr } else { peer_thrd_ptr }).view().edp_descriptors.view()[source_edp_idx as int] == Some(payload_edp_ptr),
        old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.wf(),
        old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view()[target_edp_idx as int] is None,
        old(krnl).edp_mp.dom().contains(payload_edp_ptr),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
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
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        ipc_endpoint_exit_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        ipc_endpoint_exit_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
        ret == ipc_endpoint_finish_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        ret is Success || ret is ErrorIpcEndpointOwnerMismatch,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(steps).snapshot_k() == *final(krnl),
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
{
    proof {
        assert(krnl.prc_mp.dom().contains(prc_ptr)) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); };
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, current_thrd_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, peer_thrd_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), current_thrd_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), peer_thrd_ptr);
        held_cpu_projected_writer(&*krnl, &*lctx, cpu_id);
    }
    let (result, Tracked(payload_endpoint_lock_perm)) = ipc_endpoint_lock_and_copy(
        krnl, Tracked(&mut *lctx), cpu_id, prc_ptr, current_thrd_ptr, peer_thrd_ptr, receiver_thrd_ptr, payload_edp_ptr, source_edp_idx,
        target_edp_idx, Tracked(&current_thread_lock_perm), Tracked(&peer_thread_lock_perm),
    );
    proof { thread_objects_wf_at(krnl.thrd_mp, peer_thrd_ptr); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, current_thrd_ptr); }
    let peer_thread_ref = krnl.thrd_mp.borrow_typed(peer_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&peer_thread_lock_perm));
    let peer_ctn_ptr = peer_thread_ref.owning_ctn;
    let peer_last_cpu = peer_thread_ref.last_cpu;
    let caller_ctn_ptr = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&current_thread_lock_perm)).owning_ctn;
    let wake_cpu_id = if peer_ctn_ptr == caller_ctn_ptr { cpu_id } else { peer_last_cpu };
    proof { container_objects_wf_at(krnl.ctn_mp, peer_ctn_ptr); }
    let peer_sched_ptr = krnl.ctn_mp.borrow_rodata(peer_ctn_ptr).borrow().sched_ptr;
    proof { container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, peer_ctn_ptr); }
    let Tracked(peer_scheduler_lock_perm) = krnl.wlock_scheduler_shard(peer_sched_ptr, wake_cpu_id, Tracked(&mut *lctx));
    // The peer goes onto another cpu's shard, and that cpu may be halted: the wake-up vector, sent while this cpu holds the
    // shard, makes it look at the shard after this section.
    if wake_cpu_id != cpu_id {
        let ghost pre_send = *krnl;
        ipi_raise_wake(wake_cpu_id, Ghost(KernelObjId::SchedulerShard(peer_sched_ptr, wake_cpu_id)), Tracked(krnl.cpu_op.borrow_mut()), Tracked(&*lctx));
        proof {
            cpu_op_wake_raised_implies_inv_preserved(pre_send, *krnl, wake_cpu_id);
            assert(krnl.cpu_op.view().irq()[wake_cpu_id as int].pending.contains(IrqVector::Wake));
        }
    }
    proof { thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, peer_sched_ptr, wake_cpu_id, peer_thrd_ptr); }
    ipc_finish_endpoint_transit(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, payload_edp_ptr, peer_thrd_ptr, peer_sched_ptr,
        wake_cpu_id, result, Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(payload_endpoint_lock_perm),
        Ghost(receiver_thrd_ptr), Ghost(target_edp_idx), Ghost(source_edp_idx), Tracked(peer_thread_lock_perm), Tracked(peer_scheduler_lock_perm),
    )
}
}
