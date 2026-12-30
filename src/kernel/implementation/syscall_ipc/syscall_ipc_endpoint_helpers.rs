// Module group: `syscall_ipc_endpoint_helpers`, `syscall_ipc_endpoint_lock_copy`, `syscall_ipc_endpoint_release`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_wake::ipc_wake_peer_cpu;
use super::syscall_ipc_endpoint::{ipc_finish_endpoint_transit, ipc_copy_endpoint_reference};
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_endpoint_spec::ipc_finish_transit_eof_transition_framing;
use super::syscall_ipc_trace::*;

// ---- syscall_ipc_endpoint_helpers.rs ----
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
    ipc_wake_peer_cpu(krnl, Tracked(&mut *lctx), cpu_id, peer_sched_ptr, wake_cpu_id);
    proof { thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, peer_sched_ptr, wake_cpu_id, peer_thrd_ptr); }
    ipc_finish_endpoint_transit(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, payload_edp_ptr, peer_thrd_ptr, peer_sched_ptr,
        wake_cpu_id, result, Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(payload_endpoint_lock_perm),
        Ghost(receiver_thrd_ptr), Ghost(target_edp_idx), Ghost(source_edp_idx), Tracked(peer_thread_lock_perm), Tracked(peer_scheduler_lock_perm),
    )
}
}

// ---- syscall_ipc_endpoint_lock_copy.rs ----
verus! {
/// Write-locks the payload endpoint and copies the reference into the receiver's slot when the receiver's container may hold it;
/// returns the owner-check result with the endpoint lock.
pub(super) fn ipc_endpoint_lock_and_copy(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr,
    peer_thrd_ptr: RwLockThreadPtr, receiver_thrd_ptr: RwLockThreadPtr, payload_edp_ptr: RwLockEndpointPtr, source_edp_idx: EndpointIdx,
    target_edp_idx: EndpointIdx, Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Tracked(peer_thread_lock_perm): Tracked<&LockPerm>,
) -> (ret: (RetValueType, Tracked<LockPerm>))
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        current_thrd_ptr != peer_thrd_ptr,
        receiver_thrd_ptr == current_thrd_ptr || receiver_thrd_ptr == peer_thrd_ptr,
        edp_idx_valid(source_edp_idx),
        edp_idx_valid(target_edp_idx),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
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
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), payload_edp_ptr, TypedLockMode::Write),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom().is_empty(),
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        final(lctx).endpoint_lock_map().dom() =~= set![payload_edp_ptr],
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        final(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        final(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        final(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
        final(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        final(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is Write,
        old(krnl).edp_mp.spec_index(payload_edp_ptr).locking_thread() is None,
        ({
            let owner = old(krnl).edp_mp.spec_index(payload_edp_ptr).view().owning_ctn;
            let container = old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().owning_ctn;
            &&& old(krnl).ctn_mp.dom().contains(container)
            &&& ret.0 == if owner == container || old(krnl).ctn_mp.spec_index(container).view().uppertree_seq.view().contains(owner) {
                RetValueType::Success
            } else { RetValueType::ErrorIpcEndpointOwnerMismatch }
        }),
        *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, ..*old(krnl) }),
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, receiver_thrd_ptr),
        final(krnl).thrd_mp.spec_index(receiver_thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(receiver_thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view() == (Thread {
            edp_descriptors: final(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors,
            ..old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view() == if ret.0 is Success {
            old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view().update(target_edp_idx as int, Some(payload_edp_ptr))
        } else { old(krnl).thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view() },
        final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, payload_edp_ptr),
        final(krnl).edp_mp.spec_index(payload_edp_ptr).being_killed() == old(krnl).edp_mp.spec_index(payload_edp_ptr).being_killed(),
        final(krnl).edp_mp.spec_index(payload_edp_ptr).view().queue.view() == old(krnl).edp_mp.spec_index(payload_edp_ptr).view().queue.view(),
        final(krnl).edp_mp.spec_index(payload_edp_ptr).view().queue_state == old(krnl).edp_mp.spec_index(payload_edp_ptr).view().queue_state,
        final(krnl).edp_mp.spec_index(payload_edp_ptr).view().owning_ctn == old(krnl).edp_mp.spec_index(payload_edp_ptr).view().owning_ctn,
        final(krnl).edp_mp.spec_index(payload_edp_ptr).view().owning_thrds.view() == if ret.0 is Success {
            old(krnl).edp_mp.spec_index(payload_edp_ptr).view().owning_thrds.view().insert((receiver_thrd_ptr, target_edp_idx))
        } else { old(krnl).edp_mp.spec_index(payload_edp_ptr).view().owning_thrds.view() },
        final(krnl).edp_mp.dom().contains(payload_edp_ptr),
        ret.1.view().state() is WriteLock,
        ret.1.view().thread_id() == final(lctx).thread_id(),
        ret.1.view().token() == final(krnl).edp_mp.spec_index(payload_edp_ptr).locking_thread()->Write_lock_id,
{
    proof {
        assert(krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is Write) by { reveal(LockedArray::typed_lock_map_aligned); };
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, current_thrd_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, peer_thrd_ptr);
    }
    let receiver_lock_perm = Tracked(if receiver_thrd_ptr == current_thrd_ptr { current_thread_lock_perm } else { peer_thread_lock_perm });
    let Tracked(payload_endpoint_lock_perm) = krnl.wlock_endpoint(payload_edp_ptr, Tracked(&mut *lctx));
    proof { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, current_thrd_ptr); }
    let payload_endpoint_ref = krnl.edp_mp.borrow_typed(payload_edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&payload_endpoint_lock_perm));
    let endpoint_owner = payload_endpoint_ref.owning_ctn;
    let receiver_container = krnl.thrd_mp.borrow_typed(receiver_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), receiver_lock_perm).owning_ctn;
    proof { container_endpoint_wf_endpoint_at(krnl.ctn_mp, krnl.edp_mp, payload_edp_ptr); }
    let owner_compatible = if endpoint_owner == receiver_container { true } else { container_tree_check_is_ancestor(krnl.rt_ctn, &krnl.ctn_mp, endpoint_owner, receiver_container) };
    let result = if owner_compatible {
        ipc_copy_endpoint_reference(krnl, receiver_thrd_ptr, target_edp_idx, payload_edp_ptr, Tracked(&*lctx), receiver_lock_perm, Tracked(&payload_endpoint_lock_perm));
        RetValueType::Success
    } else {
        RetValueType::ErrorIpcEndpointOwnerMismatch
    };
    (result, Tracked(payload_endpoint_lock_perm))
}
}

// ---- syscall_ipc_endpoint_release.rs ----
verus! {
/// Releases the caller, the scheduled transit peer, the peer's scheduler shard, the payload endpoint, and the cpu after the
/// transition `transit_k` → `*old(krnl)` summarized by `ipc_finish_transit_eof_transition_framing`, and records the exit step.
pub(super) fn ipc_finish_endpoint_transit_release_and_end_step(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, payload_edp_ptr: RwLockEndpointPtr, peer_thrd_ptr: RwLockThreadPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, result: RetValueType, Ghost(transit_k): Ghost<KernelK>, Ghost(receiver_thrd_ptr): Ghost<RwLockThreadPtr>,
    Ghost(target_edp_idx): Ghost<EndpointIdx>, Ghost(source_edp_idx): Ghost<EndpointIdx>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
    Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(payload_endpoint_lock_perm): Tracked<LockPerm>, Tracked(peer_thread_lock_perm): Tracked<LockPerm>,
    Tracked(peer_scheduler_lock_perm): Tracked<LockPerm>,
)
    requires
        old(lctx).cpu_id() == cpu_id, old(krnl).inv(),
        receiver_thrd_ptr == current_thrd_ptr || receiver_thrd_ptr == peer_thrd_ptr,
        edp_idx_valid(source_edp_idx),
        edp_idx_valid(target_edp_idx),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is Write,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread()->Write_thrd_id == cpu_id,
        old(steps).snapshot_k().thrd_mp.dom().contains(current_thrd_ptr),
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is Write,
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IpcEndpoint {
            peer: peer_thrd_ptr, caller_sends: receiver_thrd_ptr == peer_thrd_ptr,
            payload_edp_idx: if receiver_thrd_ptr == peer_thrd_ptr { source_edp_idx } else { target_edp_idx },
        }),
        old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).locking_thread() is Write,
        old(steps).snapshot_k().ctn_mp.dom().contains(old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn),
        old(steps).snapshot_k().ctn_mp.dom().contains(old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn),
        old(steps).snapshot_k().edp_mp.dom().contains(payload_edp_ptr),
        old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).locking_thread() is None,
        wake_cpu_id == if old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn == old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn {
            cpu_id
        } else { old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu },
        transit_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        transit_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        transit_k.prc_mp.dom().contains(prc_ptr),
        old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == (IpcPayload::Endpoint { edp_idx: if receiver_thrd_ptr == peer_thrd_ptr { target_edp_idx } else { source_edp_idx } }),
        old(steps).snapshot_k().thrd_mp.spec_index(if receiver_thrd_ptr == peer_thrd_ptr { current_thrd_ptr } else { peer_thrd_ptr }).view().edp_descriptors.view()[source_edp_idx as int] == Some(payload_edp_ptr),
        {
            let owner = old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).view().owning_ctn;
            let container = old(steps).snapshot_k().thrd_mp.spec_index(receiver_thrd_ptr).view().owning_ctn;
            &&& old(steps).snapshot_k().ctn_mp.dom().contains(container)
            &&& result == if owner == container || old(steps).snapshot_k().ctn_mp.spec_index(container).view().uppertree_seq.view().contains(owner) {
                RetValueType::Success
            } else { RetValueType::ErrorIpcEndpointOwnerMismatch }
        },
        transit_k == (KernelK { thrd_mp: transit_k.thrd_mp, edp_mp: transit_k.edp_mp, sched_mp: transit_k.sched_mp, cpu_op: transit_k.cpu_op, ..old(steps).snapshot_k() }),
        cpu_op_unchanged_or_wake_raised(old(steps).snapshot_k().cpu_op.view(), transit_k.cpu_op.view(), wake_cpu_id),
        transit_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, receiver_thrd_ptr),
        transit_k.thrd_mp.spec_index(receiver_thrd_ptr).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(receiver_thrd_ptr).locking_thread(),
        transit_k.thrd_mp.spec_index(receiver_thrd_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(receiver_thrd_ptr).being_killed(),
        transit_k.thrd_mp.spec_index(receiver_thrd_ptr).view() == (Thread {
            edp_descriptors: transit_k.thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors,
            ..old(steps).snapshot_k().thrd_mp.spec_index(receiver_thrd_ptr).view()
        }),
        transit_k.thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view() == if result is Success {
            old(steps).snapshot_k().thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view().update(target_edp_idx as int, Some(payload_edp_ptr))
        } else { old(steps).snapshot_k().thrd_mp.spec_index(receiver_thrd_ptr).view().edp_descriptors.view() },
        transit_k.edp_mp.unchanged_except(&old(steps).snapshot_k().edp_mp, payload_edp_ptr),
        transit_k.edp_mp.spec_index(payload_edp_ptr).being_killed() == old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).being_killed(),
        transit_k.edp_mp.spec_index(payload_edp_ptr).view().queue.view() == old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).view().queue.view(),
        transit_k.edp_mp.spec_index(payload_edp_ptr).view().queue_state == old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).view().queue_state,
        transit_k.edp_mp.spec_index(payload_edp_ptr).view().owning_ctn == old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).view().owning_ctn,
        transit_k.edp_mp.spec_index(payload_edp_ptr).view().owning_thrds.view() == if result is Success {
            old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).view().owning_thrds.view().insert((receiver_thrd_ptr, target_edp_idx))
        } else { old(steps).snapshot_k().edp_mp.spec_index(payload_edp_ptr).view().owning_thrds.view() },
        transit_k.sched_mp.dom() == old(steps).snapshot_k().sched_mp.dom(),
        forall|p: RwLockSchedulerPtr| #![trigger transit_k.sched_mp.spec_index(p)]
            transit_k.sched_mp.dom().contains(p) ==> scheduler_shards_of(transit_k.sched_mp.spec_index(p)) == scheduler_shards_of(old(steps).snapshot_k().sched_mp.spec_index(p)),
        old(steps).snapshot_k().thrd_mp.dom().contains(peer_thrd_ptr),
        old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT,
        old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().state->IPC_TRANSIT_partner == current_thrd_ptr,
        current_thrd_ptr != peer_thrd_ptr,
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, wake_cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        transit_k.thrd_mp.dom().contains(current_thrd_ptr),
        transit_k.thrd_mp.dom().contains(peer_thrd_ptr),
        transit_k.ctn_mp.spec_index(transit_k.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().sched_ptr == peer_sched_ptr,
        ipc_finish_transit_eof_transition_framing(transit_k, *old(krnl), current_thrd_ptr, peer_thrd_ptr, peer_sched_ptr, wake_cpu_id, result),
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IpcEndpoint {
            peer: peer_thrd_ptr, caller_sends: receiver_thrd_ptr == peer_thrd_ptr,
            payload_edp_idx: if receiver_thrd_ptr == peer_thrd_ptr { source_edp_idx } else { target_edp_idx },
        }),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).edp_mp.dom().contains(payload_edp_ptr),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), payload_edp_ptr, TypedLockMode::Write),
        payload_endpoint_lock_perm.state() is WriteLock,
        payload_endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
        payload_endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(payload_edp_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
        !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id: wake_cpu_id }),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).sched_mp.dom().contains(peer_sched_ptr),
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (peer_sched_ptr, wake_cpu_id), TypedLockMode::Write),
        peer_scheduler_lock_perm.state() is WriteLock,
        peer_scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        old(lctx).endpoint_lock_map().dom() =~= set![payload_edp_ptr],
        old(lctx).scheduler_lock_map().dom() =~= set![(peer_sched_ptr, wake_cpu_id)],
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
        result == ipc_endpoint_finish_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(steps).snapshot_k() == *final(krnl),
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
{
    hide(Set::is_empty);
    krnl.wunlock_thread(peer_thrd_ptr, Tracked(&mut *lctx), Tracked(peer_thread_lock_perm));
    krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&current_thread_lock_perm));
    krnl.wunlock_thread(current_thrd_ptr, Tracked(&mut *lctx), Tracked(current_thread_lock_perm));
    krnl.wunlock_scheduler_shard(peer_sched_ptr, wake_cpu_id, Tracked(&mut *lctx), Tracked(peer_scheduler_lock_perm));
    krnl.wunlock_endpoint(payload_edp_ptr, Tracked(&mut *lctx), Tracked(payload_endpoint_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        reveal(ipc_finish_transit_eof_transition_framing);
        assert(kernel_thread_state_changed(&steps.snapshot_k(), &*krnl, peer_thrd_ptr)) by { reveal(kernel_thread_state_changed); };
        let pre_k = steps.snapshot_k();
        let descriptor = if result is Success { Some((receiver_thrd_ptr, target_edp_idx)) } else { None };
        reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
        ipc_endpoint_exit_step_pre_from_k(&pre_k, cpu_id, prc_ptr, current_thrd_ptr, peer_thrd_ptr, payload_edp_ptr, receiver_thrd_ptr, source_edp_idx,
            target_edp_idx, result, wake_cpu_id);
        kernel_peer_scheduled_and_locks_released_implies_u_step(&pre_k, &*krnl, cpu_id, current_thrd_ptr, peer_thrd_ptr, wake_cpu_id, payload_edp_ptr, result, false, descriptor);
        ipc_endpoint_exit_step_from_u(kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, current_thrd_ptr, peer_thrd_ptr, payload_edp_ptr,
            receiver_thrd_ptr, source_edp_idx, target_edp_idx, result, descriptor, wake_cpu_id);
        let ghost old_state = steps.snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().state;
        let ghost new_state = krnl.thrd_mp.spec_index(peer_thrd_ptr).view().state;
        steps.end_kernel_step_thread_state_changed(&*krnl, &*lctx, peer_thrd_ptr, old_state, new_state,);
    }
}
} // verus!
