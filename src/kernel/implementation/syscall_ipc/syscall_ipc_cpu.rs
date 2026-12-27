use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_queue::{ipc_dequeue_endpoint_waiter, ipc_schedule_endpoint_waiter};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_cpu_spec::ipc_cpu_rendezvous_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_cpu_eof::ipc_cpu_rendezvous_eof;
use super::syscall_ipc_transition::ipc_schedule_waiting_peer_and_finish;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_trace::*;

verus! {
    fn finish_ipc_cpu_rendezvous_release(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
        peer_thrd_ptr: RwLockThreadPtr, peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_cpu_set: RwLockCpuSetPtr,
        target_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, Ghost(edp_idx): Ghost<EndpointIdx>, Ghost(waiting_state): Ghost<ThreadState>,
        Ghost(peer_result): Ghost<RetValueType>, Ghost(cpu_transfer): Ghost<Option<(CpuId, RwLockThreadPtr)>>, Ghost(payload): Ghost<IpcPayload>,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>,
        Tracked(peer_thread_lock_perm): Tracked<LockPerm>, Tracked(peer_scheduler_lock_perm): Tracked<LockPerm>,
        Tracked(source_cpu_set_lock_perm): Tracked<LockPerm>, Tracked(target_cpu_set_lock_perm): Tracked<LockPerm>, transfer_cpu_lock_perm: Option<Tracked<LockPerm>>,
        Ghost(source_container): Ghost<RwLockContainerPtr>, Ghost(target_container): Ghost<RwLockContainerPtr>, Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
    )
        requires
            old(krnl).inv(),
            forall|p: RwLockContainerPtr| #![trigger entry_k.ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && entry_k.ctn_mp.dom().contains(p) ==> if entry_lctx.container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { entry_k.ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() && entry_k.ctn_mp.spec_index(p).write_owner_u() == old(steps).snapshot_k().ctn_mp.spec_index(p).write_owner_u() },
            forall|p: RwLockProcessPtr| #![trigger entry_k.prc_mp.spec_index(p)] #![trigger old(steps).snapshot_k().prc_mp.spec_index(p)]
                old(steps).snapshot_k().prc_mp.dom().contains(p) && entry_k.prc_mp.dom().contains(p) ==> if entry_lctx.process_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
                } else { entry_k.prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
            forall|p: RwLockThreadPtr| #![trigger entry_k.thrd_mp.spec_index(p)] #![trigger old(steps).snapshot_k().thrd_mp.spec_index(p)]
                old(steps).snapshot_k().thrd_mp.dom().contains(p) && entry_k.thrd_mp.dom().contains(p) ==> if entry_lctx.thread_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() is None
                } else { entry_k.thrd_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() },
            forall|p: RwLockEndpointPtr| #![trigger entry_k.edp_mp.spec_index(p)] #![trigger old(steps).snapshot_k().edp_mp.spec_index(p)]
                old(steps).snapshot_k().edp_mp.dom().contains(p) && entry_k.edp_mp.dom().contains(p) ==> if entry_lctx.endpoint_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().edp_mp.spec_index(p).locking_thread() is None
                } else { entry_k.edp_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().edp_mp.spec_index(p).locking_thread() },
            forall|p: RwLockPageTableRoot| #![trigger entry_k.pt_mp.spec_index(p)] #![trigger old(steps).snapshot_k().pt_mp.spec_index(p)]
                old(steps).snapshot_k().pt_mp.dom().contains(p) && entry_k.pt_mp.dom().contains(p) ==> if entry_lctx.pagetable_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() is None
                } else { entry_k.pt_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() },
            entry_k.pt_lower == old(steps).snapshot_k().pt_lower,
            forall|p: RwLockPageTableRoot| #![trigger entry_k.it_mp.spec_index(p)] #![trigger old(steps).snapshot_k().it_mp.spec_index(p)]
                old(steps).snapshot_k().it_mp.dom().contains(p) && entry_k.it_mp.dom().contains(p) ==> if entry_lctx.iommu_table_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() is None
                } else { entry_k.it_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() },
            forall|i: CpuId| #![trigger entry_k.cpu_arr.spec_index(i)] #![trigger old(steps).snapshot_k().cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> if entry_lctx.cpu_lock_map().dom().contains(i) {
                    old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() is None
                } else { entry_k.cpu_arr.spec_index(i).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() },
            old(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            index_valid(NUM_CPUS, transfer_cpu_id),
            current_thrd_ptr != peer_thrd_ptr,
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.being_killed(),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
            !(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is IPC_TRANSIT),
            !(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is KILLED),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            current_thread_lock_perm.state() is WriteLock,
            current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
            !(old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT),
            !(old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is KILLED),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
            peer_thread_lock_perm.state() is WriteLock,
            peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            old(krnl).sched_mp.dom().contains(peer_sched_ptr),
            index_valid(NUM_CPUS, wake_cpu_id),
            typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (peer_sched_ptr, wake_cpu_id), TypedLockMode::Write),
            peer_scheduler_lock_perm.state() is WriteLock,
            peer_scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().locking_thread()->Write_lock_id,
            source_cpu_set != target_cpu_set,
            old(krnl).cpu_set_mp.dom().contains(source_cpu_set),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), source_cpu_set, TypedLockMode::Write),
            source_cpu_set_lock_perm.state() is WriteLock,
            source_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
            source_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread()->Write_lock_id,
            old(krnl).cpu_set_mp.dom().contains(target_cpu_set),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), target_cpu_set, TypedLockMode::Write),
            target_cpu_set_lock_perm.state() is WriteLock,
            target_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
            target_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread()->Write_lock_id,
            !old(krnl).cpu_set_mp.spec_index(source_cpu_set).being_killed() && !old(krnl).cpu_set_mp.spec_index(target_cpu_set).being_killed(),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= if transfer_cpu_lock_perm is Some { set![cpu_id, transfer_cpu_id] } else { set![cpu_id] },
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
            old(lctx).scheduler_lock_map().dom() =~= set![(peer_sched_ptr, wake_cpu_id)],
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom() =~= set![source_cpu_set, target_cpu_set],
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
            entry_lctx.container_lock_map().dom().is_empty(),
            entry_lctx.process_lock_map().dom().is_empty(),
            entry_lctx.thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
            entry_lctx.endpoint_lock_map().dom() =~= set![edp_ptr],
            entry_lctx.pagetable_lock_map().dom().is_empty(),
            entry_lctx.pagetable_window_lock_map().dom().is_empty(),
            entry_lctx.iommu_table_lock_map().dom().is_empty(),
            entry_lctx.cpu_lock_map().dom() =~= set![cpu_id],
            entry_k.cpu_set_mp == old(steps).snapshot_k().cpu_set_mp,
            entry_k.cpu_set_mp.spec_index(source_cpu_set).locking_thread() is None,
            entry_k.cpu_set_mp.spec_index(target_cpu_set).locking_thread() is None,
            cpu_transfer is Some ==> entry_k.cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None,
            ipc_cpu_rendezvous_eof_transition_framing(
                entry_k, *old(krnl), peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id, source_container, target_container, source_cpu_set, target_cpu_set,
                transfer_cpu_id, cpu_transfer is Some, peer_result, old(lctx).thread_id(),
            ),
            ({
                let snap = old(steps).snapshot_k();
                &&& snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(snap.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn).view_rodata().view().cpu_set).locking_thread() is None
                &&& snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(snap.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().cpu_set).locking_thread() is None
            }),
            kernel_ipc_rendezvous_fields(&old(steps).snapshot_k(), old(krnl), cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, None),
            ({
                let result = ipc_rendezvous_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload);
                &&& peer_result == ipc_peer_result(payload, result, old(steps).snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().state)
                &&& cpu_transfer == ipc_cpu_transfer(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, payload, result)
            }),
            payload is Cpu || payload is ReceiveCpu,
            (transfer_cpu_lock_perm is Some) == (cpu_transfer is Some),
            transfer_cpu_lock_perm is Some ==> {
                let transfer_perm = transfer_cpu_lock_perm.unwrap().view();
                &&& transfer_cpu_id != cpu_id
                &&& typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), transfer_cpu_id, TypedLockMode::Write)
                &&& old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().being_killed() == false
                &&& transfer_perm.state() is WriteLock
                &&& transfer_perm.thread_id() == old(lctx).thread_id()
                &&& transfer_perm.token() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id
                &&& old(krnl).cpu_hw_cr3_pcid[transfer_cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_pcid)
            },
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view(),
            final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view(),
            final(steps).snapshot_k() == *final(krnl),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
            ipc_rendezvous_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload),
            ipc_rendezvous_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload),
    {
        unlock_ipc_cpu_rendezvous_locks(
            krnl, Tracked(&mut *lctx), cpu_id, current_thrd_ptr, edp_ptr, peer_thrd_ptr, peer_sched_ptr, wake_cpu_id, source_cpu_set, target_cpu_set, transfer_cpu_id,
            Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm), Tracked(peer_scheduler_lock_perm),
            Tracked(source_cpu_set_lock_perm), Tracked(target_cpu_set_lock_perm), transfer_cpu_lock_perm,
        );
        proof {
            assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
            assert(kernel_ipc_rendezvous_fields(&steps.snapshot_k(), &*krnl, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, None)
                && krnl.cpu_regs.view().view() == steps.snapshot_k().cpu_regs.view().view() && krnl.cpu_trap_frame.view().view() == steps.snapshot_k().cpu_trap_frame.view().view()
                && krnl.cpu_fp.view().view() == steps.snapshot_k().cpu_fp.view().view()) by { reveal(kernel_ipc_rendezvous_fields); };
            reveal(ipc_cpu_rendezvous_eof_transition_framing);
            steps.end_kernel_step_ipc_rendezvous(&*krnl, &*lctx, cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, None, payload, true, false);
            assert({
                &&& ipc_rendezvous_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload)
                &&& ipc_rendezvous_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state, payload)
            }) by {
                ipc_rendezvous_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, current_thrd_ptr, edp_ptr, edp_idx, waiting_state,
                    peer_thrd_ptr, peer_result, cpu_transfer, None, payload, true, false, old(steps).snapshot_k());
            };
        }
    }

    /// Releases every lock held by the CPU-payload rendezvous; only lock states move, and exactly the held ones become unlocked.
    fn unlock_ipc_cpu_rendezvous_locks(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
        peer_thrd_ptr: RwLockThreadPtr, peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr,
        transfer_cpu_id: CpuId, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>,
        Tracked(peer_thread_lock_perm): Tracked<LockPerm>, Tracked(peer_scheduler_lock_perm): Tracked<LockPerm>,
        Tracked(source_cpu_set_lock_perm): Tracked<LockPerm>, Tracked(target_cpu_set_lock_perm): Tracked<LockPerm>, transfer_cpu_lock_perm: Option<Tracked<LockPerm>>,
    )
        requires
            old(krnl).inv(),
            old(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
            index_valid(NUM_CPUS, transfer_cpu_id),
            current_thrd_ptr != peer_thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
            !(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is IPC_TRANSIT),
            !(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is KILLED),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            current_thread_lock_perm.state() is WriteLock,
            current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
            !(old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT),
            !(old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is KILLED),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
            peer_thread_lock_perm.state() is WriteLock,
            peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            old(krnl).sched_mp.dom().contains(peer_sched_ptr),
            index_valid(NUM_CPUS, wake_cpu_id),
            typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (peer_sched_ptr, wake_cpu_id), TypedLockMode::Write),
            peer_scheduler_lock_perm.state() is WriteLock,
            peer_scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view().locking_thread()->Write_lock_id,
            source_cpu_set != target_cpu_set,
            old(krnl).cpu_set_mp.dom().contains(source_cpu_set),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), source_cpu_set, TypedLockMode::Write),
            source_cpu_set_lock_perm.state() is WriteLock,
            source_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
            source_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread()->Write_lock_id,
            old(krnl).cpu_set_mp.dom().contains(target_cpu_set),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), target_cpu_set, TypedLockMode::Write),
            target_cpu_set_lock_perm.state() is WriteLock,
            target_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
            target_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread()->Write_lock_id,
            !old(krnl).cpu_set_mp.spec_index(source_cpu_set).being_killed() && !old(krnl).cpu_set_mp.spec_index(target_cpu_set).being_killed(),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= if transfer_cpu_lock_perm is Some { set![cpu_id, transfer_cpu_id] } else { set![cpu_id] },
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
            old(lctx).scheduler_lock_map().dom() =~= set![(peer_sched_ptr, wake_cpu_id)],
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom() =~= set![source_cpu_set, target_cpu_set],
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
            transfer_cpu_lock_perm is Some ==> {
                let transfer_perm = transfer_cpu_lock_perm.unwrap().view();
                &&& transfer_cpu_id != cpu_id
                &&& typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), transfer_cpu_id, TypedLockMode::Write)
                &&& old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().being_killed() == false
                &&& transfer_perm.state() is WriteLock
                &&& transfer_perm.thread_id() == old(lctx).thread_id()
                &&& transfer_perm.token() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id
                &&& old(krnl).cpu_hw_cr3_pcid[transfer_cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_pcid)
            },
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, cpu_set_mp: final(krnl).cpu_set_mp, thrd_mp: final(krnl).thrd_mp, sched_mp: final(krnl).sched_mp, edp_mp: final(krnl).edp_mp, ..*old(krnl) }),
            final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)),
            forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> {
                &&& final(krnl).cpu_arr.spec_index(i).value.view().view() == old(krnl).cpu_arr.spec_index(i).value.view().view()
                &&& final(krnl).cpu_arr.spec_index(i).value.killer_info() == old(krnl).cpu_arr.spec_index(i).value.killer_info()
                &&& final(krnl).cpu_arr.spec_index(i).value.locking_thread() == if old(lctx).cpu_lock_map().dom().contains(i) { RwLockState::None } else { old(krnl).cpu_arr.spec_index(i).value.locking_thread() }
            },
            final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
            forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)] old(krnl).thrd_mp.dom().contains(t) ==> {
                &&& final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view()
                &&& final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed()
                &&& final(krnl).thrd_mp.spec_index(t).locking_thread() == if old(lctx).thread_lock_map().dom().contains(t) { RwLockState::None } else { old(krnl).thrd_mp.spec_index(t).locking_thread() }
            },
            final(krnl).edp_mp.dom() == old(krnl).edp_mp.dom(),
            forall|e: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(e)] old(krnl).edp_mp.dom().contains(e) ==> {
                &&& final(krnl).edp_mp.spec_index(e).view() == old(krnl).edp_mp.spec_index(e).view()
                &&& final(krnl).edp_mp.spec_index(e).being_killed() == old(krnl).edp_mp.spec_index(e).being_killed()
                &&& final(krnl).edp_mp.spec_index(e).locking_thread() == if old(lctx).endpoint_lock_map().dom().contains(e) { RwLockState::None } else { old(krnl).edp_mp.spec_index(e).locking_thread() }
            },
            final(krnl).cpu_set_mp.dom() == old(krnl).cpu_set_mp.dom(),
            forall|p: RwLockCpuSetPtr| #![trigger final(krnl).cpu_set_mp.spec_index(p)] old(krnl).cpu_set_mp.dom().contains(p) ==>
                final(krnl).cpu_set_mp.spec_index(p).locking_thread() == if old(lctx).cpu_set_lock_map().dom().contains(p) { RwLockState::None } else { old(krnl).cpu_set_mp.spec_index(p).locking_thread() }
                    && final(krnl).cpu_set_mp.spec_index(p).being_killed() == old(krnl).cpu_set_mp.spec_index(p).being_killed(),
            forall|c: RwLockContainerPtr| #![trigger final(krnl).sched_mp.spec_index(final(krnl).ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
                old(krnl).ctn_mp.dom().contains(c) ==> scheduler_shards_of(final(krnl).sched_mp.spec_index(final(krnl).ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
                    == scheduler_shards_of(old(krnl).sched_mp.spec_index(old(krnl).ctn_mp.spec_index(c).view_rodata().view().sched_ptr)),
    {
        hide(typed_lock_maps_aligned);
        if let Some(transfer_perm) = transfer_cpu_lock_perm { krnl.wunlock_cpu(transfer_cpu_id, Tracked(&mut *lctx), transfer_perm); }
        krnl.wunlock_cpu_set(target_cpu_set, Tracked(&mut *lctx), Tracked(target_cpu_set_lock_perm));
        krnl.wunlock_cpu_set(source_cpu_set, Tracked(&mut *lctx), Tracked(source_cpu_set_lock_perm));
        krnl.wunlock_thread(peer_thrd_ptr, Tracked(&mut *lctx), Tracked(peer_thread_lock_perm));
        krnl.wunlock_thread(current_thrd_ptr, Tracked(&mut *lctx), Tracked(current_thread_lock_perm));
        krnl.wunlock_scheduler_shard(peer_sched_ptr, wake_cpu_id, Tracked(&mut *lctx), Tracked(peer_scheduler_lock_perm));
        krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }
    }

    /// When `transfer` holds, write-locks the closed transfer CPU and moves it from the source CPU set into the target container's CPU set;
    /// otherwise leaves the kernel and the lock context unchanged.
    fn ipc_transfer_off_cpu(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, transfer: bool, transfer_cpu_id: CpuId, source_cpu_set: RwLockCpuSetPtr,
        target_cpu_set: RwLockCpuSetPtr, target_container: RwLockContainerPtr, target_container_depth: usize,
        Tracked(source_cpu_set_lock_perm): Tracked<&LockPerm>, Tracked(target_cpu_set_lock_perm): Tracked<&LockPerm>,
    ) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            index_valid(NUM_CPUS, transfer_cpu_id),
            source_cpu_set != target_cpu_set,
            old(krnl).cpu_set_mp.dom().contains(source_cpu_set),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), source_cpu_set, TypedLockMode::Write),
            source_cpu_set_lock_perm.state() is WriteLock,
            source_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
            source_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread()->Write_lock_id,
            old(krnl).cpu_set_mp.dom().contains(target_cpu_set),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), target_cpu_set, TypedLockMode::Write),
            target_cpu_set_lock_perm.state() is WriteLock,
            target_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
            target_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread()->Write_lock_id,
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            transfer ==> !old(lctx).cpu_lock_map().dom().contains(transfer_cpu_id),
            transfer ==> old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
            transfer ==> old(krnl).cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
            transfer ==> !old(krnl).cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id),
        ensures
            (ret is Some) == transfer,
            !transfer ==> *final(krnl) == *old(krnl) && *final(lctx) == *old(lctx),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_set_mp: final(krnl).cpu_set_mp, ..*old(krnl) }),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            transfer ==> typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Cpu(transfer_cpu_id), TypedHeldLock { lock_id: final(krnl).cpu_arr.lock_id_by_index(transfer_cpu_id), mode: TypedLockMode::Write }),
            transfer ==> {
                let transfer_perm = ret->Some_0.view();
                &&& old(krnl).cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None
                &&& transfer_perm.state() is WriteLock
                &&& transfer_perm.thread_id() == old(lctx).thread_id()
                &&& transfer_perm.token() == final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id
                &&& final(krnl).cpu_hw_cr3_pcid[transfer_cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_pcid)
            },
            final(krnl).cpu_arr.inv(),
            final(krnl).cpu_arr.view().len() == old(krnl).cpu_arr.view().len(),
            forall|cpu_i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(cpu_i)] #![trigger final(krnl).cpu_arr.spec_index(cpu_i)]
                index_valid(NUM_CPUS, cpu_i) && (!transfer || cpu_i != transfer_cpu_id) ==> final(krnl).cpu_arr.spec_index(cpu_i) == old(krnl).cpu_arr.spec_index(cpu_i),
            transfer ==> {
                let before = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view();
                let after = final(krnl).cpu_arr.spec_index(transfer_cpu_id).view();
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& !before.locked()
                &&& after.view().kernel_call_perm() == before.view().kernel_call_perm()
                &&& after.being_killed() == before.being_killed() && !after.being_killed()
                &&& after.locking_thread() is Write
                &&& after.locking_thread()->Write_thrd_id == old(lctx).thread_id()
                &&& after.view().view() == CpuView { owning_ctn: target_container, ctn_depth: target_container_depth, ..before.view().view() }
                &&& after.view().wf()
            },
            final(krnl).cpu_set_mp.perms_wf(),
            final(krnl).cpu_set_mp.dom() == old(krnl).cpu_set_mp.dom(),
            final(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread() == old(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread(),
            final(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread() == old(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread(),
            final(krnl).cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.wf(),
            final(krnl).cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.wf(),
            forall|key: RwLockCpuSetPtr| #![trigger old(krnl).cpu_set_mp.spec_index(key)] #![trigger final(krnl).cpu_set_mp.spec_index(key)]
                old(krnl).cpu_set_mp.dom().contains(key) && key != source_cpu_set && key != target_cpu_set ==> final(krnl).cpu_set_mp.spec_index(key) == old(krnl).cpu_set_mp.spec_index(key),
            ({
                let before = old(krnl).cpu_set_mp.spec_index(source_cpu_set);
                let after = final(krnl).cpu_set_mp.spec_index(source_cpu_set);
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& transfer ==> {
                    &&& after.view().owned_cpus.view() == before.view().owned_cpus.view().remove(transfer_cpu_id)
                    &&& after.view().owned_cpus.off_view() == before.view().owned_cpus.off_view().remove(transfer_cpu_id)
                    &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, false)
                    &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, false)
                    &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int - 1
                }
            }),
            ({
                let before = old(krnl).cpu_set_mp.spec_index(target_cpu_set);
                let after = final(krnl).cpu_set_mp.spec_index(target_cpu_set);
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& transfer ==> {
                    &&& after.view().owned_cpus.view() == before.view().owned_cpus.view().insert(transfer_cpu_id)
                    &&& after.view().owned_cpus.off_view() == before.view().owned_cpus.off_view().insert(transfer_cpu_id)
                    &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, true)
                    &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, true)
                    &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int + 1
                }
            }),
    {
        proof {
            assert(krnl.cpu_arr.inv() && krnl.cpu_set_mp.perms_wf() && krnl.cpu_set_mp.spec_index(source_cpu_set).inv() && krnl.cpu_set_mp.spec_index(target_cpu_set).inv()) by {
                cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view());
                cpu_set_objects_wf_implies_map_perms_wf(krnl.cpu_set_mp);
                cpu_set_objects_wf_at(krnl.cpu_set_mp, source_cpu_set); cpu_set_objects_wf_at(krnl.cpu_set_mp, target_cpu_set);
            };
        }
        if !transfer { return None; }
        let transfer_perm = krnl.wlock_off_cpu(transfer_cpu_id, source_cpu_set, Tracked(&mut *lctx));
        proof { assert(krnl.cpu_op.view().view()[transfer_cpu_id as int] is Off) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, transfer_cpu_id); }; }
        ipc_transfer_off_cpu_commit(krnl, Tracked(&*lctx), transfer_cpu_id, source_cpu_set, target_cpu_set, target_container, target_container_depth,
            Tracked(transfer_perm.borrow()), Tracked(source_cpu_set_lock_perm), Tracked(target_cpu_set_lock_perm));
        Some(transfer_perm)
    }

    /// Moves the write-held Off CPU `transfer_cpu_id` from the source CPU set into the target CPU set and into the target container.
    fn ipc_transfer_off_cpu_commit(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, transfer_cpu_id: CpuId, source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr,
        target_container: RwLockContainerPtr, target_container_depth: usize, Tracked(transfer_cpu_lock_perm): Tracked<&LockPerm>,
        Tracked(source_cpu_set_lock_perm): Tracked<&LockPerm>, Tracked(target_cpu_set_lock_perm): Tracked<&LockPerm>,
    )
        requires
            old(krnl).inv(),
            typed_lock_maps_aligned(old(krnl), lctx),
            index_valid(NUM_CPUS, transfer_cpu_id),
            source_cpu_set != target_cpu_set,
            old(krnl).cpu_set_mp.dom().contains(source_cpu_set),
            typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), source_cpu_set, TypedLockMode::Write),
            source_cpu_set_lock_perm.state() is WriteLock,
            source_cpu_set_lock_perm.thread_id() == lctx.thread_id(),
            source_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread()->Write_lock_id,
            old(krnl).cpu_set_mp.dom().contains(target_cpu_set),
            typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), target_cpu_set, TypedLockMode::Write),
            target_cpu_set_lock_perm.state() is WriteLock,
            target_cpu_set_lock_perm.thread_id() == lctx.thread_id(),
            target_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), transfer_cpu_id, TypedLockMode::Write),
            transfer_cpu_lock_perm.state() is WriteLock,
            transfer_cpu_lock_perm.thread_id() == lctx.thread_id(),
            transfer_cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().is_init(),
            old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().wf(),
            old(krnl).cpu_op.view().view()[transfer_cpu_id as int] is Off,
            old(krnl).cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
            !old(krnl).cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id),
        ensures
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_set_mp: final(krnl).cpu_set_mp, ..*old(krnl) }),
            typed_lock_maps_aligned(final(krnl), lctx),
            final(krnl).cpu_arr.lock_id_by_index(transfer_cpu_id) == old(krnl).cpu_arr.lock_id_by_index(transfer_cpu_id),
            final(krnl).cpu_arr.inv(),
            final(krnl).cpu_arr.view().len() == old(krnl).cpu_arr.view().len(),
            forall|cpu_i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(cpu_i)] #![trigger final(krnl).cpu_arr.spec_index(cpu_i)]
                index_valid(NUM_CPUS, cpu_i) && cpu_i != transfer_cpu_id ==> final(krnl).cpu_arr.spec_index(cpu_i) == old(krnl).cpu_arr.spec_index(cpu_i),
            ({
                let before = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view();
                let after = final(krnl).cpu_arr.spec_index(transfer_cpu_id).view();
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.view().kernel_call_perm() == before.view().kernel_call_perm()
                &&& after.being_killed() == before.being_killed()
                &&& after.locking_thread() == before.locking_thread()
                &&& after.view().view() == CpuView { owning_ctn: target_container, ctn_depth: target_container_depth, ..before.view().view() }
                &&& after.view().wf()
            }),
            final(krnl).cpu_set_mp.perms_wf(),
            final(krnl).cpu_set_mp.dom() == old(krnl).cpu_set_mp.dom(),
            final(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread() == old(krnl).cpu_set_mp.spec_index(source_cpu_set).locking_thread(),
            final(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread() == old(krnl).cpu_set_mp.spec_index(target_cpu_set).locking_thread(),
            final(krnl).cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.wf(),
            final(krnl).cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.wf(),
            forall|key: RwLockCpuSetPtr| #![trigger old(krnl).cpu_set_mp.spec_index(key)] #![trigger final(krnl).cpu_set_mp.spec_index(key)]
                old(krnl).cpu_set_mp.dom().contains(key) && key != source_cpu_set && key != target_cpu_set ==> final(krnl).cpu_set_mp.spec_index(key) == old(krnl).cpu_set_mp.spec_index(key),
            ({
                let before = old(krnl).cpu_set_mp.spec_index(source_cpu_set);
                let after = final(krnl).cpu_set_mp.spec_index(source_cpu_set);
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& after.view().owned_cpus.view() == before.view().owned_cpus.view().remove(transfer_cpu_id)
                &&& after.view().owned_cpus.off_view() == before.view().owned_cpus.off_view().remove(transfer_cpu_id)
                &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, false)
                &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, false)
                &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int - 1
            }),
            ({
                let before = old(krnl).cpu_set_mp.spec_index(target_cpu_set);
                let after = final(krnl).cpu_set_mp.spec_index(target_cpu_set);
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& after.view().owned_cpus.view() == before.view().owned_cpus.view().insert(transfer_cpu_id)
                &&& after.view().owned_cpus.off_view() == before.view().owned_cpus.off_view().insert(transfer_cpu_id)
                &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, true)
                &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, true)
                &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int + 1
            }),
    {
        proof {
            assert(krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, transfer_cpu_id); };
            assert(krnl.cpu_arr.inv() && krnl.cpu_set_mp.perms_wf() && krnl.cpu_set_mp.spec_index(source_cpu_set).inv() && krnl.cpu_set_mp.spec_index(target_cpu_set).inv()) by {
                cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_set_objects_wf_implies_map_perms_wf(krnl.cpu_set_mp);
                cpu_set_objects_wf_at(krnl.cpu_set_mp, source_cpu_set); cpu_set_objects_wf_at(krnl.cpu_set_mp, target_cpu_set);
            };
        }
        let source_set = krnl.cpu_set_mp.borrow_mut_typed(source_cpu_set, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), Tracked(source_cpu_set_lock_perm));
        source_set.owned_cpus.remove(transfer_cpu_id);
        let target_set = krnl.cpu_set_mp.borrow_mut_typed(target_cpu_set, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), Tracked(target_cpu_set_lock_perm));
        target_set.owned_cpus.insert_off(transfer_cpu_id);
        let transfer_cpu = krnl.cpu_arr.borrow_mut_typed(transfer_cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), Tracked(transfer_cpu_lock_perm));
        transfer_cpu.transfer_off_cpu_to_container(target_container, target_container_depth);
        proof { assert(typed_lock_maps_aligned(&*krnl, lctx)) by { reveal(LockedArray::typed_lock_map_aligned); }; }
    }

    /// Write-locks the source and target CPU sets in address order and the peer's scheduler shard, checks that
    /// `transfer_cpu_id` is a closed CPU of the source container, and on success moves it into the target container.
    fn ipc_lock_cpu_sets_and_transfer_cpu(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr,
        source_container: RwLockContainerPtr, target_container: RwLockContainerPtr, target_container_depth: usize, source_cpu_set: RwLockCpuSetPtr,
        target_cpu_set: RwLockCpuSetPtr, peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, transfer_cpu_id: CpuId,
    ) -> (ret: (RetValueType, Tracked<LockPerm>, Tracked<LockPerm>, Tracked<LockPerm>, Option<Tracked<LockPerm>>))
        requires
            old(lctx).cpu_id() == cpu_id,
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            index_valid(NUM_CPUS, cpu_id),
            index_valid(NUM_CPUS, wake_cpu_id),
            index_valid(NUM_CPUS, transfer_cpu_id),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
            old(krnl).ctn_mp.dom().contains(source_container),
            old(krnl).ctn_mp.dom().contains(target_container),
            old(krnl).ctn_mp.spec_index(source_container).view_rodata().view().cpu_set == source_cpu_set,
            old(krnl).ctn_mp.spec_index(target_container).view_rodata().view().cpu_set == target_cpu_set,
            source_cpu_set != target_cpu_set,
            old(krnl).cpu_set_mp.dom().contains(source_cpu_set),
            old(krnl).cpu_set_mp.dom().contains(target_cpu_set),
            !old(krnl).cpu_set_mp.spec_index(source_cpu_set).being_killed(),
            !old(krnl).cpu_set_mp.spec_index(target_cpu_set).being_killed(),
            old(krnl).sched_mp.dom().contains(peer_sched_ptr),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).page_lock_map() == old(lctx).page_lock_map(),
            final(lctx).container_lock_map() == old(lctx).container_lock_map(),
            final(lctx).process_lock_map() == old(lctx).process_lock_map(),
            final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
            final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
            final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
            final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
            final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
            final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
            final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
            final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
            final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
            final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
            final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
            final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
            final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
            final(lctx).cpu_lock_map().dom() =~= if ret.4 is Some { set![cpu_id, transfer_cpu_id] } else { set![cpu_id] },
            typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            final(lctx).cpu_set_lock_map().dom() =~= set![source_cpu_set, target_cpu_set],
            typed_lock_map_contains_mode(final(lctx).cpu_set_lock_map(), source_cpu_set, TypedLockMode::Write),
            typed_lock_map_contains_mode(final(lctx).cpu_set_lock_map(), target_cpu_set, TypedLockMode::Write),
            final(lctx).scheduler_lock_map().dom() =~= set![(peer_sched_ptr, wake_cpu_id)],
            typed_lock_map_contains_mode(final(lctx).scheduler_lock_map(), (peer_sched_ptr, wake_cpu_id), TypedLockMode::Write),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_set_mp: final(krnl).cpu_set_mp, sched_mp: final(krnl).sched_mp, cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
            final(krnl).cpu_op == old(krnl).cpu_op,
            ({
                let transfer_cpu = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view();
                &&& ret.0 == if transfer_cpu.owning_ctn != source_container { RetValueType::ErrorIpcCpuOwnerMismatch }
                    else if !(transfer_cpu.state is Off) { RetValueType::ErrorIpcCpuNotOff } else { RetValueType::Success }
            }),
            ret.0 is Success ==> {
                &&& transfer_cpu_id != cpu_id
                &&& old(krnl).cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
                &&& old(krnl).cpu_set_mp.spec_index(source_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
                &&& !old(krnl).cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            },
            (ret.4 is Some) == (ret.0 is Success),
            ret.4 is Some ==> {
                let transfer_perm = ret.4.unwrap().view();
                &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), transfer_cpu_id, TypedLockMode::Write)
                &&& old(krnl).cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None
                &&& transfer_perm.state() is WriteLock
                &&& transfer_perm.thread_id() == old(lctx).thread_id()
                &&& transfer_perm.token() == final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id
                &&& final(krnl).cpu_hw_cr3_pcid[transfer_cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_pcid)
            },
            final(krnl).cpu_arr.inv(),
            final(krnl).cpu_arr.view().len() == old(krnl).cpu_arr.view().len(),
            forall|cpu_i: CpuId| #![trigger old(krnl).cpu_arr.spec_index(cpu_i)] #![trigger final(krnl).cpu_arr.spec_index(cpu_i)]
                index_valid(NUM_CPUS, cpu_i) && (!(ret.0 is Success) || cpu_i != transfer_cpu_id) ==> final(krnl).cpu_arr.spec_index(cpu_i) == old(krnl).cpu_arr.spec_index(cpu_i),
            ret.0 is Success ==> {
                let before = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view();
                let after = final(krnl).cpu_arr.spec_index(transfer_cpu_id).view();
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& !before.locked()
                &&& after.view().kernel_call_perm() == before.view().kernel_call_perm()
                &&& after.being_killed() == before.being_killed() && !after.being_killed()
                &&& after.locking_thread() is Write
                &&& after.locking_thread()->Write_thrd_id == old(lctx).thread_id()
                &&& after.view().view() == CpuView { owning_ctn: target_container, ctn_depth: target_container_depth, ..before.view().view() }
                &&& after.view().wf()
            },
            final(krnl).cpu_set_mp.perms_wf(),
            final(krnl).cpu_set_mp.dom() == old(krnl).cpu_set_mp.dom(),
            forall|key: RwLockCpuSetPtr| #![trigger old(krnl).cpu_set_mp.spec_index(key)] #![trigger final(krnl).cpu_set_mp.spec_index(key)]
                old(krnl).cpu_set_mp.dom().contains(key) && key != source_cpu_set && key != target_cpu_set ==> final(krnl).cpu_set_mp.spec_index(key) == old(krnl).cpu_set_mp.spec_index(key),
            ({
                let before = old(krnl).cpu_set_mp.spec_index(source_cpu_set);
                let after = final(krnl).cpu_set_mp.spec_index(source_cpu_set);
                &&& before.locking_thread() is None
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.locking_thread() is Write
                &&& after.locking_thread()->Write_thrd_id == old(lctx).thread_id()
                &&& ret.1.view().state() is WriteLock
                &&& ret.1.view().thread_id() == old(lctx).thread_id()
                &&& ret.1.view().token() == after.locking_thread()->Write_lock_id
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& after.view().owned_cpus.wf()
                &&& !(ret.0 is Success) ==> after.view().owned_cpus == before.view().owned_cpus
                &&& ret.0 is Success ==> {
                    &&& after.view().owned_cpus.view() == before.view().owned_cpus.view().remove(transfer_cpu_id)
                    &&& after.view().owned_cpus.off_view() == before.view().owned_cpus.off_view().remove(transfer_cpu_id)
                    &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, false)
                    &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, false)
                    &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int - 1
                }
            }),
            ({
                let before = old(krnl).cpu_set_mp.spec_index(target_cpu_set);
                let after = final(krnl).cpu_set_mp.spec_index(target_cpu_set);
                &&& before.locking_thread() is None
                &&& after.is_init() == before.is_init()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.view_ghost() == before.view_ghost()
                &&& after.being_killed() == before.being_killed()
                &&& after.locking_thread() is Write
                &&& after.locking_thread()->Write_thrd_id == old(lctx).thread_id()
                &&& ret.2.view().state() is WriteLock
                &&& ret.2.view().thread_id() == old(lctx).thread_id()
                &&& ret.2.view().token() == after.locking_thread()->Write_lock_id
                &&& after.view().owning_ctn == before.view().owning_ctn
                &&& after.view().owned_cpus.wf()
                &&& !(ret.0 is Success) ==> after.view().owned_cpus == before.view().owned_cpus
                &&& ret.0 is Success ==> {
                    &&& after.view().owned_cpus.view() == before.view().owned_cpus.view().insert(transfer_cpu_id)
                    &&& after.view().owned_cpus.off_view() == before.view().owned_cpus.off_view().insert(transfer_cpu_id)
                    &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, true)
                    &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, true)
                    &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int + 1
                }
            }),
            scheduler_objects_wf(final(krnl).sched_mp),
            final(krnl).sched_mp.unchanged_except(&old(krnl).sched_mp, peer_sched_ptr),
            final(krnl).sched_mp.spec_index(peer_sched_ptr).inv(),
            final(krnl).sched_mp.spec_index(peer_sched_ptr).owning_ctn == old(krnl).sched_mp.spec_index(peer_sched_ptr).owning_ctn,
            final(krnl).sched_mp.spec_index(peer_sched_ptr).shards.unchanged_except(&old(krnl).sched_mp.spec_index(peer_sched_ptr).shards, wake_cpu_id),
            final(krnl).sched_mp.spec_index(peer_sched_ptr).shards.lock_id_by_index(wake_cpu_id) == old(krnl).sched_mp.spec_index(peer_sched_ptr).shards.lock_id_by_index(wake_cpu_id),
            scheduler_shards_of(final(krnl).sched_mp.spec_index(peer_sched_ptr)) == scheduler_shards_of(old(krnl).sched_mp.spec_index(peer_sched_ptr)),
            wlock_ensures(old(krnl).sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view(), final(krnl).sched_mp.spec_index(peer_sched_ptr).shards.spec_index(wake_cpu_id).view(),
                old(krnl).sched_mp.spec_index(peer_sched_ptr).shards.lock_id_by_index(wake_cpu_id), final(lctx), ret.3.view()),
    {
        let (first_cpu_set, second_cpu_set) = if source_cpu_set < target_cpu_set { (source_cpu_set, target_cpu_set) } else { (target_cpu_set, source_cpu_set) };
        let first_perm = krnl.wlock_cpu_set(first_cpu_set, Tracked(&mut *lctx));
        let second_perm = krnl.wlock_cpu_set(second_cpu_set, Tracked(&mut *lctx));
        let (Tracked(source_cpu_set_lock_perm), Tracked(target_cpu_set_lock_perm)) = if source_cpu_set < target_cpu_set { (first_perm, second_perm) } else { (second_perm, first_perm) };
        let Tracked(peer_scheduler_lock_perm) = krnl.wlock_scheduler_shard(peer_sched_ptr, wake_cpu_id, Tracked(&mut *lctx));
        let source_set = krnl.cpu_set_mp.borrow_typed(source_cpu_set, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&source_cpu_set_lock_perm));
        let result = if !source_set.owned_cpus.contains(transfer_cpu_id) {
            RetValueType::ErrorIpcCpuOwnerMismatch
        } else if !source_set.owned_cpus.is_off(transfer_cpu_id) {
            RetValueType::ErrorIpcCpuNotOff
        } else { RetValueType::Success };
        proof {
            assert({
                let transfer_cpu = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view();
                &&& result == if transfer_cpu.owning_ctn != source_container { RetValueType::ErrorIpcCpuOwnerMismatch }
                    else if !(transfer_cpu.state is Off) { RetValueType::ErrorIpcCpuNotOff } else { RetValueType::Success }
                &&& result is Success ==> {
                    &&& transfer_cpu_id != cpu_id
                    &&& !lctx.cpu_lock_map().dom().contains(transfer_cpu_id)
                    &&& !krnl.cpu_set_mp.spec_index(target_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
                }
            }) by {
                container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, transfer_cpu_id); container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, source_container, transfer_cpu_id);
                container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, target_container, transfer_cpu_id);
            };
        }
        let transfer_cpu_lock_perm = ipc_transfer_off_cpu(
            krnl, Tracked(&mut *lctx), matches!(result, RetValueType::Success), transfer_cpu_id, source_cpu_set, target_cpu_set, target_container, target_container_depth,
            Tracked(&source_cpu_set_lock_perm), Tracked(&target_cpu_set_lock_perm),
        );
        (result, Tracked(source_cpu_set_lock_perm), Tracked(target_cpu_set_lock_perm), Tracked(peer_scheduler_lock_perm), transfer_cpu_lock_perm)
    }

    /// The wake-up of the peer's last cpu `wake_cpu_id` in the Release phase, when it is another cpu (`ipi_wake_for_work`).
    /// Afterwards `wake_cpu_id` is not an Idle cpu halting with no vector pending: it received the vector, or it does not
    /// exist and stays Off.
    #[inline(always)]
    fn ipc_cpu_wake_peer_cpu(krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, cpu_id: CpuId, wake_cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, wake_cpu_id),
            lctx.lock_phase() is Release,
            old(krnl).cpu_op.view().view()[wake_cpu_id as int] is Idle ==> cpu_present(wake_cpu_id),
            old(krnl).cpu_op.view().interrupts().len() == NUM_CPUS,
        ensures
            *final(krnl) == (KernelK { cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
            cpu_op_unchanged_or_wake_raised(old(krnl).cpu_op.view(), final(krnl).cpu_op.view(), wake_cpu_id),
            wake_cpu_id != cpu_id ==> !(final(krnl).cpu_op.view().view()[wake_cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(final(krnl).cpu_op.view(), wake_cpu_id)),
    {
        if wake_cpu_id != cpu_id {
            ipi_wake_for_work(wake_cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(lctx));
            proof {
                if cpu_present(wake_cpu_id) {
                    assert(krnl.cpu_op.view().interrupts()[wake_cpu_id as int].pending.contains(InterruptVector::Wake));
                }
            }
        }
    }

    /// Cross-container path of `ipc_rendezvous_cpu`: locks both CPU sets and the peer scheduler shard, transfers the closed CPU on success,
    /// schedules the dequeued peer, and releases every lock.
    fn ipc_rendezvous_cpu_cross_container(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, Ghost(edp_idx): Ghost<EndpointIdx>,
        Ghost(waiting_state): Ghost<ThreadState>, peer_thrd_ptr: RwLockThreadPtr, is_send: bool, transfer_cpu_id: CpuId, Ghost(payload): Ghost<IpcPayload>,
        current_container: RwLockContainerPtr, peer_container: RwLockContainerPtr, wake_cpu_id: CpuId,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>,
        Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(peer_thread_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            old(krnl).inv(),
            forall|p: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && old(krnl).ctn_mp.dom().contains(p) ==> if old(lctx).container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() && old(krnl).ctn_mp.spec_index(p).write_owner_u() == old(steps).snapshot_k().ctn_mp.spec_index(p).write_owner_u() },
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
            index_valid(NUM_CPUS, transfer_cpu_id),
            is_send == (waiting_state is SENDING),
            payload == (if is_send { IpcPayload::Cpu { cpu_id: transfer_cpu_id } } else { IpcPayload::ReceiveCpu }),
            old(lctx).lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).cpu_tlb.structure_caches() == old(steps).snapshot_k().cpu_tlb.structure_caches(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            old(krnl).cpu_set_mp == old(steps).snapshot_k().cpu_set_mp,
            current_thrd_ptr != peer_thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
            current_thread_lock_perm.state() is WriteLock,
            current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
            peer_thread_lock_perm.state() is WriteLock,
            peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (if is_send { ThreadState::RECEIVING } else { ThreadState::SENDING }),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == (if is_send { IpcPayload::ReceiveCpu } else { IpcPayload::Cpu { cpu_id: transfer_cpu_id } }),
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() != 0,
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
            edp_idx_valid(edp_idx),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
            waiting_state is SENDING || waiting_state is RECEIVING,
            (old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != (waiting_state is SENDING),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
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
            current_container != peer_container,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == current_container,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn == peer_container,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().last_cpu == wake_cpu_id,
            ({
                let pre = old(steps).snapshot_k();
                let transfer_cpu = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view();
                &&& pre.thrd_mp.dom().contains(current_thrd_ptr) && pre.thrd_mp.dom().contains(peer_thrd_ptr) && pre.edp_mp.dom().contains(edp_ptr)
                &&& pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(current_thrd_ptr)
                &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr)
                &&& pre.edp_mp.spec_index(edp_ptr).view().queue.view()[0] == peer_thrd_ptr
                &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == current_container
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn == peer_container
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload
                &&& pre.cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == transfer_cpu.owning_ctn
                &&& pre.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state == transfer_cpu.state
            }),
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            ret is Success || ret is SuccessUsize || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff,
            ret is Success ==> is_send,
            ret is SuccessUsize ==> !is_send && ret->SuccessUsize_value == transfer_cpu_id,
            ret is Success || ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off,
            ret is Success ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
            ret is Success || ret is SuccessUsize ==> final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is SCHEDULED,
            ret is Success || ret is SuccessUsize ==> final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().pending_ret == Some(if is_send { RetValueType::SuccessUsize { value: transfer_cpu_id } } else { RetValueType::Success }),
            ret is Success ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn != old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn != old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn,
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(steps).snapshot_k() == *final(krnl),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
            ret == ipc_rendezvous_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload),
            ipc_rendezvous_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload),
            ipc_rendezvous_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
    {
        hide(Seq::contains);
        let source_container = if is_send { current_container } else { peer_container };
        let target_container = if !is_send { current_container } else { peer_container };
        proof {
            assert({
                &&& krnl.ctn_mp.dom().contains(source_container)
                &&& krnl.ctn_mp.dom().contains(target_container)
                &&& krnl.ctn_mp.view().spec_index(source_container).is_init()
                &&& krnl.ctn_mp.view().spec_index(source_container).addr() == source_container
                &&& krnl.ctn_mp.view().spec_index(target_container).is_init()
                &&& krnl.ctn_mp.view().spec_index(target_container).addr() == target_container
            }) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, current_thrd_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, peer_thrd_ptr); container_objects_wf_at(krnl.ctn_mp, source_container); container_objects_wf_at(krnl.ctn_mp, target_container); };
        }
        let source_cpu_set = krnl.ctn_mp.borrow_rodata(source_container).borrow().cpu_set;
        let target_cpu_set = krnl.ctn_mp.borrow_rodata(target_container).borrow().cpu_set;
        let target_container_depth = krnl.ctn_mp.borrow_rodata(target_container).borrow().depth;
        let peer_sched_ptr = krnl.ctn_mp.borrow_rodata(peer_container).borrow().sched_ptr;
        proof {
            assert({
                &&& krnl.cpu_set_mp.dom().contains(source_cpu_set)
                &&& krnl.cpu_set_mp.dom().contains(target_cpu_set)
                &&& source_cpu_set != target_cpu_set
                &&& !lctx.cpu_set_lock_map().dom().contains(source_cpu_set)
                &&& !lctx.cpu_set_lock_map().dom().contains(target_cpu_set)
            }) by { container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, source_container); container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, target_container); };
        }
        proof {
            assert({
                &&& krnl.sched_mp.dom().contains(peer_sched_ptr)
                &&& index_valid(NUM_CPUS, wake_cpu_id)
                &&& krnl.ctn_mp.dom().contains(peer_container)
                &&& krnl.ctn_mp.spec_index(peer_container).view_rodata().view().sched_ptr == peer_sched_ptr
                &&& krnl.sched_mp.spec_index(peer_sched_ptr).owning_ctn == peer_container
                &&& !krnl.sched_mp.spec_index(peer_sched_ptr).shard(wake_cpu_id).queue.view().contains(peer_thrd_ptr)
            }) by {
                thread_objects_wf_at(krnl.thrd_mp, peer_thrd_ptr); container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, peer_container);
                thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, peer_sched_ptr, wake_cpu_id, peer_thrd_ptr);
            };
        }
        assert(krnl.sched_mp.spec_index(peer_sched_ptr).shard(wake_cpu_id).queue.length != usize::MAX) by { scheduler_queue_len_bounded(&*krnl, peer_sched_ptr, wake_cpu_id); };
        proof {
            // Both containers own a thread of the rendezvous, so neither cpu set is marked.
            assert(!krnl.cpu_set_mp.spec_index(source_cpu_set).being_killed() && !krnl.cpu_set_mp.spec_index(target_cpu_set).being_killed()) by {
                container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, current_thrd_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, peer_thrd_ptr);
                container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, source_container); container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, target_container);
                cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, source_cpu_set); cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, target_cpu_set);
            };
        }
        let (result, Tracked(source_cpu_set_lock_perm), Tracked(target_cpu_set_lock_perm), Tracked(peer_scheduler_lock_perm), transfer_cpu_lock_perm) = ipc_lock_cpu_sets_and_transfer_cpu(
            krnl, Tracked(&mut *lctx), cpu_id, current_thrd_ptr, peer_thrd_ptr, source_container, target_container, target_container_depth, source_cpu_set, target_cpu_set,
            peer_sched_ptr, wake_cpu_id, transfer_cpu_id,
        );
        // The peer goes onto its last cpu's shard, and that cpu may be halted. The section's last acquisition is behind it (the
        // off cpu of the transfer), so it ends the Acquire phase and sends the wake-up IPI while this cpu holds the shard: the
        // target looks at the shard after this section.
        proof {
            lctx.enter_kernel_view_release();
            cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, wake_cpu_id);
            cpu_interrupt_state_wf_at(old(krnl).cpu_op.view(), wake_cpu_id);
        }
        ipc_cpu_wake_peer_cpu(krnl, Tracked(&*lctx), cpu_id, wake_cpu_id);
        let peer_result = if let RetValueType::Success = result { if is_send { RetValueType::SuccessUsize { value: transfer_cpu_id } } else { RetValueType::Success } } else { result };
        let caller_result = if let RetValueType::Success = result { if !is_send { RetValueType::SuccessUsize { value: transfer_cpu_id } } else { RetValueType::Success } } else { result };
        let ghost cpu_transfer: Option<(CpuId, RwLockThreadPtr)> = if result is Success { Some((transfer_cpu_id, if is_send { peer_thrd_ptr } else { current_thrd_ptr })) } else { None };
        proof { ipc_rendezvous_result_from_k(&steps.snapshot_k(), cpu_id, edp_idx, waiting_state, payload, current_thrd_ptr, edp_ptr, peer_thrd_ptr, caller_result); }
        let ghost old_peer_thread_lock_id = krnl.thrd_mp.lock_id_by_key(peer_thrd_ptr);
        let (_, Tracked(endpoint_node_perm)) = ipc_dequeue_endpoint_waiter(&mut krnl.edp_mp, Tracked(&*lctx), edp_ptr, peer_thrd_ptr, Tracked(&endpoint_lock_perm));
        proof {
            assert({
                let peer_node_addr = old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_linkedlist_node.addr();
                &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue.map().dom().contains(peer_node_addr)
                &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue.map().spec_index(peer_node_addr) == peer_thrd_ptr
                &&& endpoint_node_perm.addr() == peer_node_addr
            }) by {
                thread_endpoint_queue_wf_thread_at(old(krnl).thrd_mp, old(krnl).edp_mp, peer_thrd_ptr); endpoint_objects_wf_at(old(krnl).edp_mp, edp_ptr);
                old(krnl).edp_mp.spec_index(edp_ptr).view().queue.wf_and_equal_values_implies_equal_addrs(endpoint_node_perm.addr(), old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_linkedlist_node.addr());
            };
        }
        let (scheduler_node_addr, scheduler_node_perm) = ipc_schedule_endpoint_waiter(&mut krnl.thrd_mp, Tracked(&*lctx), peer_thrd_ptr, wake_cpu_id, current_thrd_ptr, peer_result, Tracked(endpoint_node_perm), Tracked(&peer_thread_lock_perm));
        scheduler_map_enqueue_scheduled_thread(&mut krnl.sched_mp, peer_sched_ptr, wake_cpu_id, peer_thrd_ptr, scheduler_node_addr, scheduler_node_perm, Tracked(&*lctx), Tracked(&peer_scheduler_lock_perm));
        proof {
            lctx.update_lock_id(KernelObjId::Thread(peer_thrd_ptr), old_peer_thread_lock_id, krnl.thrd_mp.lock_id_by_key(peer_thrd_ptr));
            scheduler_objects_wf_implies_map_perms_wf(old(krnl).sched_mp); scheduler_objects_wf_at(old(krnl).sched_mp, peer_sched_ptr);
            assert(ipc_cpu_rendezvous_eof_transition_framing(
                *old(krnl), *krnl, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id,
                source_container, target_container, source_cpu_set, target_cpu_set,
                transfer_cpu_id, result is Success, peer_result, lctx.thread_id(),
            )) by { reveal(ipc_cpu_rendezvous_eof_transition_framing); };
            ipc_cpu_rendezvous_eof(
                *old(krnl), *krnl, current_thrd_ptr, peer_thrd_ptr, edp_ptr, peer_sched_ptr, wake_cpu_id,
                source_container, target_container, source_cpu_set, target_cpu_set,
                transfer_cpu_id, result is Success, peer_result, lctx.thread_id(), steps.snapshot_k(), cpu_id, prc_ptr, edp_idx,
                waiting_state, cpu_transfer,
            );
            assert({
                let snap = steps.snapshot_k();
                &&& snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(snap.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn).view_rodata().view().cpu_set).locking_thread() is None
                &&& snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(snap.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().cpu_set).locking_thread() is None
            }) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        }
        proof { assert(!steps.snapshot_k().cpu_arr.spec_index(cpu_id).value.being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); }; }
        finish_ipc_cpu_rendezvous_release(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, peer_thrd_ptr,
            peer_sched_ptr, wake_cpu_id, source_cpu_set, target_cpu_set, transfer_cpu_id, Ghost(edp_idx), Ghost(waiting_state), Ghost(peer_result),
            Ghost(cpu_transfer), Ghost(payload), Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm),
            Tracked(peer_thread_lock_perm), Tracked(peer_scheduler_lock_perm), Tracked(source_cpu_set_lock_perm), Tracked(target_cpu_set_lock_perm),
            transfer_cpu_lock_perm, Ghost(source_container), Ghost(target_container), Ghost(*old(krnl)), Ghost(*old(lctx)),
        );
        caller_result
    }

    pub(super) fn ipc_rendezvous_cpu(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, Ghost(edp_idx): Ghost<EndpointIdx>,
        Ghost(waiting_state): Ghost<ThreadState>, peer_thrd_ptr: RwLockThreadPtr, is_send: bool, transfer_cpu_id: CpuId, Ghost(payload): Ghost<IpcPayload>,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>,
        Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(peer_thread_lock_perm): Tracked<LockPerm>,
    ) -> (ret: RetValueType)
        requires
            old(krnl).inv(),
            forall|p: RwLockContainerPtr| #![trigger old(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                old(steps).snapshot_k().ctn_mp.dom().contains(p) && old(krnl).ctn_mp.dom().contains(p) ==> if old(lctx).container_lock_map().dom().contains(p) {
                    old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                } else { old(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() && old(krnl).ctn_mp.spec_index(p).write_owner_u() == old(steps).snapshot_k().ctn_mp.spec_index(p).write_owner_u() },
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
            index_valid(NUM_CPUS, transfer_cpu_id),
            is_send == (waiting_state is SENDING),
            payload == (if is_send { IpcPayload::Cpu { cpu_id: transfer_cpu_id } } else { IpcPayload::ReceiveCpu }),
            old(lctx).lock_phase() is Acquire,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).cpu_tlb.structure_caches() == old(steps).snapshot_k().cpu_tlb.structure_caches(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            old(krnl).cpu_set_mp == old(steps).snapshot_k().cpu_set_mp,
            current_thrd_ptr != peer_thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == false,
            current_thread_lock_perm.state() is WriteLock,
            current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
            peer_thread_lock_perm.state() is WriteLock,
            peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (if is_send { ThreadState::RECEIVING } else { ThreadState::SENDING }),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == (if is_send { IpcPayload::ReceiveCpu } else { IpcPayload::Cpu { cpu_id: transfer_cpu_id } }),
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() != 0,
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view().spec_index(0) == peer_thrd_ptr,
            edp_idx_valid(edp_idx),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
            waiting_state is SENDING || waiting_state is RECEIVING,
            (old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != (waiting_state is SENDING),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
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
            ret is Success || ret is SuccessUsize || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff,
            ret is Success ==> is_send,
            ret is SuccessUsize ==> !is_send && ret->SuccessUsize_value == transfer_cpu_id,
            ret is Success || ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off,
            ret is Success ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
            ret is Success || ret is SuccessUsize ==> final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state is SCHEDULED,
            ret is Success || ret is SuccessUsize ==> final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().pending_ret == Some(if is_send { RetValueType::SuccessUsize { value: transfer_cpu_id } } else { RetValueType::Success }),
            ret is Success ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn != old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn != old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn,
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(steps).snapshot_k() == *final(krnl),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
            ret == ipc_rendezvous_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload),
            ipc_rendezvous_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload),
            ipc_rendezvous_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
    {
        proof {
            assert(krnl.thrd_mp.perms_wf() && krnl.thrd_mp.spec_index(peer_thrd_ptr).is_init() && krnl.thrd_mp.spec_index(current_thrd_ptr).is_init()) by {
                thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, peer_thrd_ptr); thread_objects_wf_at(krnl.thrd_mp, current_thrd_ptr);
            };
        }
        let current_container = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&current_thread_lock_perm)).owning_ctn;
        let peer_thread_ref = krnl.thrd_mp.borrow_typed(peer_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&peer_thread_lock_perm));
        let peer_container = peer_thread_ref.owning_ctn;
        let wake_cpu_id = peer_thread_ref.last_cpu;
        let source_container = if is_send { current_container } else { peer_container };
        let target_container = if !is_send { current_container } else { peer_container };
        proof {
            assert({
                let pre = steps.snapshot_k();
                let transfer_cpu = old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view();
                &&& pre.thrd_mp.dom().contains(current_thrd_ptr) && pre.thrd_mp.dom().contains(peer_thrd_ptr) && pre.edp_mp.dom().contains(edp_ptr)
                &&& pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(current_thrd_ptr)
                &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr)
                &&& pre.edp_mp.spec_index(edp_ptr).view().queue.view()[0] == peer_thrd_ptr
                &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == current_container
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn == peer_container
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload
                &&& pre.cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == transfer_cpu.owning_ctn
                &&& pre.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state == transfer_cpu.state
            }) by {
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
                reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_endpoint_nonlock_fields_unchanged);
            };
        }
        if source_container == target_container {
            proof { ipc_rendezvous_result_from_k(&steps.snapshot_k(), cpu_id, edp_idx, waiting_state, payload, current_thrd_ptr, edp_ptr, peer_thrd_ptr, RetValueType::ErrorIpcSameContainer); }
            return ipc_schedule_waiting_peer_and_finish(
                krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr,
                Ghost(edp_idx), Ghost(waiting_state), Ghost(payload), peer_thrd_ptr, Ghost(RetValueType::ErrorIpcSameContainer), RetValueType::ErrorIpcSameContainer, Tracked(cpu_lock_perm),
                Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm),
            );
        }
        ipc_rendezvous_cpu_cross_container(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, Ghost(edp_idx), Ghost(waiting_state),
            peer_thrd_ptr, is_send, transfer_cpu_id, Ghost(payload), current_container, peer_container, wake_cpu_id, Tracked(cpu_lock_perm),
            Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm),
        )
    }
}
