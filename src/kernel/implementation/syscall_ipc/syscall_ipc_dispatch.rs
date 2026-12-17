use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_transition::{ipc_block_current, ipc_schedule_waiting_peer_and_finish};
use super::syscall_ipc_endpoint::ipc_rendezvous_endpoint;
use super::syscall_ipc_pages::ipc_rendezvous_pages;
use super::syscall_ipc_cpu::ipc_rendezvous_cpu;
use super::syscall_ipc_pci::ipc_rendezvous_pci;
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_call_spec::ipc_reply_and_receive_entry_result;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_call_trace::ipc_reply_and_receive_entry_result_from_k;
use super::syscall_ipc_trace::*;

verus! {
    pub(super) proof fn running_thread_not_in_endpoint_queue(krnl: &KernelK, edp_ptr: RwLockEndpointPtr, thrd_ptr: RwLockThreadPtr)
        requires
            krnl.inv(),
            krnl.edp_mp.dom().contains(edp_ptr),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING,
        ensures
            !krnl.edp_mp.spec_index(edp_ptr).view().queue.view().contains(thrd_ptr),
    { thread_endpoint_queue_wf_endpoint_at(krnl.thrd_mp, krnl.edp_mp, edp_ptr, thrd_ptr); }

    pub(super) proof fn endpoint_queue_member_implies_thread_waiting_on_endpoint(krnl: &KernelK, edp_ptr: RwLockEndpointPtr, thrd_ptr: RwLockThreadPtr)
        requires
            krnl.inv(),
            krnl.edp_mp.dom().contains(edp_ptr),
            krnl.edp_mp.spec_index(edp_ptr).view().queue.view().contains(thrd_ptr),
        ensures
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view().state.is_endpoint_waiting(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
    { thread_endpoint_queue_wf_endpoint_at(krnl.thrd_mp, krnl.edp_mp, edp_ptr, thrd_ptr); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); }

    pub(super) struct IpcEntryLocked {
        pub prc_ptr: RwLockProcessPtr, pub current_thrd_ptr: RwLockThreadPtr, pub edp_ptr: RwLockEndpointPtr, pub queue_len: usize, pub queue_is_send: bool,
        pub cpu_lock_perm: Tracked<LockPerm>, pub current_thrd_lock_perm: Tracked<LockPerm>, pub edp_lock_perm: Tracked<LockPerm>,
    }

    /// Locks the endpoint `edp_ptr` of the locked current thread and reads its queue length and direction,
    /// rejecting a non-blocking call with no opposite waiter with every lock released. Results are stated against the
    /// syscall-entry state `steps.snapshot_k()`, from which only the cpu and current-thread locks were taken.
    pub(super) fn ipc_lock_entry_endpoint(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, blocking: bool,
        prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
        Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>,
    ) -> (ret: Result<IpcEntryLocked, RetValueType>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            edp_idx_valid(edp_idx),
            waiting_state.is_endpoint_waiting(),
            old(krnl).inv(),
            old(steps).snapshot_k().inv(),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
            old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
            old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
            old(steps).snapshot_k().thrd_mp.dom().contains(current_thrd_ptr) && !old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).being_killed(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            current_thread_lock_perm.state() is WriteLock && current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr) && !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
            waiting_state is RECEIVING_CALL ==> old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().caller is None,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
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
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            ret is Err ==> ({
                let r = ret->Err_0;
                let entry_thrd_ptr = old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().current_thrd.unwrap();
                let endpoint_option = old(steps).snapshot_k().thrd_mp.spec_index(entry_thrd_ptr).view().edp_descriptors.view().spec_index(edp_idx as int);
                let entry_edp_ptr = endpoint_option.unwrap();
                &&& r is ErrorIpcNoPeer || r is ErrorIpcSameDirection
                &&& !blocking
                &&& ipc_entry_result_of_ret(r) == ipc_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, blocking)
                &&& final(lctx).lock_phase() is Release
                &&& final(lctx).no_locks_held()
                &&& final(krnl).all_objects_unlocked(final(lctx))
                &&& typed_lock_maps_aligned(final(krnl), final(lctx))
                &&& final(steps).snapshot_k() == *final(krnl)
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
                &&& payload is Pages ==> ipc_pages_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload->Pages_va_range,
                    ipc_block_flushed_default_pcid(old(steps).snapshot_k(), cpu_id), r)
                &&& payload is Endpoint ==> ipc_endpoint_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload->Endpoint_edp_idx,
                    ipc_block_flushed_default_pcid(old(steps).snapshot_k(), cpu_id), r)
                &&& (payload is Empty || payload is Usize || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> ipc_ordinary_syscall_trace(
                    final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload,
                    ipc_block_flushed_default_pcid(old(steps).snapshot_k(), cpu_id), r)
                &&& endpoint_option is Some
                &&& old(steps).snapshot_k().edp_mp.dom().contains(entry_edp_ptr)
                &&& final(krnl).edp_mp.dom().contains(entry_edp_ptr)
                &&& final(krnl).edp_mp.spec_index(entry_edp_ptr).view().queue == old(steps).snapshot_k().edp_mp.spec_index(entry_edp_ptr).view().queue
                &&& if r is ErrorIpcNoPeer {
                    old(steps).snapshot_k().edp_mp.spec_index(entry_edp_ptr).view().queue.len() == 0
                } else {
                    &&& old(steps).snapshot_k().edp_mp.spec_index(entry_edp_ptr).view().queue.len() > 0
                    &&& old(steps).snapshot_k().edp_mp.spec_index(entry_edp_ptr).view().queue_state == if waiting_state.is_endpoint_send_waiting() { EndpointState::SEND } else { EndpointState::RECEIVE }
                }
            }),
            ret is Ok ==> ({
                let e = ret->Ok_0;
                let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
                let thread = final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view();
                let endpoint = final(krnl).edp_mp.spec_index(e.edp_ptr).view();
                &&& *final(steps) == *old(steps)
                &&& final(lctx).lock_phase() is Acquire
                &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, ..old(steps).snapshot_k() })
                &&& final(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id)
                &&& final(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
                &&& final(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, e.current_thrd_ptr)
                &&& final(krnl).edp_mp.unchanged_except(&old(steps).snapshot_k().edp_mp, e.edp_ptr)
                &&& old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None
                &&& old(steps).snapshot_k().thrd_mp.spec_index(e.current_thrd_ptr).locking_thread() is None
                &&& old(steps).snapshot_k().edp_mp.spec_index(e.edp_ptr).locking_thread() is None
                &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl))
                &&& kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, final(krnl).edp_mp)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl))
                &&& forall|p: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(p)] #![trigger old(steps).snapshot_k().ctn_mp.spec_index(p)]
                    old(steps).snapshot_k().ctn_mp.dom().contains(p) && final(krnl).ctn_mp.dom().contains(p) ==> if final(lctx).container_lock_map().dom().contains(p) {
                        old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).ctn_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(p).locking_thread() && final(krnl).ctn_mp.spec_index(p).write_owner_u() == old(steps).snapshot_k().ctn_mp.spec_index(p).write_owner_u() }
                &&& forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)] #![trigger old(steps).snapshot_k().prc_mp.spec_index(p)]
                    old(steps).snapshot_k().prc_mp.dom().contains(p) && final(krnl).prc_mp.dom().contains(p) ==> if final(lctx).process_lock_map().dom().contains(p) {
                        old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(p)] #![trigger old(steps).snapshot_k().thrd_mp.spec_index(p)]
                    old(steps).snapshot_k().thrd_mp.dom().contains(p) && final(krnl).thrd_mp.dom().contains(p) ==> if final(lctx).thread_lock_map().dom().contains(p) {
                        old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).thrd_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(p)] #![trigger old(steps).snapshot_k().edp_mp.spec_index(p)]
                    old(steps).snapshot_k().edp_mp.dom().contains(p) && final(krnl).edp_mp.dom().contains(p) ==> if final(lctx).endpoint_lock_map().dom().contains(p) {
                        old(steps).snapshot_k().edp_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).edp_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().edp_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(p)] #![trigger old(steps).snapshot_k().pt_mp.spec_index(p)]
                    old(steps).snapshot_k().pt_mp.dom().contains(p) && final(krnl).pt_mp.dom().contains(p) ==> if final(lctx).pagetable_lock_map().dom().contains(p) {
                        old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).pt_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(p).locking_thread() }
                &&& final(krnl).pt_lower == old(steps).snapshot_k().pt_lower
                &&& forall|p: RwLockPageTableRoot| #![trigger final(krnl).it_mp.spec_index(p)] #![trigger old(steps).snapshot_k().it_mp.spec_index(p)]
                    old(steps).snapshot_k().it_mp.dom().contains(p) && final(krnl).it_mp.dom().contains(p) ==> if final(lctx).iommu_table_lock_map().dom().contains(p) {
                        old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).it_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().it_mp.spec_index(p).locking_thread() }
                &&& forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] #![trigger old(steps).snapshot_k().cpu_arr.spec_index(i)]
                    index_valid(NUM_CPUS, i) ==> if final(lctx).cpu_lock_map().dom().contains(i) {
                        old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() is None
                    } else { final(krnl).cpu_arr.spec_index(i).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(i).value.locking_thread() }
                &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
                &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
                &&& e.cpu_lock_perm.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.current_thrd_ptr, TypedLockMode::Write)
                &&& e.current_thrd_lock_perm.view().state() is WriteLock && e.current_thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
                &&& e.current_thrd_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), e.edp_ptr, TypedLockMode::Write)
                &&& e.edp_lock_perm.view().state() is WriteLock && e.edp_lock_perm.view().thread_id() == final(lctx).thread_id()
                &&& e.edp_lock_perm.view().token() == final(krnl).edp_mp.spec_index(e.edp_ptr).locking_thread()->Write_lock_id
                &&& final(krnl).prc_mp.dom().contains(e.prc_ptr)
                &&& final(krnl).thrd_mp.dom().contains(e.current_thrd_ptr) && !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
                &&& final(krnl).edp_mp.dom().contains(e.edp_ptr)
                &&& cpu.state is Running && cpu.current_prc == Some(e.prc_ptr) && cpu.current_thrd == Some(e.current_thrd_ptr)
                &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr && thread.owning_ctn == cpu.owning_ctn
                &&& thread.edp_descriptors.wf() && thread.edp_descriptors.spec_index(edp_idx) == Some(e.edp_ptr)
                &&& thread.free_quota_pending_empty() && thread.temp_alloc_empty() && thread.reserved_pcid.view() is None && thread.syscall_progress.view() is None
                &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().exited.view()
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view()
                &&& !endpoint.queue.view().contains(e.current_thrd_ptr)
                &&& e.queue_len == endpoint.queue.len() && e.queue_is_send == (endpoint.queue_state is SEND)
                &&& (e.queue_len == 0 || e.queue_is_send == waiting_state.is_endpoint_send_waiting()) ==> blocking
                &&& waiting_state is RECEIVING_CALL ==> thread.caller is None
                &&& final(lctx).page_lock_map().dom().is_empty()
                &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                &&& final(lctx).container_lock_map().dom().is_empty()
                &&& final(lctx).process_lock_map().dom().is_empty()
                &&& final(lctx).thread_lock_map().dom() =~= set![e.current_thrd_ptr]
                &&& final(lctx).endpoint_lock_map().dom() =~= set![e.edp_ptr]
                &&& final(lctx).scheduler_lock_map().dom().is_empty()
                &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
                &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
                &&& final(lctx).cpu_set_lock_map().dom().is_empty()
                &&& final(lctx).pagetable_lock_map().dom().is_empty()
                &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
                &&& final(lctx).iommu_table_lock_map().dom().is_empty()
                &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
                &&& final(lctx).allocator_quota_4k_lock_map().dom().is_empty()
                &&& final(lctx).allocator_cache_4k_lock_map().dom().is_empty()
                &&& final(lctx).allocator_global_pool_4k_lock_map().dom().is_empty()
                &&& final(lctx).allocator_quota_2m_lock_map().dom().is_empty()
                &&& final(lctx).allocator_cache_2m_lock_map().dom().is_empty()
                &&& final(lctx).allocator_global_pool_2m_lock_map().dom().is_empty()
                &&& final(lctx).allocator_quota_1g_lock_map().dom().is_empty()
                &&& final(lctx).allocator_cache_1g_lock_map().dom().is_empty()
                &&& final(lctx).allocator_global_pool_1g_lock_map().dom().is_empty()
                &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
                &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
                &&& typed_lock_maps_aligned(final(krnl), final(lctx))
                &&& ipc_entry_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, blocking) == if e.queue_len == 0 || e.queue_is_send == waiting_state.is_endpoint_send_waiting() { Some(RetValueType::CpuIdle) }
                    else if old(steps).snapshot_k().thrd_mp.spec_index(old(steps).snapshot_k().edp_mp.spec_index(e.edp_ptr).view().queue.view()[0]).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) }
                    else { None }
            }),
    {
        assert(!old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(steps).snapshot_k().cpu_op.view().view(), old(steps).snapshot_k().cpu_arr, cpu_id); };
        proof { assert(krnl.edp_mp.dom().contains(edp_ptr)) by { thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, current_thrd_ptr, edp_idx); }; }
        let Tracked(endpoint_lock_perm) = krnl.wlock_endpoint(edp_ptr, Tracked(&mut *lctx));
        proof {
            assert({
                &&& krnl.edp_mp.perms_wf()
                &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            }) by { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); };
        }
        let endpoint_ref = krnl.edp_mp.borrow_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
        let queue_len = endpoint_ref.queue.len();
        let queue_is_send = endpoint_ref.queue_state.is_send();
        let waiting_is_send = match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => true, _ => false };
        proof {
            running_thread_not_in_endpoint_queue(krnl, edp_ptr, current_thrd_ptr);
            assert({
                &&& steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view().len() == queue_len
                &&& (steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue_state is SEND) == queue_is_send
            }) by { endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); krnl.edp_mp.spec_index(edp_ptr).view().queue.wf_implies_view_len_eq_len(); };
        }

        if (queue_len == 0 || queue_is_send == waiting_is_send) && !blocking {
            let result = if queue_len == 0 { RetValueType::ErrorIpcNoPeer } else { RetValueType::ErrorIpcSameDirection };
            krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));

            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, current_thrd_ptr, Tracked(current_thread_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by {
                    kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(current_thrd_ptr), Some(edp_ptr), None);
                };
            }
            proof {
                ipc_syscall_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx,
                    waiting_state, payload, ipc_block_flushed_default_pcid(old(steps).snapshot_k(), cpu_id), result);
            }
            proof { ipc_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, edp_idx, waiting_state, blocking, Some(result)); }
            return Err(result);
        }
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            ipc_entry_result_from_k(&old(steps).snapshot_k(), cpu_id, edp_idx, waiting_state, blocking, if queue_len == 0 || queue_is_send == waiting_is_send { Some(RetValueType::CpuIdle) }
                else if old(steps).snapshot_k().thrd_mp.spec_index(old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view()[0]).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) } else { None });
        }
        Ok(IpcEntryLocked {
            prc_ptr, current_thrd_ptr, edp_ptr, queue_len, queue_is_send,
            cpu_lock_perm: Tracked(cpu_lock_perm), current_thrd_lock_perm: Tracked(current_thread_lock_perm),
            edp_lock_perm: Tracked(endpoint_lock_perm),
        })
    }

    /// Locks the cpu and its running thread, rejecting a killed thread, a receive-call thread whose recorded caller is present unless
    /// `expect_caller` (or absent when `expect_caller`), and a missing descriptor; otherwise the two locks are returned held with the
    /// process, the thread, and the endpoint at `edp_idx`.
    pub(super) fn ipc_lock_entry_thread(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, blocking: bool, expect_caller: bool,
    ) -> (ret: Result<(RwLockProcessPtr, RwLockThreadPtr, RwLockEndpointPtr, Tracked<LockPerm>, Tracked<LockPerm>), RetValueType>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            edp_idx_valid(edp_idx),
            waiting_state.is_endpoint_waiting(),
            expect_caller ==> waiting_state is RECEIVING_CALL && blocking,
            blocking || payload is Empty,
            match payload {
                IpcPayload::Empty => true,
                IpcPayload::Usize { .. } => waiting_state is CALLING,
                IpcPayload::Cpu { cpu_id } => index_valid(NUM_CPUS, cpu_id) && waiting_state is SENDING,
                IpcPayload::ReceiveCpu => waiting_state is RECEIVING,
                IpcPayload::Pages { va_range } => {
                    &&& waiting_state is SENDING || waiting_state is RECEIVING
                    &&& va_range.wf()
                    &&& va_range.len > 0
                },
                IpcPayload::Endpoint { edp_idx } => (waiting_state is SENDING || waiting_state is RECEIVING) && edp_idx_valid(edp_idx),
                IpcPayload::Pci { bus, dev, fun } => (waiting_state is SENDING || waiting_state is RECEIVING) && pci_bdf_valid(bus as usize, dev as usize, fun as usize),
                _ => false,
            },
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            ret is Err ==> ({
                let r = ret->Err_0;
                &&& r is ErrorThreadKilled || r is ErrorInvalidEndpoint || r is ErrorReplyOutOfPhase || r is CpuIdle
                &&& r is CpuIdle ==> !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running) || old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
                &&& r is CpuIdle ==> ipc_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state, false) == Some(RetValueType::CpuIdle)
                &&& r is ErrorReplyOutOfPhase ==> waiting_state is RECEIVING_CALL
                &&& !expect_caller ==> ipc_entry_result_of_ret(r) == ipc_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state, blocking)
                &&& expect_caller ==> ipc_entry_result_of_ret(r) == ipc_reply_and_receive_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx)
                &&& final(lctx).lock_phase() is Release
                &&& final(lctx).no_locks_held()
                &&& final(krnl).all_objects_unlocked(final(lctx))
                &&& typed_lock_maps_aligned(final(krnl), final(lctx))
                &&& final(steps).snapshot_k() == *final(krnl)
                &&& !(r is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
                &&& !(r is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
                &&& payload is Pages ==> ipc_pages_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload->Pages_va_range,
                    ipc_block_flushed_default_pcid(*old(krnl), cpu_id), r)
                &&& payload is Endpoint ==> ipc_endpoint_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload->Endpoint_edp_idx,
                    ipc_block_flushed_default_pcid(*old(krnl), cpu_id), r)
                &&& (payload is Empty || payload is Usize || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> ipc_ordinary_syscall_trace(
                    final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload,
                    ipc_block_flushed_default_pcid(*old(krnl), cpu_id), r)
            }),
            ret is Ok ==> ({
                let e = ret->Ok_0;
                let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
                let thread = final(krnl).thrd_mp.spec_index(e.1).view();
                &&& *final(steps) == *old(steps)
                &&& final(lctx).lock_phase() is Acquire
                &&& typed_lock_maps_aligned(final(krnl), final(lctx))
                &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
                &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
                &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
                &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.1)
                &&& old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None && !old(krnl).cpu_arr.spec_index(cpu_id).view().locked()
                &&& old(krnl).thrd_mp.spec_index(e.1).locking_thread() is None
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.3.view().token() })
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
                &&& wlock_ensures(old(krnl).thrd_mp.spec_index(e.1), final(krnl).thrd_mp.spec_index(e.1), old(krnl).thrd_mp.lock_id_by_key(e.1), final(lctx), e.4.view())
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
                &&& final(krnl).thrd_mp.spec_index(e.1).view() == old(krnl).thrd_mp.spec_index(e.1).view()
                &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
                &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
                &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
                &&& e.3.view().state() is WriteLock && e.3.view().thread_id() == final(lctx).thread_id()
                &&& e.3.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.1, TypedLockMode::Write)
                &&& e.4.view().state() is WriteLock && e.4.view().thread_id() == final(lctx).thread_id()
                &&& e.4.view().token() == final(krnl).thrd_mp.spec_index(e.1).locking_thread()->Write_lock_id
                &&& final(krnl).prc_mp.dom().contains(e.0)
                &&& final(krnl).thrd_mp.dom().contains(e.1) && !final(krnl).thrd_mp.spec_index(e.1).being_killed()
                &&& cpu.state is Running && cpu.current_prc == Some(e.0) && cpu.current_thrd == Some(e.1)
                &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.0 && thread.owning_ctn == cpu.owning_ctn
                &&& thread.edp_descriptors.wf() && thread.edp_descriptors.spec_index(edp_idx) == Some(e.2)
                &&& thread.free_quota_pending_empty() && thread.temp_alloc_empty() && thread.reserved_pcid.view() is None && thread.syscall_progress.view() is None
                &&& !thread.exited.view()
                &&& waiting_state is RECEIVING_CALL ==> (thread.caller is Some) == expect_caller
                &&& final(lctx).page_lock_map().dom().is_empty()
                &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                &&& final(lctx).container_lock_map().dom().is_empty()
                &&& final(lctx).process_lock_map().dom().is_empty()
                &&& final(lctx).thread_lock_map().dom() =~= set![e.1]
                &&& final(lctx).endpoint_lock_map().dom().is_empty()
                &&& final(lctx).scheduler_lock_map().dom().is_empty()
                &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
                &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
                &&& final(lctx).cpu_set_lock_map().dom().is_empty()
                &&& final(lctx).pagetable_lock_map().dom().is_empty()
                &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
                &&& final(lctx).iommu_table_lock_map().dom().is_empty()
                &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
                &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
                &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
                &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
                &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
                &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            }),
    {
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
        let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
        if cpu_lock_res.is_none() {
            proof {
                ipc_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, waiting_state, false, Some(RetValueType::CpuIdle));
                if expect_caller { ipc_reply_and_receive_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, Some(RetValueType::CpuIdle)); }
                else { ipc_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, waiting_state, blocking, Some(RetValueType::CpuIdle)); }
                ipc_syscall_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx,
                    waiting_state, payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), RetValueType::CpuIdle);
            }
            return Err(RetValueType::CpuIdle);
        }
        let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();

        let cpu_ref = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
        let prc_ptr = cpu_ref.current_process().unwrap();
        let current_thrd_ptr = cpu_ref.current_thread().unwrap();

        proof {
            assert(krnl.prc_mp.dom().contains(prc_ptr)) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); };
            process_objects_wf_at(krnl.prc_mp, prc_ptr);
            assert({
                &&& krnl.prc_mp.dom().contains(prc_ptr)
                &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn
            }) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); };
        }

        proof {
            assert({
                &&& krnl.thrd_mp.dom().contains(current_thrd_ptr)
                &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
                &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr
                &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn
                &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().ctn_depth == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().ctn_depth
                &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().prc_depth == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth
            }) by {
                thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr);
                process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc, current_thrd_ptr);
            };
            assert({
                &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth == krnl.thrd_mp.spec_index(current_thrd_ptr).view().ctn_depth
                &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().prc_depth == krnl.thrd_mp.spec_index(current_thrd_ptr).view().prc_depth
            }) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); };
        }
        let current_thread_res = krnl.wlock_current_running_thread_unless_killed(current_thrd_ptr, Tracked(&mut *lctx));

        if current_thread_res.is_none() {
            proof { assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; }; }
            proof { assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; }; }
            release_cpu_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(current_thrd_ptr), None, None); };
            }
            proof {
                ipc_syscall_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx,
                    waiting_state, payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), RetValueType::ErrorThreadKilled);
            }
            proof {
                if expect_caller { ipc_reply_and_receive_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, Some(RetValueType::ErrorThreadKilled)); }
                else { ipc_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, waiting_state, blocking, Some(RetValueType::ErrorThreadKilled)); }
            }
            return Err(RetValueType::ErrorThreadKilled);
        }
        let Tracked(current_thread_lock_perm) = current_thread_res.unwrap();
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }

        let current_thread_ref = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&current_thread_lock_perm));
        let receives_call = match waiting_state { ThreadState::RECEIVING_CALL => true, _ => false };
        if receives_call && current_thread_ref.caller.is_some() != expect_caller {
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, current_thrd_ptr, Tracked(current_thread_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(current_thrd_ptr), None, None); };
                ipc_syscall_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx,
                    waiting_state, payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), RetValueType::ErrorReplyOutOfPhase);
                if expect_caller { ipc_reply_and_receive_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, Some(RetValueType::ErrorReplyOutOfPhase)); }
                else { ipc_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, waiting_state, blocking, Some(RetValueType::ErrorReplyOutOfPhase)); }
            }
            return Err(RetValueType::ErrorReplyOutOfPhase);
        }
        let edp_ptr = match *current_thread_ref.edp_descriptors.get(edp_idx) {
            Some(edp_ptr) => edp_ptr,
            None => {
                release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, current_thrd_ptr, Tracked(current_thread_lock_perm), Tracked(cpu_lock_perm));
                proof {
                    assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                    assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_restored_locks_implies_u_eq(&old(steps).snapshot_k(), &*krnl, cpu_id, None, None, Some(current_thrd_ptr), None, None); };
                }
                proof {
                    ipc_syscall_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx,
                        waiting_state, payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), RetValueType::ErrorInvalidEndpoint);
                }
                proof {
                    if expect_caller { ipc_reply_and_receive_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, Some(RetValueType::ErrorInvalidEndpoint)); }
                    else { ipc_entry_result_from_k(&*old(krnl), cpu_id, edp_idx, waiting_state, blocking, Some(RetValueType::ErrorInvalidEndpoint)); }
                }
                return Err(RetValueType::ErrorInvalidEndpoint);
            },
        };
        Ok((prc_ptr, current_thrd_ptr, edp_ptr, Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm)))
    }

    /// Locks the cpu, its thread, and the endpoint at `edp_idx`, rejecting a killed thread, a receive-call thread with a recorded caller,
    /// a missing descriptor, and a non-blocking call with no opposite waiter; otherwise the three locks are returned held with the queue
    /// length and direction, and the entry result is pinned to the state at entry.
    pub(super) fn ipc_lock_entry(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, blocking: bool,
    ) -> (ret: Result<IpcEntryLocked, RetValueType>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            edp_idx_valid(edp_idx),
            waiting_state.is_endpoint_waiting(),
            blocking || payload is Empty,
            match payload {
                IpcPayload::Empty => true,
                IpcPayload::Usize { .. } => waiting_state is CALLING,
                IpcPayload::Cpu { cpu_id } => index_valid(NUM_CPUS, cpu_id) && waiting_state is SENDING,
                IpcPayload::ReceiveCpu => waiting_state is RECEIVING,
                IpcPayload::Pages { va_range } => {
                    &&& waiting_state is SENDING || waiting_state is RECEIVING
                    &&& va_range.wf()
                    &&& va_range.len > 0
                },
                IpcPayload::Endpoint { edp_idx } => (waiting_state is SENDING || waiting_state is RECEIVING) && edp_idx_valid(edp_idx),
                IpcPayload::Pci { bus, dev, fun } => (waiting_state is SENDING || waiting_state is RECEIVING) && pci_bdf_valid(bus as usize, dev as usize, fun as usize),
                _ => false,
            },
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            ret is Err ==> ({
                let r = ret->Err_0;
                let current_thrd_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd.unwrap();
                let endpoint_option = old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view().spec_index(edp_idx as int);
                let edp_ptr = endpoint_option.unwrap();
                &&& r is ErrorThreadKilled || r is ErrorInvalidEndpoint || r is ErrorIpcNoPeer || r is ErrorIpcSameDirection || r is ErrorReplyOutOfPhase || r is CpuIdle
                &&& r is CpuIdle ==> !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running) || old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
                &&& r is CpuIdle ==> ipc_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state, false) == Some(RetValueType::CpuIdle)
                &&& r is ErrorIpcNoPeer || r is ErrorIpcSameDirection ==> !blocking
                &&& r is ErrorReplyOutOfPhase ==> waiting_state is RECEIVING_CALL
                &&& ipc_entry_result_of_ret(r) == ipc_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state, blocking)
                &&& final(lctx).lock_phase() is Release
                &&& final(lctx).no_locks_held()
                &&& final(krnl).all_objects_unlocked(final(lctx))
                &&& typed_lock_maps_aligned(final(krnl), final(lctx))
                &&& final(steps).snapshot_k() == *final(krnl)
                &&& !(r is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
                &&& !(r is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
                &&& payload is Pages ==> ipc_pages_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload->Pages_va_range,
                    ipc_block_flushed_default_pcid(*old(krnl), cpu_id), r)
                &&& payload is Endpoint ==> ipc_endpoint_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload->Endpoint_edp_idx,
                    ipc_block_flushed_default_pcid(*old(krnl), cpu_id), r)
                &&& (payload is Empty || payload is Usize || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> ipc_ordinary_syscall_trace(
                    final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                    kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload,
                    ipc_block_flushed_default_pcid(*old(krnl), cpu_id), r)
                &&& r is ErrorIpcNoPeer || r is ErrorIpcSameDirection ==> {
                    &&& endpoint_option is Some
                    &&& old(krnl).edp_mp.dom().contains(edp_ptr)
                    &&& final(krnl).edp_mp.dom().contains(edp_ptr)
                    &&& final(krnl).edp_mp.spec_index(edp_ptr).view().queue == old(krnl).edp_mp.spec_index(edp_ptr).view().queue
                    &&& if r is ErrorIpcNoPeer {
                        old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() == 0
                    } else {
                        &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() > 0
                        &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state == if waiting_state.is_endpoint_send_waiting() { EndpointState::SEND } else { EndpointState::RECEIVE }
                    }
                }
            }),
            ret is Ok ==> ({
                let e = ret->Ok_0;
                let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
                let thread = final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view();
                let endpoint = final(krnl).edp_mp.spec_index(e.edp_ptr).view();
                &&& *final(steps) == *old(steps)
                &&& final(lctx).lock_phase() is Acquire
                &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, ..*old(krnl) })
                &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
                &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
                &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.current_thrd_ptr)
                &&& final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, e.edp_ptr)
                &&& old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None
                &&& old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread() is None
                &&& old(krnl).edp_mp.spec_index(e.edp_ptr).locking_thread() is None
                &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
                &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
                &&& forall|p: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(p)] #![trigger old(krnl).ctn_mp.spec_index(p)]
                    old(krnl).ctn_mp.dom().contains(p) && final(krnl).ctn_mp.dom().contains(p) ==> if final(lctx).container_lock_map().dom().contains(p) {
                        old(krnl).ctn_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).ctn_mp.spec_index(p).locking_thread() == old(krnl).ctn_mp.spec_index(p).locking_thread() && final(krnl).ctn_mp.spec_index(p).write_owner_u() == old(krnl).ctn_mp.spec_index(p).write_owner_u() }
                &&& forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)] #![trigger old(krnl).prc_mp.spec_index(p)]
                    old(krnl).prc_mp.dom().contains(p) && final(krnl).prc_mp.dom().contains(p) ==> if final(lctx).process_lock_map().dom().contains(p) {
                        old(krnl).prc_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(p)] #![trigger old(krnl).thrd_mp.spec_index(p)]
                    old(krnl).thrd_mp.dom().contains(p) && final(krnl).thrd_mp.dom().contains(p) ==> if final(lctx).thread_lock_map().dom().contains(p) {
                        old(krnl).thrd_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).thrd_mp.spec_index(p).locking_thread() == old(krnl).thrd_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(p)] #![trigger old(krnl).edp_mp.spec_index(p)]
                    old(krnl).edp_mp.dom().contains(p) && final(krnl).edp_mp.dom().contains(p) ==> if final(lctx).endpoint_lock_map().dom().contains(p) {
                        old(krnl).edp_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).edp_mp.spec_index(p).locking_thread() == old(krnl).edp_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(p)] #![trigger old(krnl).pt_mp.spec_index(p)]
                    old(krnl).pt_mp.dom().contains(p) && final(krnl).pt_mp.dom().contains(p) ==> if final(lctx).pagetable_lock_map().dom().contains(p) {
                        old(krnl).pt_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).pt_mp.spec_index(p).locking_thread() == old(krnl).pt_mp.spec_index(p).locking_thread() }
                &&& forall|p: RwLockPageTableRoot| #![trigger final(krnl).it_mp.spec_index(p)] #![trigger old(krnl).it_mp.spec_index(p)]
                    old(krnl).it_mp.dom().contains(p) && final(krnl).it_mp.dom().contains(p) ==> if final(lctx).iommu_table_lock_map().dom().contains(p) {
                        old(krnl).it_mp.spec_index(p).locking_thread() is None
                    } else { final(krnl).it_mp.spec_index(p).locking_thread() == old(krnl).it_mp.spec_index(p).locking_thread() }
                &&& forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] #![trigger old(krnl).cpu_arr.spec_index(i)]
                    index_valid(NUM_CPUS, i) ==> if final(lctx).cpu_lock_map().dom().contains(i) {
                        old(krnl).cpu_arr.spec_index(i).value.locking_thread() is None
                    } else { final(krnl).cpu_arr.spec_index(i).value.locking_thread() == old(krnl).cpu_arr.spec_index(i).value.locking_thread() }
                &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
                &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
                &&& e.cpu_lock_perm.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.current_thrd_ptr, TypedLockMode::Write)
                &&& e.current_thrd_lock_perm.view().state() is WriteLock && e.current_thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
                &&& e.current_thrd_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread()->Write_lock_id
                &&& typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), e.edp_ptr, TypedLockMode::Write)
                &&& e.edp_lock_perm.view().state() is WriteLock && e.edp_lock_perm.view().thread_id() == final(lctx).thread_id()
                &&& e.edp_lock_perm.view().token() == final(krnl).edp_mp.spec_index(e.edp_ptr).locking_thread()->Write_lock_id
                &&& final(krnl).prc_mp.dom().contains(e.prc_ptr)
                &&& final(krnl).thrd_mp.dom().contains(e.current_thrd_ptr) && !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
                &&& final(krnl).edp_mp.dom().contains(e.edp_ptr)
                &&& cpu.state is Running && cpu.current_prc == Some(e.prc_ptr) && cpu.current_thrd == Some(e.current_thrd_ptr)
                &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr && thread.owning_ctn == cpu.owning_ctn
                &&& thread.edp_descriptors.wf() && thread.edp_descriptors.spec_index(edp_idx) == Some(e.edp_ptr)
                &&& thread.free_quota_pending_empty() && thread.temp_alloc_empty() && thread.reserved_pcid.view() is None && thread.syscall_progress.view() is None
                &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().exited.view()
                &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
                &&& !endpoint.queue.view().contains(e.current_thrd_ptr)
                &&& e.queue_len == endpoint.queue.len() && e.queue_is_send == (endpoint.queue_state is SEND)
                &&& (e.queue_len == 0 || e.queue_is_send == waiting_state.is_endpoint_send_waiting()) ==> blocking
                &&& waiting_state is RECEIVING_CALL ==> thread.caller is None
                &&& final(lctx).page_lock_map().dom().is_empty()
                &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                &&& final(lctx).container_lock_map().dom().is_empty()
                &&& final(lctx).process_lock_map().dom().is_empty()
                &&& final(lctx).thread_lock_map().dom() =~= set![e.current_thrd_ptr]
                &&& final(lctx).endpoint_lock_map().dom() =~= set![e.edp_ptr]
                &&& final(lctx).scheduler_lock_map().dom().is_empty()
                &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
                &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
                &&& final(lctx).cpu_set_lock_map().dom().is_empty()
                &&& final(lctx).pagetable_lock_map().dom().is_empty()
                &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
                &&& final(lctx).iommu_table_lock_map().dom().is_empty()
                &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
                &&& final(lctx).allocator_quota_4k_lock_map().dom().is_empty()
                &&& final(lctx).allocator_cache_4k_lock_map().dom().is_empty()
                &&& final(lctx).allocator_global_pool_4k_lock_map().dom().is_empty()
                &&& final(lctx).allocator_quota_2m_lock_map().dom().is_empty()
                &&& final(lctx).allocator_cache_2m_lock_map().dom().is_empty()
                &&& final(lctx).allocator_global_pool_2m_lock_map().dom().is_empty()
                &&& final(lctx).allocator_quota_1g_lock_map().dom().is_empty()
                &&& final(lctx).allocator_cache_1g_lock_map().dom().is_empty()
                &&& final(lctx).allocator_global_pool_1g_lock_map().dom().is_empty()
                &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
                &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
                &&& typed_lock_maps_aligned(final(krnl), final(lctx))
                &&& ipc_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state, blocking) == if e.queue_len == 0 || e.queue_is_send == waiting_state.is_endpoint_send_waiting() { Some(RetValueType::CpuIdle) }
                    else if old(krnl).thrd_mp.spec_index(old(krnl).edp_mp.spec_index(e.edp_ptr).view().queue.view()[0]).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) }
                    else { None }
            }),
    {
        let (prc_ptr, current_thrd_ptr, edp_ptr, cpu_lock_perm, current_thread_lock_perm) =
            match ipc_lock_entry_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, waiting_state, payload, blocking, false) { Ok(e) => e, Err(ret) => return Err(ret) };
        ipc_lock_entry_endpoint(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, waiting_state, payload, blocking, prc_ptr, current_thrd_ptr, edp_ptr, cpu_lock_perm,
            current_thread_lock_perm)
    }

    pub(super) fn syscall_ipc_ordinary(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, blocking: bool,
    ) -> (ret: RetValueType)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            edp_idx_valid(edp_idx),
            waiting_state is SENDING || waiting_state is RECEIVING,
            blocking || payload is Empty,
            match payload {
                IpcPayload::Empty => true,
                IpcPayload::Cpu { cpu_id } => index_valid(NUM_CPUS, cpu_id) && waiting_state is SENDING,
                IpcPayload::ReceiveCpu => waiting_state is RECEIVING,
                IpcPayload::Pages { va_range } => {
                    &&& va_range.wf()
                    &&& va_range.len > 0
                },
                IpcPayload::Endpoint { edp_idx } => edp_idx_valid(edp_idx),
                IpcPayload::Pci { bus, dev, fun } => pci_bdf_valid(bus as usize, dev as usize, fun as usize),
                _ => false,
            },
            old(krnl).inv(),
            old(lctx).lock_phase() is Acquire,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            payload is Pages ==> ipc_pages_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                waiting_state, payload->Pages_va_range, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), ret),
            payload is Endpoint ==> ipc_endpoint_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                waiting_state, payload->Endpoint_edp_idx, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), ret),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(steps).snapshot_k() == *final(krnl),
            (payload is Empty || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> ipc_ordinary_syscall_trace(
                final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), ret),
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            !blocking && !(ret is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            !blocking && !(ret is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd,
            !blocking && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() ==> !(ret is CpuIdle),
            ret is ErrorIpcNoPeer || ret is ErrorIpcSameDirection ==> !blocking,
            ret is ErrorIpcNoPeer || ret is ErrorIpcSameDirection ==> {
                let current_thrd_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd.unwrap();
                let endpoint_option = old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view().spec_index(edp_idx as int);
                let edp_ptr = endpoint_option.unwrap();
                &&& endpoint_option is Some
                &&& old(krnl).edp_mp.dom().contains(edp_ptr)
                &&& final(krnl).edp_mp.dom().contains(edp_ptr)
                &&& final(krnl).edp_mp.spec_index(edp_ptr).view().queue == old(krnl).edp_mp.spec_index(edp_ptr).view().queue
                &&& if ret is ErrorIpcNoPeer {
                    old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() == 0
                } else {
                    &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() > 0
                    &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state == if waiting_state is SENDING { EndpointState::SEND } else { EndpointState::RECEIVE }
                }
            },
            payload is Cpu && ret is Success ==> final(krnl).cpu_arr.spec_index(payload->Cpu_cpu_id).view().view().view().state is Off
                && final(krnl).cpu_arr.spec_index(payload->Cpu_cpu_id).view().view().view().owning_ctn != old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().state is Off
                && final(krnl).cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            ret is CpuIdle && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
                &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: kernel_k_to_kernel_u(*final(krnl)) })
                &&& ipc_block_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state)
                &&& ipc_block_step(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                    waiting_state, payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id))
            },
            ret is SuccessUsize ==> payload is ReceiveCpu && index_valid(NUM_CPUS, ret->SuccessUsize_value),
            payload is Empty ==> (ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorIpcNoPeer || ret is ErrorIpcSameDirection),
            payload is Pages ==> (ret is Success || ret is CpuIdle || ret is ErrorIpcRangeNotUser || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcSourceUnmapped || ret is ErrorIpcPageOwnerMismatch || ret is ErrorNoQuota || ret is ErrorVaInUse),
            payload is Cpu || payload is ReceiveCpu ==> (ret is Success || ret is SuccessUsize || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint
                || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff),
            payload is ReceiveCpu ==> !(ret is Success),
            payload is Pci ==> (ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcPciOwnerMismatch || ret is ErrorIpcPciBarMapped || ret is ErrorIpcPciReceiverFull),
            payload is Endpoint ==> (ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcEndpointSourceInvalid || ret is ErrorIpcEndpointTargetInUse || ret is ErrorIpcEndpointOwnerMismatch),
            ipc_entry_result_of_ret(ret) == ipc_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, waiting_state, blocking),
    {
        hide(Set::is_empty);
        let entry = match ipc_lock_entry(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, edp_idx, waiting_state, payload, blocking) { Ok(entry) => entry, Err(ret) => return ret };
        let IpcEntryLocked { prc_ptr, current_thrd_ptr, edp_ptr, queue_len, queue_is_send, cpu_lock_perm, current_thrd_lock_perm: current_thread_lock_perm, edp_lock_perm: endpoint_lock_perm } = entry;
        let waiting_is_send = match waiting_state { ThreadState::SENDING => true, _ => false };
        if queue_len == 0 || queue_is_send == waiting_is_send {
            let ret = ipc_block_current(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm);
            proof {
                ipc_syscall_trace_from_block(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state,
                    payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id));
            }
            return ret;
        }
        let ret = ipc_rendezvous_from_queue(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, waiting_is_send, cpu_lock_perm, current_thread_lock_perm, endpoint_lock_perm);
        proof {
            ipc_syscall_trace_from_rendezvous(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state,
                payload, ipc_block_flushed_default_pcid(*old(krnl), cpu_id), ret);
        }
        ret
    }

    /// Performs the rendezvous with the locked, live queue head `peer_thrd_ptr`: dispatches on the two payloads to the
    /// matching transfer, or finishes a payload-free or mismatched rendezvous by scheduling the peer.
    fn ipc_rendezvous_locked_peer(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
        waiting_state: ThreadState, payload: IpcPayload, waiting_is_send: bool, Tracked(cpu_lock_perm): Tracked<LockPerm>,
        Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>, peer_thrd_ptr: RwLockThreadPtr,
        Tracked(peer_thread_lock_perm): Tracked<LockPerm>,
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
            edp_idx_valid(edp_idx),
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
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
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
            waiting_state is SENDING || waiting_state is RECEIVING,
            waiting_is_send == (waiting_state is SENDING),
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() > 0,
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view()[0] == peer_thrd_ptr,
            old(krnl).thrd_mp.perms_wf(),
            old(krnl).thrd_mp.dom().contains(peer_thrd_ptr) && peer_thrd_ptr != current_thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).being_killed() == false,
            peer_thread_lock_perm.state() is WriteLock && peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
            (old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != waiting_is_send,
            match payload {
                IpcPayload::Empty => true,
                IpcPayload::Cpu { cpu_id } => index_valid(NUM_CPUS, cpu_id) && waiting_state is SENDING,
                IpcPayload::ReceiveCpu => waiting_state is RECEIVING,
                IpcPayload::Pages { va_range } => va_range.wf() && va_range.len > 0,
                IpcPayload::Endpoint { edp_idx } => edp_idx_valid(edp_idx),
                IpcPayload::Pci { bus, dev, fun } => pci_bdf_valid(bus as usize, dev as usize, fun as usize),
                _ => false,
            },
        ensures
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            payload is Pages ==> ipc_pages_rendezvous_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                waiting_state, payload->Pages_va_range, ret),
            payload is Endpoint ==> ipc_endpoint_rendezvous_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                waiting_state, payload->Endpoint_edp_idx, ret),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(steps).snapshot_k() == *final(krnl),
            (payload is Empty || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> {
                &&& if ipc_ret_from_rendezvous_step(ret) {
                    &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) })
                    &&& ret == ipc_rendezvous_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload)
                    &&& ipc_rendezvous_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload)
                    &&& ipc_rendezvous_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload)
                } else {
                    &&& final(steps).view() == old(steps).view()
                    &&& kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(old(steps).snapshot_k())
                }
            },
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            payload is Empty ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            payload is Empty ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            payload is Cpu && ret is Success ==> final(krnl).cpu_arr.spec_index(payload->Cpu_cpu_id).view().view().view().state is Off
                && final(krnl).cpu_arr.spec_index(payload->Cpu_cpu_id).view().view().view().owning_ctn != old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().state is Off
                && final(krnl).cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            ret is SuccessUsize ==> payload is ReceiveCpu && index_valid(NUM_CPUS, ret->SuccessUsize_value),
            payload is Empty ==> (ret is Success || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch),
            payload is Pages ==> (ret is Success || ret is ErrorIpcRangeNotUser || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcSourceUnmapped || ret is ErrorIpcPageOwnerMismatch || ret is ErrorNoQuota || ret is ErrorVaInUse),
            payload is Cpu || payload is ReceiveCpu ==> (ret is Success || ret is SuccessUsize || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint
                || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff),
            payload is ReceiveCpu ==> !(ret is Success),
            payload is Pci ==> (ret is Success || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcPciOwnerMismatch || ret is ErrorIpcPciBarMapped || ret is ErrorIpcPciReceiverFull),
            payload is Endpoint ==> (ret is Success || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
                || ret is ErrorIpcEndpointSourceInvalid || ret is ErrorIpcEndpointTargetInUse || ret is ErrorIpcEndpointOwnerMismatch),
            ipc_entry_result_of_ret(ret) is None,
    {
        proof {
            assert({
                let pre = steps.snapshot_k();
                &&& pre.thrd_mp.dom().contains(current_thrd_ptr) && pre.thrd_mp.dom().contains(peer_thrd_ptr) && pre.edp_mp.dom().contains(edp_ptr)
                &&& pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(current_thrd_ptr)
                &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr)
                &&& pre.edp_mp.spec_index(edp_ptr).view().queue.view()[0] == peer_thrd_ptr
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == krnl.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload
                &&& pre.thrd_mp.spec_index(peer_thrd_ptr).view().state == krnl.thrd_mp.spec_index(peer_thrd_ptr).view().state
            }) by {
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
                reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_endpoint_nonlock_fields_unchanged);
            };
            thread_objects_wf_at(krnl.thrd_mp, peer_thrd_ptr);
        }
        let peer_thread_ref = krnl.thrd_mp.borrow_typed(peer_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&peer_thread_lock_perm));
        let rendezvous_result = match (waiting_state, payload, peer_thread_ref.state, peer_thread_ref.ipc_payload) {
            (ThreadState::SENDING, IpcPayload::Cpu { cpu_id: transfer_cpu_id }, ThreadState::RECEIVING, IpcPayload::ReceiveCpu)
                | (ThreadState::RECEIVING, IpcPayload::ReceiveCpu, ThreadState::SENDING, IpcPayload::Cpu { cpu_id: transfer_cpu_id }) => {
                let step_result = ipc_rendezvous_cpu(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, Ghost(edp_idx),
                    Ghost(waiting_state), peer_thrd_ptr, waiting_is_send, transfer_cpu_id, Ghost(payload), Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm),
                );
                return step_result;
            },
            (ThreadState::SENDING, IpcPayload::Endpoint { edp_idx: source_edp_idx },
                ThreadState::RECEIVING, IpcPayload::Endpoint { edp_idx: target_edp_idx }) => {
                let step_result = ipc_rendezvous_endpoint(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, peer_thrd_ptr,
                    current_thrd_ptr, peer_thrd_ptr, source_edp_idx, target_edp_idx, Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Ghost(edp_idx), Ghost(waiting_state), Tracked(peer_thread_lock_perm),
                );
                return step_result;
            },
            (ThreadState::RECEIVING, IpcPayload::Endpoint { edp_idx: target_edp_idx },
                ThreadState::SENDING, IpcPayload::Endpoint { edp_idx: source_edp_idx }) => {
                let step_result = ipc_rendezvous_endpoint(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, peer_thrd_ptr,
                    peer_thrd_ptr, current_thrd_ptr, source_edp_idx, target_edp_idx, Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Ghost(edp_idx), Ghost(waiting_state), Tracked(peer_thread_lock_perm),
                );
                return step_result;
            },
            (ThreadState::SENDING, IpcPayload::Pages { va_range: source_range },
                ThreadState::RECEIVING, IpcPayload::Pages { va_range: target_range }) if source_range.len == target_range.len => {
                let step_result = ipc_rendezvous_pages(
                    krnl, &source_range, &target_range, current_thrd_ptr, peer_thrd_ptr, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr,
                    peer_thrd_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm), Ghost(edp_idx), Ghost(waiting_state),
                );
                return step_result;
            },
            (ThreadState::RECEIVING, IpcPayload::Pages { va_range: target_range },
                ThreadState::SENDING, IpcPayload::Pages { va_range: source_range }) if source_range.len == target_range.len => {
                let step_result = ipc_rendezvous_pages(
                    krnl, &source_range, &target_range, peer_thrd_ptr, current_thrd_ptr, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr,
                    peer_thrd_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm), Ghost(edp_idx), Ghost(waiting_state),
                );
                return step_result;
            },
            (ThreadState::SENDING, IpcPayload::Pci { bus, dev, fun }, ThreadState::RECEIVING, IpcPayload::Pci { bus: peer_bus, dev: peer_dev, fun: peer_fun })
                if bus == peer_bus && dev == peer_dev && fun == peer_fun => {
                let step_result = ipc_rendezvous_pci(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, Ghost(edp_idx),
                    Ghost(waiting_state), peer_thrd_ptr, waiting_is_send, bus, dev, fun, Ghost(payload), Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm),
                );
                return step_result;
            },
            (ThreadState::RECEIVING, IpcPayload::Pci { bus, dev, fun }, ThreadState::SENDING, IpcPayload::Pci { bus: peer_bus, dev: peer_dev, fun: peer_fun })
                if bus == peer_bus && dev == peer_dev && fun == peer_fun => {
                let step_result = ipc_rendezvous_pci(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, Ghost(edp_idx),
                    Ghost(waiting_state), peer_thrd_ptr, waiting_is_send, bus, dev, fun, Ghost(payload), Tracked(cpu_lock_perm),
                    Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(peer_thread_lock_perm),
                );
                return step_result;
            },
            (ThreadState::SENDING, IpcPayload::Empty, ThreadState::RECEIVING, IpcPayload::Empty) => RetValueType::Success,
            (ThreadState::RECEIVING, IpcPayload::Empty, ThreadState::SENDING, IpcPayload::Empty) => RetValueType::Success,
            (_, _, peer_state, _) => {
                let error = RetValueType::ErrorIpcTypeMismatch;
                let peer_result = match peer_state { ThreadState::CALLING { in_interrupt: true } => RetValueType::EndThread, _ => error };
                proof { ipc_rendezvous_result_from_k(&steps.snapshot_k(), cpu_id, edp_idx, waiting_state, payload, current_thrd_ptr, edp_ptr, peer_thrd_ptr, error); }
                ipc_schedule_waiting_peer_and_finish(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, Ghost(edp_idx), Ghost(waiting_state), Ghost(payload),
                    peer_thrd_ptr, Ghost(error), peer_result, Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm),
                    Tracked(peer_thread_lock_perm),
                );
                proof {
                    ipc_rendezvous_trace_error_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state,
                        payload, error);
                }
                return error;
            },
        };
        proof { ipc_rendezvous_result_from_k(&steps.snapshot_k(), cpu_id, edp_idx, waiting_state, payload, current_thrd_ptr, edp_ptr, peer_thrd_ptr, rendezvous_result); }

        let step_result = ipc_schedule_waiting_peer_and_finish(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, Ghost(edp_idx), Ghost(waiting_state), Ghost(payload),
            peer_thrd_ptr, Ghost(rendezvous_result), rendezvous_result, Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm),
            Tracked(peer_thread_lock_perm),
        );
        proof { ipc_rendezvous_trace_error_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state, payload, step_result); }
        step_result
    }

    pub(super) fn ipc_rendezvous_from_queue(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
        waiting_state: ThreadState, payload: IpcPayload, waiting_is_send: bool, Tracked(cpu_lock_perm): Tracked<LockPerm>,
        Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>,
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
            edp_idx_valid(edp_idx),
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
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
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
            waiting_state is SENDING || waiting_state is RECEIVING,
            waiting_is_send == (waiting_state is SENDING),
            old(krnl).edp_mp.spec_index(edp_ptr).view().queue.len() > 0,
            (old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state is SEND) != waiting_is_send,
            match payload {
                IpcPayload::Empty => true,
                IpcPayload::Cpu { cpu_id } => index_valid(NUM_CPUS, cpu_id) && waiting_state is SENDING,
                IpcPayload::ReceiveCpu => waiting_state is RECEIVING,
                IpcPayload::Pages { va_range } => va_range.wf() && va_range.len > 0,
                IpcPayload::Endpoint { edp_idx } => edp_idx_valid(edp_idx),
                IpcPayload::Pci { bus, dev, fun } => pci_bdf_valid(bus as usize, dev as usize, fun as usize),
                _ => false,
            },
        ensures
            old(steps).view().len() <= final(steps).view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            payload is Pages ==> ipc_pages_rendezvous_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                waiting_state, payload->Pages_va_range, ret),
            payload is Endpoint ==> ipc_endpoint_rendezvous_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx,
                waiting_state, payload->Endpoint_edp_idx, ret),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            final(lctx).no_locks_held(),
            final(steps).snapshot_k() == *final(krnl),
            (payload is Empty || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> {
                &&& if ipc_ret_from_rendezvous_step(ret) {
                    &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) })
                    &&& ret == ipc_rendezvous_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload)
                    &&& ipc_rendezvous_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload)
                    &&& ipc_rendezvous_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, edp_idx, waiting_state, payload)
                } else {
                    &&& final(steps).view() == old(steps).view()
                    &&& kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(old(steps).snapshot_k())
                }
            },
            final(krnl).all_objects_unlocked(final(lctx)),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            payload is Empty ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            payload is Empty ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            payload is Cpu && ret is Success ==> final(krnl).cpu_arr.spec_index(payload->Cpu_cpu_id).view().view().view().state is Off
                && final(krnl).cpu_arr.spec_index(payload->Cpu_cpu_id).view().view().view().owning_ctn != old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            ret is SuccessUsize ==> final(krnl).cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().state is Off
                && final(krnl).cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
            ret is SuccessUsize ==> payload is ReceiveCpu && index_valid(NUM_CPUS, ret->SuccessUsize_value),
            payload is Empty ==> (ret is Success || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch),
            payload is Pages ==> (ret is Success || ret is ErrorIpcRangeNotUser || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcSourceUnmapped || ret is ErrorIpcPageOwnerMismatch || ret is ErrorNoQuota || ret is ErrorVaInUse),
            payload is Cpu || payload is ReceiveCpu ==> (ret is Success || ret is SuccessUsize || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint
                || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff),
            payload is ReceiveCpu ==> !(ret is Success),
            payload is Pci ==> (ret is Success || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
                || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcPciOwnerMismatch || ret is ErrorIpcPciBarMapped || ret is ErrorIpcPciReceiverFull),
            payload is Endpoint ==> (ret is Success || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
                || ret is ErrorIpcEndpointSourceInvalid || ret is ErrorIpcEndpointTargetInUse || ret is ErrorIpcEndpointOwnerMismatch),
            ipc_entry_result_of_ret(ret) == if old(steps).snapshot_k().thrd_mp.spec_index(old(steps).snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view()[0]).being_killed() {
                Some(RetValueType::ErrorIpcPeerKilled)
            } else { None },
    {
        assert(krnl.edp_mp.perms_wf() && krnl.edp_mp.spec_index(edp_ptr).is_init() && krnl.edp_mp.spec_index(edp_ptr).view().queue.wf()) by { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); };
        let endpoint_ref = krnl.edp_mp.borrow_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
        let (_, peer_thrd_ptr) = endpoint_ref.queue.peek_head();

        proof {
            assert({
                &&& krnl.thrd_mp.dom().contains(peer_thrd_ptr)
                &&& krnl.thrd_mp.spec_index(peer_thrd_ptr).view().state.is_endpoint_waiting()
                &&& krnl.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr)
                &&& peer_thrd_ptr != current_thrd_ptr
            }) by { endpoint_queue_member_implies_thread_waiting_on_endpoint(krnl, edp_ptr, peer_thrd_ptr); };
        }
        proof {
            assert({
                &&& steps.snapshot_k().edp_mp.spec_index(edp_ptr).view().queue.view()[0] == peer_thrd_ptr
                &&& steps.snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).being_killed() == krnl.thrd_mp.spec_index(peer_thrd_ptr).being_killed()
            }) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_endpoint_nonlock_fields_unchanged); };
        }
        let peer_thread_res = krnl.wlock_endpoint_waiting_peer_unless_killed(peer_thrd_ptr, Tracked(&mut *lctx));

        if peer_thread_res.is_none() {
            krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));

            proof {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, current_thrd_ptr, Tracked(current_thread_lock_perm), Tracked(cpu_lock_perm));
            proof {
                assert(krnl.cpu_op.view().view() =~= old(steps).snapshot_k().cpu_op.view().view());
                assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl); };
                ipc_rendezvous_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, edp_idx, waiting_state, payload, RetValueType::ErrorIpcPeerKilled);
            }
            return RetValueType::ErrorIpcPeerKilled;
        }
        let Tracked(peer_thread_lock_perm) = peer_thread_res.unwrap();
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        ipc_rendezvous_locked_peer(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, edp_idx, waiting_state, payload,
            waiting_is_send, Tracked(cpu_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm), peer_thrd_ptr, Tracked(peer_thread_lock_perm))
    }
} // verus!
