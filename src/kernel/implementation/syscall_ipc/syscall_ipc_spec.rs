use vstd::prelude::*;
use crate::*;

verus! {
/// Blocking on `cpu_id` flushes the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB entry when the kernel PCID is dirty.
pub open spec fn ipc_block_flushed_default_pcid(pre: KernelK, cpu_id: CpuId) -> bool {
    pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush
}

/// Return values that record exactly one rendezvous step for the Empty, Usize, Cpu, ReceiveCpu, and Pci payloads.
pub open spec fn ipc_ret_from_rendezvous_step(ret: RetValueType) -> bool {
    ||| ret is Success
    ||| ret is SuccessUsize
    ||| ret is ErrorIpcTypeMismatch
    ||| ret is ErrorCallAcrossContainers
    ||| ret is ErrorIpcSameContainer
    ||| ret is ErrorIpcCpuOwnerMismatch
    ||| ret is ErrorIpcCpuNotOff
    ||| ret is ErrorIpcSameProcess
    ||| ret is ErrorIpcPciOwnerMismatch
    ||| ret is ErrorIpcPciBarMapped
    ||| ret is ErrorIpcPciReceiverFull
}

/// The rejection decided before any rendezvous from the state at entry: a cpu no longer Running or marked by a killer, a killed
/// running thread, a receive-call by a thread that still records a caller, a missing descriptor, an empty or same-direction queue
/// (where a `blocking` thread waits instead), or a killed queue head.
#[verifier::opaque]
pub open spec fn ipc_entry_result(pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, blocking: bool) -> Option<RetValueType> {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let endpoint = pre.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { Some(RetValueType::CpuIdle) }
    else if thread.being_killed { Some(RetValueType::ErrorThreadKilled) }
    else if waiting_state is RECEIVING_CALL && thread.caller is Some { Some(RetValueType::ErrorReplyOutOfPhase) }
    else if thread.edp_descriptors.spec_index(edp_idx as int) is None { Some(RetValueType::ErrorInvalidEndpoint) }
    else if endpoint.queue.len() == 0 || (endpoint.queue_state is SEND) == waiting_state.is_endpoint_send_waiting() {
        if blocking { Some(RetValueType::CpuIdle) } else if endpoint.queue.len() == 0 { Some(RetValueType::ErrorIpcNoPeer) } else { Some(RetValueType::ErrorIpcSameDirection) }
    } else if pre.thrd_mp.spec_index(endpoint.queue.spec_index(0)).being_killed { Some(RetValueType::ErrorIpcPeerKilled) }
    else { None }
}

/// The entry rejection that `ret` reports, or None when `ret` comes from a rendezvous.
pub open spec fn ipc_entry_result_of_ret(ret: RetValueType) -> Option<RetValueType> {
    if ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcNoPeer
        || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorReplyOutOfPhase || ret is ErrorNoPager { Some(ret) } else { None }
}

/// A Pages call with an empty, overflowing, or invalid user range fails with Error before entering IPC.
pub open spec fn ipc_pages_args_invalid(va: VAddr, len: usize) -> bool {
    len == 0 || len > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len)
}

/// The result written into the scheduled peer in state `peer_state` for the running thread's `payload` and return value `ret`; a type
/// mismatch or a call across containers, the only errors that can dequeue a thread blocked in a call, gives the waiter result of the
/// error.
pub open spec fn ipc_peer_result(payload: IpcPayload, ret: RetValueType, peer_state: ThreadState) -> RetValueType {
    if ret is Success {
        if payload is Cpu { RetValueType::SuccessUsize { value: payload->Cpu_cpu_id } } else { RetValueType::Success }
    } else if ret is SuccessUsize { RetValueType::Success }
    else if ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers { ipc_rendezvous_waiter_result(peer_state, ret) }
    else { ret }
}

/// The Off CPU handed over by a successful CPU rendezvous and the receiving thread whose container takes it.
pub open spec fn ipc_cpu_transfer(u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload, ret: RetValueType) -> Option<(CpuId, RwLockThreadPtr)> {
    let thrd_ptr = u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = u.thrd_mp.spec_index(thrd_ptr);
    let endpoint = u.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0);
    if payload is Cpu && ret is Success { Some((payload->Cpu_cpu_id, endpoint.queue.spec_index(0))) }
    else if payload is ReceiveCpu && ret is SuccessUsize { Some((ret->SuccessUsize_value, thrd_ptr)) }
    else { None }
}

/// The PCI function handed over by a successful PCI rendezvous with its sending and receiving processes.
pub open spec fn ipc_pci_transfer(u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, ret: RetValueType) -> Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)> {
    let thread = u.thrd_mp.spec_index(u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let peer_thread = u.thrd_mp.spec_index(u.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0).queue.spec_index(0));
    let sends = waiting_state is SENDING;
    match payload {
        IpcPayload::Pci { bus, dev, fun } if ret is Success => Some(((bus as usize, dev as usize, fun as usize),
            if sends { thread.owning_prc } else { peer_thread.owning_prc }, if sends { peer_thread.owning_prc } else { thread.owning_prc })),
        _ => None,
    }
}

/// At entry the cpu runs a live thread with no syscall in progress that belongs to a live container and holds a live
/// endpoint descriptor at `edp_idx`; the cpu, the thread, and the endpoint are unlocked.
#[verifier::opaque]
pub open spec fn ipc_endpoint_at_entry(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let edp_descriptor = thread.edp_descriptors.spec_index(edp_idx as int);
    let edp_ptr = edp_descriptor->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& edp_idx_valid(edp_idx)
    &&& thread.lock_state is Unlocked
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& edp_descriptor is Some
    &&& old_u.edp_mp.dom().contains(edp_ptr)
    &&& old_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
    &&& !old_u.edp_mp.spec_index(edp_ptr).queue.contains(cpu.current_thrd->Some_0)
}

/// The endpoint queue is empty or waits in the running thread's direction, so the running thread blocks.
#[verifier::opaque]
pub open spec fn ipc_block_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let endpoint = old_u.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0);
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.queue.len() == 0 || (endpoint.queue_state is SEND) == waiting_state.is_endpoint_send_waiting()
}

/// User-visible blocking step: the running thread waits on the endpoint with `payload` and its CPU goes idle.
#[verifier::opaque]
pub open spec fn ipc_block_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let edp_ptr = old_u.thrd_mp.spec_index(thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0;
    kernel_u_ipc_block_changed(old_u, new_u, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid)
}

/// The unlocked endpoint queue head waits in the opposite direction, so the running thread rendezvous with it; a CPU
/// rendezvous between different containers also needs both containers' cpu sets unlocked, a handover
/// needs the handed-over CPU unlocked, a PCI handover between different processes needs both processes' page tables unlocked,
/// and a PCI handover of an attached function needs the sender's IOMMU table unlocked.
#[verifier::opaque]
pub open spec fn ipc_rendezvous_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let peer_thread = old_u.thrd_mp.spec_index(endpoint.queue.spec_index(0));
    let result = ipc_rendezvous_result(old_u, cpu_id, edp_idx, waiting_state, payload);
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.queue.len() > 0
    &&& (endpoint.queue_state is SEND) != waiting_state.is_endpoint_send_waiting()
    &&& old_u.thrd_mp.dom().contains(endpoint.queue.spec_index(0))
    &&& peer_thread.lock_state is Unlocked
    &&& !peer_thread.being_killed
    &&& peer_thread.state.is_endpoint_waiting()
    &&& peer_thread.blocking_edp_ptr == Some(edp_ptr)
    &&& old_u.ctn_mp.dom().contains(peer_thread.owning_ctn)
    // A CPU handover that passes the type and same-container checks reads the cpu sets of both containers.
    &&& (payload is Cpu || payload is ReceiveCpu) && !(result is ErrorIpcTypeMismatch) && !(result is ErrorIpcSameContainer) ==> {
        &&& old_u.ctn_mp.spec_index(thread.owning_ctn).cpu_set_lock is Unlocked
        &&& old_u.ctn_mp.spec_index(peer_thread.owning_ctn).cpu_set_lock is Unlocked
    }
    &&& ipc_cpu_transfer(old_u, cpu_id, edp_idx, payload, result) matches Some((transfer_cpu_id, _)) ==> old_u.cpu_arr.spec_index(transfer_cpu_id as int).lock_state is Unlocked
    &&& ipc_pci_transfer(old_u, cpu_id, edp_idx, waiting_state, payload, result) matches Some((bdf, sender_prc_ptr, _)) ==> old_u.iommu_root_table.attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int)
        && old_u.prc_mp.spec_index(sender_prc_ptr).it is Some ==> old_u.prc_mp.spec_index(sender_prc_ptr).it->Some_0.lock_state is Unlocked
    // A PCI handover that passes the type and same-process checks reads both processes' page tables.
    &&& payload is Pci && (result is Success || result is ErrorIpcPciOwnerMismatch || result is ErrorIpcPciBarMapped || result is ErrorIpcPciReceiverFull) ==> {
        &&& old_u.prc_mp.spec_index(thread.owning_prc).pt->Some_0.lock_state is Unlocked
        &&& old_u.prc_mp.spec_index(peer_thread.owning_prc).pt->Some_0.lock_state is Unlocked
    }
}

/// User-visible rendezvous step: the queue head is scheduled with the peer's side of the rendezvous result,
/// a successful CPU handover moves the Off CPU to the receiving thread's container, and a successful PCI
/// handover moves the detached function to the receiving process.
#[verifier::opaque]
pub open spec fn ipc_rendezvous_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let edp_ptr = old_u.thrd_mp.spec_index(thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let result = ipc_rendezvous_result(old_u, cpu_id, edp_idx, waiting_state, payload);
    let peer_thrd_ptr = old_u.edp_mp.spec_index(edp_ptr).queue.spec_index(0);
    kernel_u_ipc_rendezvous_changed(old_u, new_u, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, ipc_peer_result(payload, result, old_u.thrd_mp.spec_index(peer_thrd_ptr).state),
        ipc_cpu_transfer(old_u, cpu_id, edp_idx, payload, result), ipc_pci_transfer(old_u, cpu_id, edp_idx, waiting_state, payload, result))
}

/// Ordinary IPC is one block/rendezvous transition, or a stuttering rejection; a cpu no longer Running or marked by a killer stutters with CpuIdle.
#[verifier::opaque]
pub open spec fn ipc_ordinary_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    if ret is CpuIdle && (!(pre.cpu_arr.spec_index(cpu_id as int).state is Running) || pre.cpu_arr.spec_index(cpu_id as int).being_killed) {
        &&& trace.len() == 0
        &&& post == pre
    } else if ret is CpuIdle {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ipc_block_step_pre(pre, cpu_id, edp_idx, waiting_state)
        &&& ipc_block_step(pre, post, cpu_id, edp_idx, waiting_state, payload, flushed_default_pcid)
    } else if ipc_ret_from_rendezvous_step(ret) {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, waiting_state, payload)
        &&& ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, waiting_state, payload)
        &&& ipc_rendezvous_step(pre, post, cpu_id, edp_idx, waiting_state, payload)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The running thread sends or receives (it does not call), the endpoint queue head waits in the opposite direction
/// with an Endpoint payload, and the endpoint rendezvous succeeds: the sender holds a descriptor at its source index,
/// the receiver's target index is free, and a receiving thread's peer records a valid descriptor index as its source.
#[verifier::opaque]
pub open spec fn ipc_endpoint_transit_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx) -> bool {
    let thread = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    let peer_thread = old_u.thrd_mp.spec_index(old_u.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0).queue.spec_index(0));
    &&& waiting_state is SENDING || waiting_state is RECEIVING
    &&& ipc_rendezvous_step_pre(old_u, cpu_id, edp_idx, waiting_state, IpcPayload::Endpoint { edp_idx: payload_edp_idx })
    &&& ipc_rendezvous_result(old_u, cpu_id, edp_idx, waiting_state, IpcPayload::Endpoint { edp_idx: payload_edp_idx }) is Success
    &&& edp_idx_valid(payload_edp_idx)
    &&& peer_thread.ipc_payload is Endpoint
    &&& waiting_state is RECEIVING ==> edp_idx_valid(peer_thread.ipc_payload->Endpoint_edp_idx)
}

/// Write-lock the cpu, the running thread, and the queue head, move the head into transit with the running thread as its partner,
/// and record it in the running thread's progress with the direction and `payload_edp_idx`.
#[verifier::opaque]
pub open spec fn ipc_endpoint_transit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let edp_ptr = old_u.thrd_mp.spec_index(thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let peer_thrd_ptr = endpoint.queue.spec_index(0);
    let progress = SyscallProgress::IpcEndpoint { peer: peer_thrd_ptr, caller_sends: waiting_state is SENDING, payload_edp_idx };
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..old_u.thrd_mp.spec_index(thrd_ptr) })
            .insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_edp_ptr: None,
                state: ThreadState::IPC_TRANSIT { partner: thrd_ptr, wait: if old_u.thrd_mp.spec_index(peer_thrd_ptr).state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..old_u.thrd_mp.spec_index(peer_thrd_ptr) }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }),
        ..old_u
    })
}

/// The result of the endpoint transfer recorded by the running thread: Success when the payload endpoint's
/// container is the receiver's container or one of its ancestors.
pub open spec fn ipc_endpoint_finish_result(u: KernelU, cpu_id: CpuId) -> RetValueType {
    let thrd_ptr = u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let progress = u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    let peer_thrd_ptr = progress->IpcEndpoint_peer;
    let caller_sends = progress->IpcEndpoint_caller_sends;
    let sender_thrd_ptr = if caller_sends { thrd_ptr } else { peer_thrd_ptr };
    let receiver_thrd_ptr = if caller_sends { peer_thrd_ptr } else { thrd_ptr };
    let source_edp_idx = if caller_sends { progress->IpcEndpoint_payload_edp_idx } else { u.thrd_mp.spec_index(peer_thrd_ptr).ipc_payload->Endpoint_edp_idx };
    let payload_edp_ptr = u.thrd_mp.spec_index(sender_thrd_ptr).edp_descriptors.spec_index(source_edp_idx as int)->Some_0;
    let owner_ctn_ptr = u.edp_mp.spec_index(payload_edp_ptr).owning_ctn;
    let receiver_ctn_ptr = u.thrd_mp.spec_index(receiver_thrd_ptr).owning_ctn;
    if owner_ctn_ptr == receiver_ctn_ptr || u.ctn_mp.spec_index(receiver_ctn_ptr).uppertree_seq.contains(owner_ctn_ptr) { RetValueType::Success } else { RetValueType::ErrorIpcEndpointOwnerMismatch }
}

/// Finishing runs while the running thread records an endpoint transfer and holds the cpu, itself, and the
/// peer; both threads' containers are live and the sender's payload endpoint, at a valid
/// descriptor index, is unlocked.
#[verifier::opaque]
pub open spec fn ipc_endpoint_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let progress = thread.syscall_progress->Some_0;
    let peer_thrd_ptr = progress->IpcEndpoint_peer;
    let peer_thread = old_u.thrd_mp.spec_index(peer_thrd_ptr);
    let caller_sends = progress->IpcEndpoint_caller_sends;
    let sender_thrd_ptr = if caller_sends { thrd_ptr } else { peer_thrd_ptr };
    let source_edp_idx = if caller_sends { progress->IpcEndpoint_payload_edp_idx } else { peer_thread.ipc_payload->Endpoint_edp_idx };
    let payload_descriptor = old_u.thrd_mp.spec_index(sender_thrd_ptr).edp_descriptors.spec_index(source_edp_idx as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& progress is IpcEndpoint
    &&& old_u.thrd_mp.dom().contains(peer_thrd_ptr)
    &&& peer_thread.lock_state is WriteLocked
    &&& peer_thread.state is IPC_TRANSIT
    &&& peer_thread.state->IPC_TRANSIT_partner == thrd_ptr
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& old_u.ctn_mp.dom().contains(peer_thread.owning_ctn)
    &&& edp_idx_valid(source_edp_idx)
    &&& payload_descriptor is Some
    &&& old_u.edp_mp.dom().contains(payload_descriptor->Some_0)
    &&& old_u.edp_mp.spec_index(payload_descriptor->Some_0).lock_state is Unlocked
}

/// On Success the receiver's target descriptor takes the payload endpoint; the peer is scheduled with the
/// result, the running thread's progress is cleared, and the cpu and both threads are released.
#[verifier::opaque]
pub open spec fn ipc_endpoint_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let progress = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    let peer_thrd_ptr = progress->IpcEndpoint_peer;
    let peer_thread = old_u.thrd_mp.spec_index(peer_thrd_ptr);
    let caller_sends = progress->IpcEndpoint_caller_sends;
    let peer_edp_idx = peer_thread.ipc_payload->Endpoint_edp_idx;
    let sender_thrd_ptr = if caller_sends { thrd_ptr } else { peer_thrd_ptr };
    let receiver_thrd_ptr = if caller_sends { peer_thrd_ptr } else { thrd_ptr };
    let source_edp_idx = if caller_sends { progress->IpcEndpoint_payload_edp_idx } else { peer_edp_idx };
    let target_edp_idx = if caller_sends { peer_edp_idx } else { progress->IpcEndpoint_payload_edp_idx };
    let payload_edp_ptr = old_u.thrd_mp.spec_index(sender_thrd_ptr).edp_descriptors.spec_index(source_edp_idx as int)->Some_0;
    let result = ipc_endpoint_finish_result(old_u, cpu_id);
    let received = ThreadU { edp_descriptors: old_u.thrd_mp.spec_index(receiver_thrd_ptr).edp_descriptors.update(target_edp_idx as int, Some(payload_edp_ptr)), ..old_u.thrd_mp.spec_index(receiver_thrd_ptr) };
    let thrd_mp = if result is Success { old_u.thrd_mp.insert(receiver_thrd_ptr, received) } else { old_u.thrd_mp };
    let endpoint = old_u.edp_mp.spec_index(payload_edp_ptr);
    let peer_ctn_ptr = peer_thread.owning_ctn;
    let peer_container = old_u.ctn_mp.spec_index(peer_ctn_ptr);
    let wake_cpu_id = if peer_ctn_ptr == old_u.thrd_mp.spec_index(thrd_ptr).owning_ctn { cpu_id } else { peer_thread.last_cpu };
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        thrd_mp: thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thrd_mp.spec_index(thrd_ptr) })
            .insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id },
                blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(result), ..thrd_mp.spec_index(peer_thrd_ptr) }),
        edp_mp: old_u.edp_mp.insert(payload_edp_ptr, EndpointU {
            owning_thrds: if result is Success { endpoint.owning_thrds.insert((receiver_thrd_ptr, target_edp_idx)) } else { endpoint.owning_thrds }, ..endpoint
        }),
        ctn_mp: old_u.ctn_mp.insert(peer_ctn_ptr, ContainerU {
            run_queues: peer_container.run_queues.update(wake_cpu_id as int, peer_container.run_queues.spec_index(wake_cpu_id as int).push(peer_thrd_ptr)), ..peer_container
        }),
        ..old_u
    })
}

/// The sender of the pages rendezvous recorded by the thread running on `cpu_id`: that thread exactly when
/// its recorded peer was dequeued while receiving.
pub open spec fn ipc_pages_sender(u: KernelU, cpu_id: CpuId) -> RwLockThreadPtr {
    let thrd_ptr = u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let peer_thrd_ptr = u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0->IpcPages_peer;
    if u.thrd_mp.spec_index(peer_thrd_ptr).state->IPC_TRANSIT_wait is Receive { thrd_ptr } else { peer_thrd_ptr }
}

/// The receiver of the pages rendezvous recorded by the thread running on `cpu_id`.
pub open spec fn ipc_pages_receiver(u: KernelU, cpu_id: CpuId) -> RwLockThreadPtr {
    let thrd_ptr = u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let peer_thrd_ptr = u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0->IpcPages_peer;
    if u.thrd_mp.spec_index(peer_thrd_ptr).state->IPC_TRANSIT_wait is Receive { peer_thrd_ptr } else { thrd_ptr }
}

/// The running thread on `cpu_id` records a pages rendezvous and holds the cpu, itself, the recorded peer in
/// transit with it, and the endpoint at its descriptor `edp_idx`, which this cpu write-locks.
pub open spec fn ipc_pages_held(u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = u.thrd_mp.spec_index(thrd_ptr);
    let peer_thrd_ptr = thread.syscall_progress->Some_0->IpcPages_peer;
    let peer_thread = u.thrd_mp.spec_index(peer_thrd_ptr);
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& u.thrd_mp.dom().contains(thrd_ptr)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is IpcPages
    &&& u.thrd_mp.dom().contains(peer_thrd_ptr)
    &&& peer_thread.lock_state is WriteLocked
    &&& peer_thread.state is IPC_TRANSIT
    &&& peer_thread.state->IPC_TRANSIT_partner == thrd_ptr
    &&& edp_idx_valid(edp_idx)
    &&& thread.edp_descriptors.spec_index(edp_idx as int) is Some
    &&& u.edp_mp.dom().contains(edp_ptr)
    &&& u.edp_mp.spec_index(edp_ptr).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
}

/// The sender's and receiver's processes differ and both have page tables.
pub open spec fn ipc_pages_tables_present(u: KernelU, cpu_id: CpuId) -> bool {
    let source_prc_ptr = u.thrd_mp.spec_index(ipc_pages_sender(u, cpu_id)).owning_prc;
    let target_prc_ptr = u.thrd_mp.spec_index(ipc_pages_receiver(u, cpu_id)).owning_prc;
    &&& source_prc_ptr != target_prc_ptr
    &&& u.prc_mp.dom().contains(source_prc_ptr)
    &&& u.prc_mp.dom().contains(target_prc_ptr)
    &&& u.prc_mp.spec_index(source_prc_ptr).pt is Some
    &&& u.prc_mp.spec_index(target_prc_ptr).pt is Some
}

/// Every page of `range` is mapped in `pagetable`.
pub open spec fn ipc_pages_source_mapped(pagetable: PageTableU, range: VaRange4k) -> bool {
    forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> pagetable.mapping_4k.dom().contains(range.view().spec_index(i))
}

/// No 1G, 2M, or 4K leaf covers a page of `range`.
pub open spec fn ipc_pages_target_free(pagetable: PageTableU, range: VaRange4k) -> bool {
    forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> {
        let indices = spec_va2index(range.view().spec_index(i));
        &&& !pagetable.mapping_1g.dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
        &&& !pagetable.mapping_2m.dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
        &&& !pagetable.mapping_4k.dom().contains(range.view().spec_index(i))
    }
}

/// Every page of `range` in `pagetable` is a RAM page owned by `ctn_ptr` or one of its ancestors.
pub open spec fn ipc_pages_owners_compatible(u: KernelU, pagetable: PageTableU, ctn_ptr: RwLockContainerPtr, range: VaRange4k) -> bool {
    forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> {
        let owner = pagetable.mapping_4k.spec_index(range.view().spec_index(i)).owning_ctn.view();
        &&& u.ctn_mp.dom().contains(ctn_ptr)
        &&& !pagetable.mapping_4k.spec_index(range.view().spec_index(i)).is_io
        &&& u.ctn_mp.dom().contains(owner)
        &&& (ctn_ptr == owner || u.ctn_mp.spec_index(ctn_ptr).uppertree_seq.contains(owner))
    }
}

/// The checks a pages rendezvous makes under both locked page tables, in the implementation's order:
/// both ranges lie above the user-VA bound, every source page is mapped, the receiver has 4K quota for
/// the worst-case target directories, the target range is free, and every source page is a RAM page owned
/// by the receiver's container or one of its ancestors.
pub open spec fn ipc_pages_check_result(u: KernelU, cpu_id: CpuId) -> RetValueType {
    let progress = u.thrd_mp.spec_index(u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress->Some_0;
    let source_range = progress->IpcPages_source_range;
    let target_range = progress->IpcPages_target_range;
    let receiver_thread = u.thrd_mp.spec_index(ipc_pages_receiver(u, cpu_id));
    let source_pagetable = u.prc_mp.spec_index(u.thrd_mp.spec_index(ipc_pages_sender(u, cpu_id)).owning_prc).pt->Some_0;
    let target_pagetable = u.prc_mp.spec_index(receiver_thread.owning_prc).pt->Some_0;
    if !user_va_range(u, source_range) || !user_va_range(u, target_range) { RetValueType::ErrorIpcRangeNotUser }
    else if !ipc_pages_source_mapped(source_pagetable, source_range) { RetValueType::ErrorIpcSourceUnmapped }
    else if receiver_thread.quota_4k < 3 * target_range.len { RetValueType::ErrorNoQuota }
    else if !ipc_pages_target_free(target_pagetable, target_range) { RetValueType::ErrorVaInUse }
    else if !ipc_pages_owners_compatible(u, source_pagetable, receiver_thread.owning_ctn, source_range) { RetValueType::ErrorIpcPageOwnerMismatch }
    else { RetValueType::Success }
}

/// A pages rendezvous enters when the queue head of the endpoint at `edp_idx` waits in the opposite
/// direction with a Pages payload of the same length from another process.
#[verifier::opaque]
pub open spec fn ipc_pages_enter_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k) -> bool {
    &&& range.wf()
    &&& range.len > 0
    &&& ipc_rendezvous_step_pre(old_u, cpu_id, edp_idx, waiting_state, IpcPayload::Pages { va_range: range })
    &&& ipc_rendezvous_result(old_u, cpu_id, edp_idx, waiting_state, IpcPayload::Pages { va_range: range }) is Success
}

/// Entering write-locks the cpu, the running thread, the queue head, and the endpoint, moves the queue head off the endpoint's
/// queue into transit with the running thread as its partner, and records both ranges with the queue head as the peer.
#[verifier::opaque]
pub open spec fn ipc_pages_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let edp_ptr = old_u.thrd_mp.spec_index(thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let peer_thrd_ptr = endpoint.queue.spec_index(0);
    let peer_thread = old_u.thrd_mp.spec_index(peer_thrd_ptr);
    let peer_range = peer_thread.ipc_payload->Pages_va_range;
    let sends = waiting_state is SENDING;
    let progress = SyscallProgress::IpcPages { source_range: if sends { range } else { peer_range }, target_range: if sends { peer_range } else { range }, peer: peer_thrd_ptr, phase: IpcPagesPhase::Unlocked, result: None };
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..old_u.thrd_mp.spec_index(thrd_ptr) })
            .insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_edp_ptr: None,
                state: ThreadState::IPC_TRANSIT { partner: thrd_ptr, wait: if peer_thread.state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..peer_thread }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, queue: endpoint.queue.skip(1), ..endpoint }),
        ..old_u
    })
}

/// Locking runs after entering, while no other thread write-locks the sender's page table, no other thread write-locks
/// the receiver's page table to read it or holds it at all to fill it, and, when both ranges are user ranges, the existing
/// 2M windows of both ranges are unlocked and, to read, every 2M window of the target range exists.
#[verifier::opaque]
pub open spec fn ipc_pages_lock_tables_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, phase: IpcPagesPhase) -> bool {
    let progress = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress->Some_0;
    let source_range = progress->IpcPages_source_range;
    let target_range = progress->IpcPages_target_range;
    let source_pagetable = old_u.prc_mp.spec_index(old_u.thrd_mp.spec_index(ipc_pages_sender(old_u, cpu_id)).owning_prc).pt->Some_0;
    let target_pagetable = old_u.prc_mp.spec_index(old_u.thrd_mp.spec_index(ipc_pages_receiver(old_u, cpu_id)).owning_prc).pt->Some_0;
    &&& ipc_pages_held(old_u, cpu_id, edp_idx)
    &&& progress->IpcPages_phase is Unlocked
    &&& progress->IpcPages_result is None
    &&& phase is Read || phase is Fill
    &&& ipc_pages_tables_present(old_u, cpu_id)
    &&& !(source_pagetable.lock_state is WriteLocked)
    &&& if phase is Fill { target_pagetable.lock_state is Unlocked } else { !(target_pagetable.lock_state is WriteLocked) }
    &&& user_va_range(old_u, source_range) && user_va_range(old_u, target_range)
        ==> pagetable_range_windows_unlocked(source_pagetable.pt_window_locks, source_range) && pagetable_range_windows_unlocked(target_pagetable.pt_window_locks, target_range)
    &&& phase is Read && user_va_range(old_u, source_range) && user_va_range(old_u, target_range)
        ==> pagetable_range_windows_exist(target_pagetable.pt_window_locks, target_range)
}

/// Locking read-locks the sender's page table, read-locks the receiver's or write-locks it to fill it, write-locks the existing 2M
/// windows of both ranges when both are user ranges, and records `phase`.
#[verifier::opaque]
pub open spec fn ipc_pages_lock_tables_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, phase: IpcPagesPhase) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let progress = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    let source_range = progress->IpcPages_source_range;
    let target_range = progress->IpcPages_target_range;
    let source_prc_ptr = old_u.thrd_mp.spec_index(ipc_pages_sender(old_u, cpu_id)).owning_prc;
    let target_prc_ptr = old_u.thrd_mp.spec_index(ipc_pages_receiver(old_u, cpu_id)).owning_prc;
    let new_progress = SyscallProgress::IpcPages { source_range, target_range, peer: progress->IpcPages_peer, phase, result: None };
    let user = user_va_range(old_u, source_range) && user_va_range(old_u, target_range);
    let source_pagetable = old_u.prc_mp.spec_index(source_prc_ptr).pt->Some_0;
    let target_pagetable = old_u.prc_mp.spec_index(target_prc_ptr).pt->Some_0;
    let source_windows = if user { pagetable_window_locks_after_locking_range(source_pagetable.pt_window_locks, source_range, cpu_id) } else { source_pagetable.pt_window_locks };
    let target_windows = if user { pagetable_window_locks_after_locking_range(target_pagetable.pt_window_locks, target_range, cpu_id) } else { target_pagetable.pt_window_locks };
    new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        prc_mp: old_u.prc_mp.insert(source_prc_ptr, ProcessU {
            pt: Some(PageTableU { lock_state: source_pagetable.lock_state.with_reader(cpu_id), pt_window_locks: source_windows, ..source_pagetable }), ..old_u.prc_mp.spec_index(source_prc_ptr)
        }).insert(target_prc_ptr, ProcessU {
            pt: Some(PageTableU { lock_state: if phase is Fill { LockStateU::WriteLocked { writer: cpu_id } } else { target_pagetable.lock_state.with_reader(cpu_id) }, pt_window_locks: target_windows, ..target_pagetable }),
            ..old_u.prc_mp.spec_index(target_prc_ptr)
        }),
        ..old_u
    })
}

/// Checking runs after locking, while the sender's page table is read-locked, the receiver's is read-locked or write-locked
/// to fill it as recorded, and nothing is released.
#[verifier::opaque]
pub open spec fn ipc_pages_check_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let progress = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress->Some_0;
    let phase = progress->IpcPages_phase;
    let source_pagetable = old_u.prc_mp.spec_index(old_u.thrd_mp.spec_index(ipc_pages_sender(old_u, cpu_id)).owning_prc).pt->Some_0;
    let target_pagetable = old_u.prc_mp.spec_index(old_u.thrd_mp.spec_index(ipc_pages_receiver(old_u, cpu_id)).owning_prc).pt->Some_0;
    &&& ipc_pages_held(old_u, cpu_id, edp_idx)
    &&& phase is Read || phase is Fill
    &&& progress->IpcPages_result is None
    &&& ipc_pages_tables_present(old_u, cpu_id)
    &&& source_pagetable.lock_state.read_held_by(cpu_id)
    &&& if phase is Fill { target_pagetable.lock_state == LockStateU::WriteLocked { writer: cpu_id } } else { target_pagetable.lock_state.read_held_by(cpu_id) }
}

/// A passed check starts sharing the recorded ranges at their first page; a failed check releases both page tables, which
/// other readers may still hold, and the 2M windows of both ranges when both are user ranges, and records its result.
#[verifier::opaque]
pub open spec fn ipc_pages_check_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let progress = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    let source_range = progress->IpcPages_source_range;
    let target_range = progress->IpcPages_target_range;
    let result = ipc_pages_check_result(old_u, cpu_id);
    let source_prc_ptr = old_u.thrd_mp.spec_index(ipc_pages_sender(old_u, cpu_id)).owning_prc;
    let target_prc_ptr = old_u.thrd_mp.spec_index(ipc_pages_receiver(old_u, cpu_id)).owning_prc;
    let user = user_va_range(old_u, source_range) && user_va_range(old_u, target_range);
    let source_pagetable = old_u.prc_mp.spec_index(source_prc_ptr).pt->Some_0;
    let target_pagetable = old_u.prc_mp.spec_index(target_prc_ptr).pt->Some_0;
    let source_windows = if user { pagetable_window_locks_after_unlocking_range(source_pagetable.pt_window_locks, source_range) } else { source_pagetable.pt_window_locks };
    let target_windows = if user { pagetable_window_locks_after_unlocking_range(target_pagetable.pt_window_locks, target_range) } else { target_pagetable.pt_window_locks };
    let new_progress = if result is Success {
        SyscallProgress::Share4k { source_range, target_range, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::IpcPages { peer: progress->IpcPages_peer } }
    } else {
        SyscallProgress::IpcPages { source_range, target_range, peer: progress->IpcPages_peer, phase: IpcPagesPhase::Unlocked, result: Some(result) }
    };
    let thrd_mp = old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..old_u.thrd_mp.spec_index(thrd_ptr) });
    if result is Success { new_u == (KernelU { thrd_mp, ..old_u }) } else {
        new_u == (KernelU {
            thrd_mp,
            prc_mp: old_u.prc_mp.insert(source_prc_ptr, ProcessU {
                pt: Some(PageTableU { lock_state: source_pagetable.lock_state.without_reader(cpu_id), pt_window_locks: source_windows, ..source_pagetable }), ..old_u.prc_mp.spec_index(source_prc_ptr)
            }).insert(target_prc_ptr, ProcessU {
                pt: Some(PageTableU { lock_state: target_pagetable.lock_state.without_reader(cpu_id), pt_window_locks: target_windows, ..target_pagetable }), ..old_u.prc_mp.spec_index(target_prc_ptr)
            }),
            ..old_u
        })
    }
}

/// Downgrading runs after the receiver's missing directories are installed and before the first page is shared, while the
/// sender's page table is read-locked and the receiver's is write-locked, with every 2M window of the target range present.
#[verifier::opaque]
pub open spec fn ipc_pages_downgrade_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let progress = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let source_prc_ptr = old_u.thrd_mp.spec_index(objects.source_thrd).owning_prc;
    let source_pagetable = old_u.prc_mp.spec_index(source_prc_ptr).pt;
    let target_pagetable = old_u.prc_mp.spec_index(objects.target).pt;
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_origin is IpcPages
    &&& progress->Share4k_shared == 0
    &&& source_prc_ptr != objects.target
    &&& old_u.prc_mp.dom().contains(source_prc_ptr)
    &&& old_u.prc_mp.dom().contains(objects.target)
    &&& source_pagetable is Some
    &&& target_pagetable is Some
    &&& source_pagetable->Some_0.lock_state is ReadLocked
    &&& target_pagetable->Some_0.lock_state is WriteLocked
    &&& pagetable_range_windows_exist(target_pagetable->Some_0.pt_window_locks, progress->Share4k_target_range)
}

/// Downgrading turns the write lock on the receiver's page table into a read lock.
#[verifier::opaque]
pub open spec fn ipc_pages_downgrade_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let target_prc_ptr = share_4k_objects(old_u, cpu_id).target;
    let target_process = old_u.prc_mp.spec_index(target_prc_ptr);
    new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(target_prc_ptr, ProcessU {
            pt: Some(PageTableU { lock_state: target_process.pt->Some_0.lock_state.with_reader(cpu_id), ..target_process.pt->Some_0 }), ..target_process
        }),
        ..old_u
    })
}

/// Unlocking runs after every page of a pages rendezvous is shared, while both page tables are read-locked.
#[verifier::opaque]
pub open spec fn ipc_pages_unlock_tables_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let progress = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let source_prc_ptr = old_u.thrd_mp.spec_index(objects.source_thrd).owning_prc;
    let source_pagetable = old_u.prc_mp.spec_index(source_prc_ptr).pt;
    let target_pagetable = old_u.prc_mp.spec_index(objects.target).pt;
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_origin is IpcPages
    &&& old_u.thrd_mp.spec_index(progress->Share4k_origin->IpcPages_peer).state is IPC_TRANSIT
    &&& progress->Share4k_shared == progress->Share4k_source_range.len
    &&& source_prc_ptr != objects.target
    &&& old_u.prc_mp.dom().contains(source_prc_ptr)
    &&& old_u.prc_mp.dom().contains(objects.target)
    &&& source_pagetable is Some
    &&& target_pagetable is Some
    &&& source_pagetable->Some_0.lock_state.read_held_by(cpu_id)
    &&& target_pagetable->Some_0.lock_state.read_held_by(cpu_id)
}

/// Releasing both page tables, which other readers may still hold, and the 2M windows of both ranges records that the rendezvous
/// succeeded.
#[verifier::opaque]
pub open spec fn ipc_pages_unlock_tables_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let progress = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let source_prc_ptr = old_u.thrd_mp.spec_index(objects.source_thrd).owning_prc;
    let source_pagetable = old_u.prc_mp.spec_index(source_prc_ptr).pt->Some_0;
    let target_pagetable = old_u.prc_mp.spec_index(objects.target).pt->Some_0;
    let source_windows = pagetable_window_locks_after_unlocking_range(source_pagetable.pt_window_locks, progress->Share4k_source_range);
    let target_windows = pagetable_window_locks_after_unlocking_range(target_pagetable.pt_window_locks, progress->Share4k_target_range);
    let new_progress = SyscallProgress::IpcPages {
        source_range: progress->Share4k_source_range, target_range: progress->Share4k_target_range, peer: progress->Share4k_origin->IpcPages_peer,
        phase: IpcPagesPhase::Unlocked, result: Some(RetValueType::Success),
    };
    new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        prc_mp: old_u.prc_mp.insert(source_prc_ptr, ProcessU {
            pt: Some(PageTableU { lock_state: source_pagetable.lock_state.without_reader(cpu_id), pt_window_locks: source_windows, ..source_pagetable }), ..old_u.prc_mp.spec_index(source_prc_ptr)
        }).insert(objects.target, ProcessU {
            pt: Some(PageTableU { lock_state: target_pagetable.lock_state.without_reader(cpu_id), pt_window_locks: target_windows, ..target_pagetable }), ..old_u.prc_mp.spec_index(objects.target)
        }),
        ..old_u
    })
}

/// The one step of a pages transfer recorded after entering.
#[verifier::opaque]
pub open spec fn ipc_pages_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k) -> bool {
    &&& trace.len() == 1
    &&& trace.spec_index(0).old_u == pre
    &&& ipc_pages_enter_step_pre(pre, cpu_id, edp_idx, waiting_state, range)
    &&& ipc_pages_enter_step(pre, trace.spec_index(0).new_u, cpu_id, edp_idx, waiting_state, range)
}

/// The two steps of a pages transfer recorded after locking both page tables in mode `phase`.
#[verifier::opaque]
pub open spec fn ipc_pages_trace_after_lock(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, phase: IpcPagesPhase) -> bool {
    &&& trace.len() == 2
    &&& trace.spec_index(0).old_u == pre
    &&& ipc_pages_enter_step_pre(pre, cpu_id, edp_idx, waiting_state, range)
    &&& ipc_pages_enter_step(pre, trace.spec_index(0).new_u, cpu_id, edp_idx, waiting_state, range)
    &&& ipc_pages_lock_tables_step_pre(trace.spec_index(1).old_u, cpu_id, edp_idx, phase)
    &&& ipc_pages_lock_tables_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, phase)
}

/// The steps of a pages transfer recorded from `start` on after a passed check and every directory, downgrade, and share
/// step.
#[verifier::opaque]
pub open spec fn ipc_pages_trace_after_share(trace: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k) -> bool {
    &&& 0 <= start
    // enter + lock + check, then per page up to three directory steps and one share step, and at most one downgrade
    &&& start + range.len + 3 <= trace.len() <= start + 4 * range.len + 4
    &&& trace.spec_index(start).old_u == pre
    &&& ipc_pages_enter_step_pre(pre, cpu_id, edp_idx, waiting_state, range)
    &&& ipc_pages_enter_step(pre, trace.spec_index(start).new_u, cpu_id, edp_idx, waiting_state, range)
    &&& (ipc_pages_lock_tables_step_pre(trace.spec_index(start + 1).old_u, cpu_id, edp_idx, IpcPagesPhase::Read) && ipc_pages_lock_tables_step(trace.spec_index(start + 1).old_u, trace.spec_index(start + 1).new_u, cpu_id, IpcPagesPhase::Read)
        || ipc_pages_lock_tables_step_pre(trace.spec_index(start + 1).old_u, cpu_id, edp_idx, IpcPagesPhase::Fill) && ipc_pages_lock_tables_step(trace.spec_index(start + 1).old_u, trace.spec_index(start + 1).new_u, cpu_id, IpcPagesPhase::Fill))
    &&& ipc_pages_check_step_pre(trace.spec_index(start + 2).old_u, cpu_id, edp_idx)
    &&& ipc_pages_check_step(trace.spec_index(start + 2).old_u, trace.spec_index(start + 2).new_u, cpu_id)
    &&& ipc_pages_check_result(trace.spec_index(start + 2).old_u, cpu_id) is Success
    &&& forall|j: int| #![trigger trace.spec_index(j)] start + 3 <= j < trace.len()
        ==> share_4k_middle_step(trace.spec_index(j), cpu_id) || ipc_pages_downgrade_step_pre(trace.spec_index(j).old_u, cpu_id) && ipc_pages_downgrade_step(trace.spec_index(j).old_u, trace.spec_index(j).new_u, cpu_id)
}

/// The steps of a pages transfer before it finishes: enter, lock both page tables to read or to fill, and check, then on a
/// passed check the directory, downgrade, and share steps and unlocking both page tables. `result` is the check result.
#[verifier::opaque]
pub open spec fn ipc_pages_mapping_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, result: RetValueType) -> bool {
    // enter + lock + check, then on a pass per page up to three directory steps and one share step, at most one downgrade, and unlock
    &&& if result is Success { range.len + 4 <= trace.len() <= 4 * range.len + 5 } else { trace.len() == 3 }
    &&& trace.spec_index(0).old_u == pre
    &&& ipc_pages_enter_step_pre(pre, cpu_id, edp_idx, waiting_state, range)
    &&& ipc_pages_enter_step(pre, trace.spec_index(0).new_u, cpu_id, edp_idx, waiting_state, range)
    &&& (ipc_pages_lock_tables_step_pre(trace.spec_index(1).old_u, cpu_id, edp_idx, IpcPagesPhase::Read) && ipc_pages_lock_tables_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, IpcPagesPhase::Read)
        || ipc_pages_lock_tables_step_pre(trace.spec_index(1).old_u, cpu_id, edp_idx, IpcPagesPhase::Fill) && ipc_pages_lock_tables_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, IpcPagesPhase::Fill))
    &&& ipc_pages_check_step_pre(trace.spec_index(2).old_u, cpu_id, edp_idx)
    &&& ipc_pages_check_step(trace.spec_index(2).old_u, trace.spec_index(2).new_u, cpu_id)
    &&& result == ipc_pages_check_result(trace.spec_index(2).old_u, cpu_id)
    &&& result is Success ==> {
        &&& forall|j: int| #![trigger trace.spec_index(j)] 3 <= j < trace.len() - 1
            ==> share_4k_middle_step(trace.spec_index(j), cpu_id) || ipc_pages_downgrade_step_pre(trace.spec_index(j).old_u, cpu_id) && ipc_pages_downgrade_step(trace.spec_index(j).old_u, trace.spec_index(j).new_u, cpu_id)
        &&& ipc_pages_unlock_tables_step_pre(trace.last().old_u, cpu_id)
        &&& ipc_pages_unlock_tables_step(trace.last().old_u, trace.last().new_u, cpu_id)
    }
}

/// A pages rendezvous is one rendezvous error step on `ErrorIpcTypeMismatch` or `ErrorIpcSameProcess`, the mapping steps and an
/// exit step after a passed rendezvous, or a stuttering rejection.
#[verifier::opaque]
pub open spec fn ipc_pages_rendezvous_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, range: VaRange4k, ret: RetValueType) -> bool {
    if ret is ErrorIpcSameProcess || ret is ErrorIpcTypeMismatch {
        &&& range.wf()
        &&& range.len > 0
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre && trace.spec_index(0).new_u == post
        &&& ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, waiting_state, IpcPayload::Pages { va_range: range })
        &&& ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, waiting_state, IpcPayload::Pages { va_range: range })
        &&& ipc_rendezvous_step(pre, post, cpu_id, edp_idx, waiting_state, IpcPayload::Pages { va_range: range })
    } else if ret is Success || ret is ErrorIpcSourceUnmapped || ret is ErrorIpcPageOwnerMismatch || ret is ErrorNoQuota || ret is ErrorVaInUse || ret is ErrorIpcRangeNotUser {
        &&& trace.len() >= 2
        &&& trace.last().new_u == post
        &&& ipc_pages_mapping_trace(trace.subrange(0, trace.len() - 1), pre, cpu_id, edp_idx, waiting_state, range, ret)
        &&& ipc_pages_exit_step_pre(trace.last().old_u, cpu_id, edp_idx)
        &&& ipc_pages_exit_step(trace.last().old_u, post, cpu_id, edp_idx)
    } else { trace.len() == 0 && post == pre }
}

/// A pages send or receive blocks or stutters on CpuIdle as ordinary IPC with a Pages payload, and otherwise follows the pages
/// rendezvous trace.
#[verifier::opaque]
pub open spec fn ipc_pages_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx,
    waiting_state: ThreadState, range: VaRange4k, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    if ret is CpuIdle {
        &&& range.wf()
        &&& range.len > 0
        &&& ipc_ordinary_syscall_trace(trace, pre, post, cpu_id, edp_idx, waiting_state, IpcPayload::Pages { va_range: range }, flushed_default_pcid, ret)
    } else { ipc_pages_rendezvous_trace(trace, pre, post, cpu_id, edp_idx, waiting_state, range, ret) }
}

/// Finishing runs after the page tables are released with a result, while the running thread holds the cpu, itself,
/// the peer in transit with it, and the endpoint, but no page table.
#[verifier::opaque]
pub open spec fn ipc_pages_exit_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let progress = old_u.thrd_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).syscall_progress->Some_0;
    let peer_thread = old_u.thrd_mp.spec_index(progress->IpcPages_peer);
    &&& ipc_pages_held(old_u, cpu_id, edp_idx)
    &&& progress->IpcPages_result is Some
    &&& progress->IpcPages_phase is Unlocked
    &&& old_u.ctn_mp.dom().contains(peer_thread.owning_ctn)
}

/// Finishing schedules the transit peer with the recorded result, clears the running thread's progress, and releases the
/// cpu, both threads, and the endpoint.
#[verifier::opaque]
pub open spec fn ipc_pages_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let progress = thread.syscall_progress->Some_0;
    let peer_thrd_ptr = progress->IpcPages_peer;
    let peer_thread = old_u.thrd_mp.spec_index(peer_thrd_ptr);
    let edp_ptr = thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let peer_ctn_ptr = peer_thread.owning_ctn;
    let peer_container = old_u.ctn_mp.spec_index(peer_ctn_ptr);
    let wake_cpu_id = if peer_ctn_ptr == thread.owning_ctn { cpu_id } else { peer_thread.last_cpu };
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread })
            .insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id },
                blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(progress->IpcPages_result->Some_0), ..peer_thread }),
        edp_mp: old_u.edp_mp.insert(edp_ptr, EndpointU { lock_state: LockStateU::Unlocked, ..old_u.edp_mp.spec_index(edp_ptr) }),
        ctn_mp: old_u.ctn_mp.insert(peer_ctn_ptr, ContainerU {
            run_queues: peer_container.run_queues.update(wake_cpu_id as int, peer_container.run_queues.spec_index(wake_cpu_id as int).push(peer_thrd_ptr)), ..peer_container
        }),
        ..old_u
    })
}

/// The one step of an endpoint transfer recorded after moving the queue head into transit.
#[verifier::opaque]
pub open spec fn ipc_endpoint_trace_after_transit(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx) -> bool {
    &&& trace.len() == 1
    &&& trace.spec_index(0).old_u == pre
    &&& ipc_endpoint_transit_step_pre(pre, cpu_id, edp_idx, waiting_state, payload_edp_idx)
    &&& ipc_endpoint_transit_step(pre, trace.spec_index(0).new_u, cpu_id, edp_idx, waiting_state, payload_edp_idx)
}

/// Endpoint rendezvous is the transit and exit steps on `Success` or `ErrorIpcEndpointOwnerMismatch`, one rendezvous
/// error step, or a stuttering rejection.
#[verifier::opaque]
pub open spec fn ipc_endpoint_rendezvous_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx, ret: RetValueType) -> bool {
    if ret is Success || ret is ErrorIpcEndpointOwnerMismatch {
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(1).new_u == post
        &&& ipc_endpoint_transit_step_pre(pre, cpu_id, edp_idx, waiting_state, payload_edp_idx)
        &&& ipc_endpoint_transit_step(pre, trace.spec_index(0).new_u, cpu_id, edp_idx, waiting_state, payload_edp_idx)
        &&& ipc_endpoint_exit_step_pre(trace.spec_index(1).old_u, cpu_id)
        &&& ipc_endpoint_exit_step(trace.spec_index(1).old_u, post, cpu_id)
        &&& ret == ipc_endpoint_finish_result(trace.spec_index(1).old_u, cpu_id)
    } else if ret is ErrorIpcEndpointSourceInvalid || ret is ErrorIpcEndpointTargetInUse || ret is ErrorIpcTypeMismatch {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, waiting_state, IpcPayload::Endpoint { edp_idx: payload_edp_idx })
        &&& ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, waiting_state, IpcPayload::Endpoint { edp_idx: payload_edp_idx })
        &&& ipc_rendezvous_step(pre, post, cpu_id, edp_idx, waiting_state, IpcPayload::Endpoint { edp_idx: payload_edp_idx })
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// An endpoint send or receive blocks or stutters on CpuIdle as ordinary IPC with an Endpoint payload, and otherwise follows the
/// endpoint rendezvous trace.
#[verifier::opaque]
pub open spec fn ipc_endpoint_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload_edp_idx: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    if ret is CpuIdle {
        ipc_ordinary_syscall_trace(trace, pre, post, cpu_id, edp_idx, waiting_state,
            IpcPayload::Endpoint { edp_idx: payload_edp_idx }, flushed_default_pcid, ret)
    } else { ipc_endpoint_rendezvous_trace(trace, pre, post, cpu_id, edp_idx, waiting_state, payload_edp_idx, ret) }
}

/// The result and the complete trace of a blocking empty send or receive in `direction`, given the default-PCID flush that the
/// entry state decides.
pub open spec fn ipc_empty_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    direction: ThreadState, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_ordinary_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        direction, IpcPayload::Empty, flushed_default_pcid, ret)
    &&& ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, direction, true)
}

/// What a blocking empty send or receive in `direction` ensures: `ipc_empty_syscall_spec` on the projected states for the steps
/// after `prefix`; a `CpuIdle` return from a Running cpu that no killer marked appends one block step from `pre` to `post` after
/// `prefix`.
pub open spec fn ipc_empty_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, direction: ThreadState, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let trace = steps.subrange(prefix.len() as int, steps.len() as int);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& ipc_empty_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, direction, flushed_default_pcid, ret)
    &&& ret is CpuIdle && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
        &&& steps == prefix.push(KernelStep { old_u: pre_u, new_u: post_u })
        &&& ipc_block_step_pre(pre_u, cpu_id, edp_idx, direction)
        &&& ipc_block_step(pre_u, post_u, cpu_id, edp_idx,
            direction, IpcPayload::Empty, flushed_default_pcid)
    }
}

/// What `syscall_send_empty` ensures: `ipc_empty_syscall_ensures` for a send.
pub open spec fn send_empty_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    ipc_empty_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::SENDING, ret)
}

/// The result and the complete trace of a non-blocking empty send or receive in `direction`, given the default-PCID flush that
/// the entry state decides.
pub open spec fn ipc_empty_no_block_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    direction: ThreadState, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_ordinary_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        direction, IpcPayload::Empty, flushed_default_pcid, ret)
    &&& ret is Success || ret is CpuIdle || ret is ErrorIpcNoPeer || ret is ErrorIpcSameDirection || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, direction, false)
}

/// What a non-blocking empty send or receive in `direction` ensures: `ipc_empty_no_block_syscall_spec` on the projected states;
/// unless it returns `CpuIdle`, the cpu still runs the same thread; a no-peer or same-direction rejection leaves the endpoint's
/// queue unchanged, and that queue is empty or holds threads of the same direction.
pub open spec fn ipc_empty_no_block_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, direction: ThreadState, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& ipc_empty_no_block_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, direction, flushed_default_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
    &&& !(ret is CpuIdle) ==> post.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().state == (ThreadState::RUNNING { cpu_id })
    &&& ret is ErrorIpcNoPeer || ret is ErrorIpcSameDirection ==> {
        let current_thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
        let endpoint_option = pre.thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view().spec_index(edp_idx as int);
        let edp_ptr = endpoint_option->Some_0;
        &&& endpoint_option is Some
        &&& pre.edp_mp.dom().contains(edp_ptr)
        &&& post.edp_mp.dom().contains(edp_ptr)
        &&& post.edp_mp.spec_index(edp_ptr).view().queue == pre.edp_mp.spec_index(edp_ptr).view().queue
        &&& if ret is ErrorIpcNoPeer {
            pre.edp_mp.spec_index(edp_ptr).view().queue.len() == 0
        } else {
            &&& pre.edp_mp.spec_index(edp_ptr).view().queue.len() > 0
            &&& pre.edp_mp.spec_index(edp_ptr).view().queue_state == (if direction is SENDING { EndpointState::SEND } else { EndpointState::RECEIVE })
        }
    }
}

/// What `syscall_send_empty_no_block` ensures: `ipc_empty_no_block_syscall_ensures` for a send.
pub open spec fn send_empty_no_block_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    ret: RetValueType,
) -> bool {
    ipc_empty_no_block_syscall_ensures(pre, post, trace, cpu_id, edp_idx, ThreadState::SENDING, ret)
}

/// What `syscall_receive_empty` ensures: `ipc_empty_syscall_ensures` for a receive.
pub open spec fn receive_empty_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    ipc_empty_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::RECEIVING, ret)
}

/// What `syscall_receive_empty_no_block` ensures: `ipc_empty_no_block_syscall_ensures` for a receive.
pub open spec fn receive_empty_no_block_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    ipc_empty_no_block_syscall_ensures(pre, post, trace, cpu_id, edp_idx, ThreadState::RECEIVING, ret)
}

/// The result and the complete trace of `syscall_send_cpu`, given the default-PCID flush that the entry state decides.
pub open spec fn send_cpu_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    transfer_cpu_id: CpuId, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_ordinary_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        ThreadState::SENDING, IpcPayload::Cpu { cpu_id: transfer_cpu_id }, flushed_default_pcid, ret)
    &&& ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, ThreadState::SENDING, true)
}

/// What `syscall_send_cpu` ensures: `send_cpu_syscall_spec` on the projected states for the steps after `prefix`; a `CpuIdle`
/// return from a Running cpu that no killer marked appends one block step from `pre` to `post` after `prefix`; on success the cpu
/// `transfer_cpu_id` is Off and belongs to another container.
pub open spec fn send_cpu_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, transfer_cpu_id: CpuId, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let trace = steps.subrange(prefix.len() as int, steps.len() as int);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& send_cpu_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, transfer_cpu_id, flushed_default_pcid, ret)
    &&& ret is CpuIdle && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
        &&& steps == prefix.push(KernelStep { old_u: pre_u, new_u: post_u })
        &&& ipc_block_step_pre(pre_u, cpu_id, edp_idx, ThreadState::SENDING)
        &&& ipc_block_step(pre_u, post_u, cpu_id, edp_idx,
            ThreadState::SENDING, IpcPayload::Cpu { cpu_id: transfer_cpu_id }, flushed_default_pcid)
    }
    &&& ret is Success ==> post.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off && post.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn != pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
}

/// The result and the complete trace of `syscall_receive_cpu`, given the default-PCID flush that the entry state decides; a
/// returned cpu id is valid.
pub open spec fn receive_cpu_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ret is SuccessUsize ==> index_valid(NUM_CPUS, ret->SuccessUsize_value)
    &&& ipc_ordinary_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        ThreadState::RECEIVING, IpcPayload::ReceiveCpu, flushed_default_pcid, ret)
    &&& ret is SuccessUsize || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
        || ret is ErrorIpcSameContainer || ret is ErrorIpcCpuOwnerMismatch || ret is ErrorIpcCpuNotOff
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, ThreadState::RECEIVING, true)
}

/// What `syscall_receive_cpu` ensures: `receive_cpu_syscall_spec` on the projected states for the steps after `prefix`; on
/// success the returned cpu is Off and belongs to the receiver's container; a `CpuIdle` return from a Running cpu that no killer
/// marked appends one block step from `pre` to `post` after `prefix`.
pub open spec fn receive_cpu_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let trace = steps.subrange(prefix.len() as int, steps.len() as int);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& receive_cpu_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, flushed_default_pcid, ret)
    &&& ret is SuccessUsize ==> post.cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().state is Off
        && post.cpu_arr.spec_index(ret->SuccessUsize_value).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
    &&& ret is CpuIdle && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
        &&& steps == prefix.push(KernelStep { old_u: pre_u, new_u: post_u })
        &&& ipc_block_step_pre(pre_u, cpu_id, edp_idx, ThreadState::RECEIVING)
        &&& ipc_block_step(pre_u, post_u, cpu_id, edp_idx,
            ThreadState::RECEIVING, IpcPayload::ReceiveCpu, flushed_default_pcid)
    }
}

/// The result and the complete trace of a PCI-function send or receive in `direction`, given the default-PCID flush that the
/// entry state decides.
pub open spec fn ipc_pci_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    direction: ThreadState, bus: u8, dev: u8, fun: u8, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_ordinary_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        direction, IpcPayload::Pci { bus, dev, fun }, flushed_default_pcid, ret)
    &&& ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
        || ret is ErrorIpcSameProcess || ret is ErrorIpcPciOwnerMismatch || ret is ErrorIpcPciBarMapped || ret is ErrorIpcPciReceiverFull
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, direction, true)
}

/// What a PCI-function send or receive in `direction` ensures: `ipc_pci_syscall_spec` on the projected states for the steps after
/// `prefix`; a `CpuIdle` return from a Running cpu that no killer marked appends one block step from `pre` to `post` after
/// `prefix`.
pub open spec fn ipc_pci_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, direction: ThreadState, bus: u8, dev: u8, fun: u8, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let trace = steps.subrange(prefix.len() as int, steps.len() as int);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& ipc_pci_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, direction, bus, dev, fun, flushed_default_pcid, ret)
    &&& ret is CpuIdle && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
        &&& steps == prefix.push(KernelStep { old_u: pre_u, new_u: post_u })
        &&& ipc_block_step_pre(pre_u, cpu_id, edp_idx, direction)
        &&& ipc_block_step(pre_u, post_u, cpu_id, edp_idx,
            direction, IpcPayload::Pci { bus, dev, fun }, flushed_default_pcid)
    }
}

/// What `syscall_send_pci` ensures: `ipc_pci_syscall_ensures` for a send.
pub open spec fn send_pci_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, bus: u8, dev: u8, fun: u8, ret: RetValueType,
) -> bool {
    ipc_pci_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::SENDING, bus, dev, fun, ret)
}

/// What `syscall_receive_pci` ensures: `ipc_pci_syscall_ensures` for a receive.
pub open spec fn receive_pci_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, bus: u8, dev: u8, fun: u8, ret: RetValueType,
) -> bool {
    ipc_pci_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::RECEIVING, bus, dev, fun, ret)
}

/// The result and the complete trace of an endpoint send or receive in `direction`, given the default-PCID flush that the entry
/// state decides.
pub open spec fn ipc_endpoint_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    direction: ThreadState, descriptor: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_endpoint_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        direction, descriptor, flushed_default_pcid, ret)
    &&& ret is Success || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch
        || ret is ErrorIpcEndpointSourceInvalid || ret is ErrorIpcEndpointTargetInUse || ret is ErrorIpcEndpointOwnerMismatch
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, direction, true)
}

/// What an endpoint send or receive in `direction` ensures: `ipc_endpoint_syscall_spec` on the projected states for the steps
/// after `prefix`; a `CpuIdle` return from a Running cpu that no killer marked appends one block step from `pre` to `post` after
/// `prefix`.
pub open spec fn ipc_endpoint_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>,
    cpu_id: CpuId, edp_idx: EndpointIdx, direction: ThreadState, descriptor: EndpointIdx, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let trace = steps.subrange(prefix.len() as int, steps.len() as int);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& ipc_endpoint_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, direction, descriptor, flushed_default_pcid, ret)
    &&& ret is CpuIdle && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
        &&& steps == prefix.push(KernelStep { old_u: pre_u, new_u: post_u })
        &&& ipc_block_step_pre(pre_u, cpu_id, edp_idx, direction)
        &&& ipc_block_step(pre_u, post_u, cpu_id, edp_idx,
            direction, IpcPayload::Endpoint { edp_idx: descriptor }, flushed_default_pcid)
    }
}

/// What `syscall_send_endpoint` ensures: `ipc_endpoint_syscall_ensures` for a send of descriptor `source_edp_idx`.
pub open spec fn send_endpoint_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, source_edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    ipc_endpoint_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::SENDING, source_edp_idx, ret)
}

/// What `syscall_receive_endpoint` ensures: `ipc_endpoint_syscall_ensures` for a receive into descriptor `target_edp_idx`.
pub open spec fn receive_endpoint_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, target_edp_idx: EndpointIdx, ret: RetValueType,
) -> bool {
    ipc_endpoint_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::RECEIVING, target_edp_idx, ret)
}

/// The result and the complete trace of a send or receive of `len` pages at `va` in `direction`, given the default-PCID flush
/// that the entry state decides; malformed arguments return `Error`.
pub open spec fn ipc_pages_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    direction: ThreadState, va: VAddr, len: usize, flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_pages_syscall_trace(trace,
        pre, post, cpu_id, edp_idx,
        direction, spec_va_range_4k(va, len),
        flushed_default_pcid, ret)
    &&& ret is Success || ret is CpuIdle || ret is Error || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled
        || ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess || ret is ErrorIpcSourceUnmapped || ret is ErrorIpcPageOwnerMismatch || ret is ErrorNoQuota || ret is ErrorVaInUse || ret is ErrorIpcRangeNotUser
    &&& ipc_pages_args_invalid(va, len) ==> ret is Error
    &&& !ipc_pages_args_invalid(va, len) ==> ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, direction, true)
}

/// What a send or receive of `len` pages at `va` in `direction` ensures: `ipc_pages_syscall_spec` on the projected states for the
/// steps after `prefix`; a `CpuIdle` return from a Running cpu that no killer marked appends one block step from `pre` to `post`
/// after `prefix`.
pub open spec fn ipc_pages_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, direction: ThreadState, va: VAddr, len: usize, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let trace = steps.subrange(prefix.len() as int, steps.len() as int);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& ipc_pages_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, direction, va, len, flushed_default_pcid, ret)
    &&& ret is CpuIdle && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed() ==> {
        &&& steps == prefix.push(KernelStep { old_u: pre_u, new_u: post_u })
        &&& ipc_block_step_pre(pre_u, cpu_id, edp_idx, direction)
        &&& ipc_block_step(pre_u, post_u, cpu_id, edp_idx,
            direction, IpcPayload::Pages { va_range: spec_va_range_4k(va, len) }, flushed_default_pcid)
    }
}

/// What `syscall_send_pages` ensures: `ipc_pages_syscall_ensures` for a send.
pub open spec fn send_pages_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, va: VAddr, len: usize, ret: RetValueType,
) -> bool {
    ipc_pages_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::SENDING, va, len, ret)
}

/// What `syscall_receive_pages` ensures: `ipc_pages_syscall_ensures` for a receive.
pub open spec fn receive_pages_syscall_ensures(pre: &KernelK, post: &KernelK, prefix: Seq<KernelStep>, steps: Seq<KernelStep>, cpu_id: CpuId,
    edp_idx: EndpointIdx, va: VAddr, len: usize, ret: RetValueType,
) -> bool {
    ipc_pages_syscall_ensures(pre, post, prefix, steps, cpu_id, edp_idx, ThreadState::RECEIVING, va, len, ret)
}
}
