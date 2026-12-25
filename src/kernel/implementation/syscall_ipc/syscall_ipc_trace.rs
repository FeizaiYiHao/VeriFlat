use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_dispatch::endpoint_queue_member_implies_thread_waiting_on_endpoint;
pub(super) use super::syscall_ipc_pages_trace::*;
verus! {
/// The entry rejection on the user projection of `krnl` is `ret` when `ret` follows the same checks on `krnl`.
pub(super) proof fn ipc_entry_result_from_k(krnl: &KernelK, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, blocking: bool, ret: Option<RetValueType>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(cpu.view().view().current_thrd->Some_0);
            let edp_ptr = thread.view().edp_descriptors.view()[edp_idx as int];
            let queue = krnl.edp_mp.spec_index(edp_ptr->Some_0).view().queue.view();
            let same_direction = (krnl.edp_mp.spec_index(edp_ptr->Some_0).view().queue_state is SEND) == waiting_state.is_endpoint_send_waiting();
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret == Some(RetValueType::CpuIdle) }
            else if !krnl.thrd_mp.dom().contains(cpu.view().view().current_thrd->Some_0) { false }
            else if thread.being_killed() { ret == Some(RetValueType::ErrorThreadKilled) }
            else if waiting_state is RECEIVING_CALL && thread.view().caller is Some { ret == Some(RetValueType::ErrorReplyOutOfPhase) }
            else if edp_ptr is None { ret == Some(RetValueType::ErrorInvalidEndpoint) }
            else if !krnl.edp_mp.dom().contains(edp_ptr->Some_0) { false }
            else if queue.len() == 0 || same_direction {
                ret == if blocking { Some(RetValueType::CpuIdle) } else if queue.len() == 0 { Some(RetValueType::ErrorIpcNoPeer) } else { Some(RetValueType::ErrorIpcSameDirection) }
            } else { ret == if krnl.thrd_mp.spec_index(queue[0]).being_killed() { Some(RetValueType::ErrorIpcPeerKilled) } else { None } }
        }),
    ensures ipc_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state, blocking) == ret,
{
    reveal(ipc_entry_result); kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0;
    let edp_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[edp_idx as int];
    let queue = krnl.edp_mp.spec_index(edp_ptr->Some_0).view().queue.view();
    if krnl.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(krnl, thrd_ptr); }
    if edp_ptr is Some && krnl.edp_mp.dom().contains(edp_ptr->Some_0) {
        kernel_endpoint_projection_at(krnl, edp_ptr->Some_0);
        if queue.len() > 0 { endpoint_queue_member_implies_thread_waiting_on_endpoint(krnl, edp_ptr->Some_0, queue[0]); kernel_thread_projection_at(krnl, queue[0]); }
    }
}

/// The rendezvous result on the user projection of `krnl` is `ret` when the queue head `peer_ptr` meets the running `thrd_ptr` as `ret` records.
pub(super) proof fn ipc_rendezvous_result_from_k(
    krnl: &KernelK, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, thrd_ptr: RwLockThreadPtr,
    edp_ptr: RwLockEndpointPtr, peer_ptr: RwLockThreadPtr, ret: RetValueType,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(peer_ptr),
        krnl.edp_mp.dom().contains(edp_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
        krnl.edp_mp.spec_index(edp_ptr).view().queue.view()[0] == peer_ptr,
        ({
            let peer = krnl.thrd_mp.spec_index(peer_ptr).view();
            let sends = waiting_state.is_endpoint_send_waiting();
            let sent = if sends { payload } else { peer.ipc_payload };
            let received = if sends { peer.ipc_payload } else { payload };
            if waiting_state is CALLING || waiting_state is RECEIVING_CALL {
                ret == if (if sends { peer.state is RECEIVING_CALL } else { peer.state is CALLING }) { RetValueType::ErrorCallAcrossContainers } else { RetValueType::ErrorIpcTypeMismatch }
            } else if peer.state != (if sends { ThreadState::RECEIVING } else { ThreadState::SENDING }) { ret is ErrorIpcTypeMismatch }
            else {
                match (sent, received) {
                    (IpcPayload::Empty, IpcPayload::Empty) => ret is Success,
                    (IpcPayload::Cpu { cpu_id: transfer_cpu_id }, IpcPayload::ReceiveCpu) => {
                        let sender = krnl.thrd_mp.spec_index(if sends { thrd_ptr } else { peer_ptr }).view();
                        let cpu = krnl.cpu_arr.spec_index(transfer_cpu_id).value.view().view();
                        ret == if sender.owning_ctn == krnl.thrd_mp.spec_index(if sends { peer_ptr } else { thrd_ptr }).view().owning_ctn { RetValueType::ErrorIpcSameContainer }
                            else if !index_valid(NUM_CPUS, transfer_cpu_id) || cpu.owning_ctn != sender.owning_ctn { RetValueType::ErrorIpcCpuOwnerMismatch }
                            else if !(cpu.state is Off) { RetValueType::ErrorIpcCpuNotOff }
                            else if sends { RetValueType::Success } else { RetValueType::SuccessUsize { value: transfer_cpu_id } }
                    },
                    (IpcPayload::Endpoint { edp_idx: source }, IpcPayload::Endpoint { edp_idx: target }) => ret == if krnl.thrd_mp.spec_index(if sends { thrd_ptr } else { peer_ptr }).view().edp_descriptors.view()[source as int] is None {
                        RetValueType::ErrorIpcEndpointSourceInvalid
                    } else if krnl.thrd_mp.spec_index(if sends { peer_ptr } else { thrd_ptr }).view().edp_descriptors.view()[target as int] is Some {
                        RetValueType::ErrorIpcEndpointTargetInUse
                    } else { RetValueType::Success },
                    (IpcPayload::Pages { va_range: source }, IpcPayload::Pages { va_range: target }) => ret == if source.len != target.len { RetValueType::ErrorIpcTypeMismatch }
                        else if krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == krnl.thrd_mp.spec_index(peer_ptr).view().owning_prc { RetValueType::ErrorIpcSameProcess }
                        else { RetValueType::Success },
                    (IpcPayload::Pci { bus: sent_bus, dev: sent_dev, fun: sent_fun }, IpcPayload::Pci { bus: received_bus, dev: received_dev, fun: received_fun }) => {
                        let sender_proc = krnl.thrd_mp.spec_index(if sends { thrd_ptr } else { peer_ptr }).view().owning_prc;
                        let receiver_proc = krnl.thrd_mp.spec_index(if sends { peer_ptr } else { thrd_ptr }).view().owning_prc;
                        let sender_counts = krnl.pt_mp.spec_index(krnl.prc_mp.spec_index(sender_proc).view().pt_ptr).view().higher.pci.mapping_counts();
                        let receiver_counts = krnl.pt_mp.spec_index(krnl.prc_mp.spec_index(receiver_proc).view().pt_ptr).view().higher.pci.mapping_counts();
                        let bdf = (sent_bus as usize, sent_dev as usize, sent_fun as usize);
                        &&& ret == if sent_bus != received_bus || sent_dev != received_dev || sent_fun != received_fun { RetValueType::ErrorIpcTypeMismatch }
                            else if krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == krnl.thrd_mp.spec_index(peer_ptr).view().owning_prc { RetValueType::ErrorIpcSameProcess }
                            else if !sender_counts.dom().contains(bdf) { RetValueType::ErrorIpcPciOwnerMismatch }
                            else if sender_counts[bdf] != 0 { RetValueType::ErrorIpcPciBarMapped }
                            else if receiver_counts.dom().len() >= PCI_FUNCTIONS_PER_PROCESS { RetValueType::ErrorIpcPciReceiverFull }
                            else { RetValueType::Success }
                        &&& !(ret is ErrorIpcTypeMismatch || ret is ErrorIpcSameProcess) ==> {
                            &&& krnl.prc_mp.dom().contains(sender_proc)
                            &&& krnl.prc_mp.dom().contains(receiver_proc)
                            &&& !krnl.prc_mp.spec_index(sender_proc).view().zombie
                            &&& !krnl.prc_mp.spec_index(receiver_proc).view().zombie
                            &&& krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(sender_proc).view().pt_ptr)
                            &&& krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(receiver_proc).view().pt_ptr)
                        }
                    },
                    _ => ret is ErrorIpcTypeMismatch,
                }
            }
        }),
    ensures
        ipc_rendezvous_result(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state, payload) == ret,
        ipc_cpu_transfer(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, payload, ret) == if payload is Cpu && ret is Success { Some((payload->Cpu_cpu_id, peer_ptr)) }
            else if payload is ReceiveCpu && ret is SuccessUsize { Some((ret->SuccessUsize_value, thrd_ptr)) } else { None },
        ipc_pci_transfer(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state, payload, ret) == if payload is Pci && ret is Success {
            let sends = waiting_state is SENDING;
            Some(((payload->Pci_bus as usize, payload->Pci_dev as usize, payload->Pci_fun as usize), krnl.thrd_mp.spec_index(if sends { thrd_ptr } else { peer_ptr }).view().owning_prc,
                krnl.thrd_mp.spec_index(if sends { peer_ptr } else { thrd_ptr }).view().owning_prc))
        } else { None },
{
    kernel_cpu_projection_at(krnl, cpu_id); kernel_thread_projection_at(krnl, thrd_ptr); kernel_thread_projection_at(krnl, peer_ptr); kernel_endpoint_queue_projection_at(krnl, edp_ptr);
    let sent = if waiting_state.is_endpoint_send_waiting() { payload } else { krnl.thrd_mp.spec_index(peer_ptr).view().ipc_payload };
    let sender_proc = krnl.thrd_mp.spec_index(if waiting_state.is_endpoint_send_waiting() { thrd_ptr } else { peer_ptr }).view().owning_prc;
    if sent is Cpu && index_valid(NUM_CPUS, sent->Cpu_cpu_id) { kernel_cpu_projection_at(krnl, sent->Cpu_cpu_id); }
    let receiver_proc = krnl.thrd_mp.spec_index(if waiting_state.is_endpoint_send_waiting() { peer_ptr } else { thrd_ptr }).view().owning_prc;
    if krnl.prc_mp.dom().contains(sender_proc) { kernel_process_projection_at(krnl, sender_proc); }
    if krnl.prc_mp.dom().contains(receiver_proc) { kernel_process_projection_at(krnl, receiver_proc); }
}

/// The block wrapper's user-view facts are exactly the block step on `pre`/`post`.
pub(super) proof fn ipc_block_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool)
    requires
        kernel_u_ipc_block_changed(pre, post, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let endpoint = pre.edp_mp.spec_index(edp_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& cpu.current_prc == Some(thread.owning_prc)
            &&& pre.prc_mp.dom().contains(thread.owning_prc)
            &&& pre.ctn_mp.dom().contains(thread.owning_ctn)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& edp_idx_valid(edp_idx)
            &&& thread.edp_descriptors[edp_idx as int] == Some(edp_ptr)
            &&& pre.edp_mp.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& !endpoint.queue.contains(thrd_ptr)
            &&& waiting_state.is_endpoint_waiting()
            &&& endpoint.queue.len() == 0 || (endpoint.queue_state is SEND) == waiting_state.is_endpoint_send_waiting()
        },
    ensures
        ipc_block_step_pre(pre, cpu_id, edp_idx, waiting_state),
        ipc_block_step(pre, post, cpu_id, edp_idx, waiting_state, payload, flushed_default_pcid),
{ reveal(ipc_block_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_block_step); }

/// The rendezvous wrapper's user-view facts are exactly the rendezvous step on `pre`/`post`.
pub(super) proof fn ipc_rendezvous_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType, cpu_transfer: Option<(CpuId, RwLockThreadPtr)>,
    pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, payload: IpcPayload, cpu_sets_locked: bool, pagetables_locked: bool, pre_k: KernelK,
)
    requires
        pre == kernel_k_to_kernel_u(pre_k),
        !pre_k.cpu_arr.spec_index(cpu_id).value.being_killed(),
        kernel_u_ipc_rendezvous_changed(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        {
            let result = ipc_rendezvous_result(pre, cpu_id, edp_idx, waiting_state, payload);
            &&& peer_result == ipc_peer_result(payload, result, pre_k.thrd_mp.spec_index(peer_thrd_ptr).view().state)
            &&& cpu_transfer == ipc_cpu_transfer(pre, cpu_id, edp_idx, payload, result)
            &&& pci_transfer == ipc_pci_transfer(pre, cpu_id, edp_idx, waiting_state, payload, result)
            &&& (payload is Cpu || payload is ReceiveCpu) && !(result is ErrorIpcTypeMismatch) && !(result is ErrorIpcSameContainer) ==> cpu_sets_locked
            &&& payload is Pci && (result is Success || result is ErrorIpcPciOwnerMismatch || result is ErrorIpcPciBarMapped || result is ErrorIpcPciReceiverFull) ==> pagetables_locked
        },
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let caller = pre.thrd_mp.spec_index(caller_thrd_ptr);
            let peer = pre.thrd_mp.spec_index(peer_thrd_ptr);
            let endpoint = pre.edp_mp.spec_index(edp_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_thrd == Some(caller_thrd_ptr)
            &&& cpu.current_prc == Some(caller.owning_prc)
            &&& pre.prc_mp.dom().contains(caller.owning_prc)
            &&& pre.thrd_mp.dom().contains(caller_thrd_ptr)
            &&& caller.lock_state is Unlocked
            &&& caller.syscall_progress is None
            &&& !caller.being_killed
            &&& caller.state == (ThreadState::RUNNING { cpu_id })
            &&& edp_idx_valid(edp_idx)
            &&& caller.edp_descriptors[edp_idx as int] == Some(edp_ptr)
            &&& pre.edp_mp.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& !endpoint.queue.contains(caller_thrd_ptr)
            &&& waiting_state.is_endpoint_waiting()
            &&& endpoint.queue.len() > 0
            &&& endpoint.queue[0] == peer_thrd_ptr
            &&& (endpoint.queue_state is SEND) != waiting_state.is_endpoint_send_waiting()
            &&& pre.thrd_mp.dom().contains(peer_thrd_ptr)
            &&& peer.lock_state is Unlocked
            &&& peer_thrd_ptr != caller_thrd_ptr
            &&& !peer.being_killed
            &&& peer.state.is_endpoint_waiting()
            &&& peer.blocking_edp_ptr == Some(edp_ptr)
            &&& pre.ctn_mp.dom().contains(peer.owning_ctn)
            &&& pre.ctn_mp.dom().contains(caller.owning_ctn)
            &&& cpu_sets_locked ==> pre.ctn_mp[caller.owning_ctn].cpu_set_lock is Unlocked && pre.ctn_mp[peer.owning_ctn].cpu_set_lock is Unlocked
            &&& cpu_transfer matches Some((transfer_cpu_id, _)) ==> pre.cpu_arr[transfer_cpu_id as int].lock_state is Unlocked
            &&& pci_transfer matches Some((bdf, sender, _)) ==> pre.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && pre.prc_mp[sender].it is Some
                ==> pre.prc_mp[sender].it->Some_0.lock_state is Unlocked
            &&& pagetables_locked ==> pre.prc_mp[caller.owning_prc].pt->Some_0.lock_state is Unlocked && pre.prc_mp[peer.owning_prc].pt->Some_0.lock_state is Unlocked
        },
    ensures
        ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, waiting_state, payload),
        ipc_rendezvous_step(pre, post, cpu_id, edp_idx, waiting_state, payload),
{
    kernel_cpu_projection_at(&pre_k, cpu_id); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_rendezvous_step);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&pre_k); kernel_thread_projection_at(&pre_k, peer_thrd_ptr);
}

/// The unlocked rendezvous context on `krnl` whose queue head carries an Endpoint payload gives the transit pre and the user-view context of the
/// transit step.
pub(super) proof fn ipc_endpoint_transit_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, channel_ptr: RwLockEndpointPtr, peer_ptr: RwLockThreadPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, source_index: EndpointIdx, target_index: EndpointIdx,
)
    requires
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let caller = krnl.thrd_mp.spec_index(thrd_ptr);
            let peer = krnl.thrd_mp.spec_index(peer_ptr);
            let channel = krnl.edp_mp.spec_index(channel_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.locking_thread() is None
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().current_prc == Some(prc_ptr)
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& caller.locking_thread() is None
            &&& caller.view().syscall_progress.view() is None
            &&& !caller.being_killed()
            &&& caller.view().state == (ThreadState::RUNNING { cpu_id })
            &&& caller.view().owning_prc == prc_ptr
            &&& krnl.ctn_mp.dom().contains(caller.view().owning_ctn)
            &&& edp_idx_valid(edp_idx)
            &&& caller.view().edp_descriptors.view()[edp_idx as int] == Some(channel_ptr)
            &&& krnl.edp_mp.dom().contains(channel_ptr)
            &&& channel.locking_thread() is None
            &&& !channel.view().queue.view().contains(thrd_ptr)
            &&& waiting_state is SENDING || waiting_state is RECEIVING
            &&& channel.view().queue.view().len() > 0
            &&& channel.view().queue.view()[0] == peer_ptr
            &&& (channel.view().queue_state is SEND) != (waiting_state is SENDING)
            &&& krnl.thrd_mp.dom().contains(peer_ptr)
            &&& peer.locking_thread() is None
            &&& peer_ptr != thrd_ptr
            &&& !peer.being_killed()
            &&& peer.view().state == (if waiting_state is SENDING { ThreadState::RECEIVING } else { ThreadState::SENDING })
            &&& peer.view().blocking_edp_ptr == Some(channel_ptr)
            &&& krnl.ctn_mp.dom().contains(peer.view().owning_ctn)
            &&& edp_idx_valid(source_index)
            &&& edp_idx_valid(target_index)
            &&& peer.view().ipc_payload == (IpcPayload::Endpoint { edp_idx: if waiting_state is SENDING { target_index } else { source_index } })
            &&& krnl.thrd_mp.spec_index(if waiting_state is SENDING { thrd_ptr } else { peer_ptr }).view().edp_descriptors.view()[source_index as int] is Some
            &&& krnl.thrd_mp.spec_index(if waiting_state is SENDING { peer_ptr } else { thrd_ptr }).view().edp_descriptors.view()[target_index as int] is None
        }),
    ensures
        ipc_endpoint_transit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, waiting_state, if waiting_state is SENDING { source_index } else { target_index }),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        kernel_k_to_kernel_u(*krnl).cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        kernel_k_to_kernel_u(*krnl).thrd_mp[thrd_ptr].edp_descriptors[edp_idx as int] == Some(channel_ptr),
        kernel_k_to_kernel_u(*krnl).edp_mp[channel_ptr].queue[0] == peer_ptr,
{
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, Some(channel_ptr)); kernel_thread_projection_at(krnl, peer_ptr);
    ipc_endpoint_transit_step_pre_from_u(kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, thrd_ptr, channel_ptr, peer_ptr, edp_idx, waiting_state, source_index, target_index);
}

/// The cpu, the running thread recording an endpoint transfer, and its peer write-held on `krnl` with the payload endpoint unlocked give the exit pre
/// and the user-view context of the exit step.
pub(super) proof fn ipc_endpoint_exit_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, peer_ptr: RwLockThreadPtr, payload_ptr: RwLockEndpointPtr,
    receiver: RwLockThreadPtr, source_index: EndpointIdx, target_index: EndpointIdx, result: RetValueType, wake_cpu_id: CpuId,
)
    requires
        receiver == thrd_ptr || receiver == peer_ptr,
        thrd_ptr != peer_ptr,
        edp_idx_valid(source_index),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let peer = krnl.thrd_mp.spec_index(peer_ptr);
            let owner = krnl.edp_mp.spec_index(payload_ptr).view().owning_ctn;
            let container = krnl.thrd_mp.spec_index(receiver).view().owning_ctn;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.locking_thread() is Write
            &&& cpu.locking_thread()->Write_thrd_id == cpu_id
            &&& cpu.view().view().current_prc == Some(prc_ptr)
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is Write
            &&& thread.view().syscall_progress.view() == Some(SyscallProgress::IpcEndpoint {
                peer: peer_ptr, caller_sends: receiver == peer_ptr, payload_edp_idx: if receiver == peer_ptr { source_index } else { target_index },
            })
            &&& krnl.thrd_mp.dom().contains(peer_ptr)
            &&& peer.locking_thread() is Write
            &&& peer.view().state is IPC_TRANSIT
            &&& peer.view().state->IPC_TRANSIT_partner == thrd_ptr
            &&& peer.view().ipc_payload == (IpcPayload::Endpoint { edp_idx: if receiver == peer_ptr { target_index } else { source_index } })
            &&& krnl.ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& krnl.ctn_mp.dom().contains(peer.view().owning_ctn)
            &&& krnl.thrd_mp.spec_index(if receiver == peer_ptr { thrd_ptr } else { peer_ptr }).view().edp_descriptors.view()[source_index as int] == Some(payload_ptr)
            &&& krnl.edp_mp.dom().contains(payload_ptr)
            &&& krnl.edp_mp.spec_index(payload_ptr).locking_thread() is None
            &&& result == if owner == container || krnl.ctn_mp.spec_index(container).view().uppertree_seq.view().contains(owner) { RetValueType::Success } else { RetValueType::ErrorIpcEndpointOwnerMismatch }
            &&& wake_cpu_id == if peer.view().owning_ctn == thread.view().owning_ctn { cpu_id } else { peer.view().last_cpu }
        }),
    ensures
        ipc_endpoint_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr)
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.cpu_arr[cpu_id as int].state == krnl.cpu_arr.spec_index(cpu_id).view().view().view().state
            &&& pre.thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::IpcEndpoint {
                peer: peer_ptr, caller_sends: receiver == peer_ptr, payload_edp_idx: if receiver == peer_ptr { source_index } else { target_index },
            })
            &&& pre.thrd_mp[peer_ptr].ipc_payload == (IpcPayload::Endpoint { edp_idx: if receiver == peer_ptr { target_index } else { source_index } })
            &&& pre.thrd_mp[if receiver == peer_ptr { thrd_ptr } else { peer_ptr }].edp_descriptors[source_index as int] == Some(payload_ptr)
            &&& result == ipc_endpoint_finish_result(pre, cpu_id)
            &&& wake_cpu_id == if pre.thrd_mp[peer_ptr].owning_ctn == pre.thrd_mp[thrd_ptr].owning_ctn { cpu_id } else { pre.thrd_mp[peer_ptr].last_cpu }
        }),
{
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, Some(payload_ptr)); kernel_thread_projection_at(krnl, peer_ptr);
    kernel_container_ancestry_projection_at(krnl, krnl.thrd_mp.spec_index(receiver).view().owning_ctn);
    ipc_endpoint_exit_step_pre_from_u(kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, thrd_ptr, peer_ptr, payload_ptr, receiver, source_index, target_index);
}

/// The unlocked rendezvous context on `pre` whose queue head carries an Endpoint payload is the transit pre.
pub(super) proof fn ipc_endpoint_transit_step_pre_from_u(
    pre: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, channel_ptr: RwLockEndpointPtr, peer_ptr: RwLockThreadPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, source_index: EndpointIdx, target_index: EndpointIdx,
)
    requires
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let caller = pre.thrd_mp.spec_index(thrd_ptr);
            let peer = pre.thrd_mp.spec_index(peer_ptr);
            let channel = pre.edp_mp.spec_index(channel_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& caller.lock_state is Unlocked
            &&& caller.syscall_progress is None
            &&& !caller.being_killed
            &&& caller.state == (ThreadState::RUNNING { cpu_id })
            &&& caller.owning_prc == prc_ptr
            &&& pre.ctn_mp.dom().contains(caller.owning_ctn)
            &&& edp_idx_valid(edp_idx)
            &&& caller.edp_descriptors[edp_idx as int] == Some(channel_ptr)
            &&& pre.edp_mp.dom().contains(channel_ptr)
            &&& channel.lock_state is Unlocked
            &&& !channel.queue.contains(thrd_ptr)
            &&& waiting_state is SENDING || waiting_state is RECEIVING
            &&& channel.queue.len() > 0
            &&& channel.queue[0] == peer_ptr
            &&& (channel.queue_state is SEND) != (waiting_state is SENDING)
            &&& pre.thrd_mp.dom().contains(peer_ptr)
            &&& peer.lock_state is Unlocked
            &&& peer_ptr != thrd_ptr
            &&& !peer.being_killed
            &&& peer.state == (if waiting_state is SENDING { ThreadState::RECEIVING } else { ThreadState::SENDING })
            &&& peer.blocking_edp_ptr == Some(channel_ptr)
            &&& pre.ctn_mp.dom().contains(peer.owning_ctn)
            &&& edp_idx_valid(source_index)
            &&& edp_idx_valid(target_index)
            &&& peer.ipc_payload == (IpcPayload::Endpoint { edp_idx: if waiting_state is SENDING { target_index } else { source_index } })
            &&& pre.thrd_mp.spec_index(if waiting_state is SENDING { thrd_ptr } else { peer_ptr }).edp_descriptors[source_index as int] is Some
            &&& pre.thrd_mp.spec_index(if waiting_state is SENDING { peer_ptr } else { thrd_ptr }).edp_descriptors[target_index as int] is None
        },
    ensures
        ipc_endpoint_transit_step_pre(pre, cpu_id, edp_idx, waiting_state, if waiting_state is SENDING { source_index } else { target_index }),
{ reveal(ipc_endpoint_transit_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); }

/// Dequeuing the peer into transit under the caller's locks is the transit step on `pre`/`post`.
pub(super) proof fn ipc_endpoint_transit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, channel_ptr: RwLockEndpointPtr,
    peer_ptr: RwLockThreadPtr, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx,
)
    requires
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].edp_descriptors[edp_idx as int] == Some(channel_ptr),
        pre.edp_mp[channel_ptr].queue[0] == peer_ptr,
        post == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id },
                syscall_progress: Some(SyscallProgress::IpcEndpoint { peer: peer_ptr, caller_sends: waiting_state is SENDING, payload_edp_idx }),
                ..pre.thrd_mp[thrd_ptr]
            }).insert(peer_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_edp_ptr: None,
                state: ThreadState::IPC_TRANSIT { partner: thrd_ptr, wait: if pre.thrd_mp[peer_ptr].state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..pre.thrd_mp[peer_ptr] }),
            edp_mp: pre.edp_mp.insert(channel_ptr, EndpointU { queue: pre.edp_mp[channel_ptr].queue.skip(1), ..pre.edp_mp[channel_ptr] }),
            ..pre
        }),
    ensures
        ipc_endpoint_transit_step(pre, post, cpu_id, edp_idx, waiting_state, payload_edp_idx),
{ reveal(ipc_endpoint_transit_step); }

/// The write-held transfer context on `pre` with the payload endpoint unlocked is the exit pre.
pub(super) proof fn ipc_endpoint_exit_step_pre_from_u(pre: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, peer_ptr: RwLockThreadPtr, payload_ptr: RwLockEndpointPtr, receiver: RwLockThreadPtr, source_index: EndpointIdx, target_index: EndpointIdx)
    requires
        receiver == thrd_ptr || receiver == peer_ptr,
        thrd_ptr != peer_ptr,
        edp_idx_valid(source_index),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp[thrd_ptr];
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is WriteLocked
            &&& thread.syscall_progress == Some(SyscallProgress::IpcEndpoint { peer: peer_ptr, caller_sends: receiver == peer_ptr, payload_edp_idx: if receiver == peer_ptr { source_index } else { target_index } })
            &&& pre.thrd_mp.dom().contains(peer_ptr)
            &&& pre.thrd_mp[peer_ptr].lock_state is WriteLocked
            &&& pre.thrd_mp[peer_ptr].state is IPC_TRANSIT
            &&& pre.thrd_mp[peer_ptr].state->IPC_TRANSIT_partner == thrd_ptr
            &&& pre.thrd_mp[peer_ptr].ipc_payload == (IpcPayload::Endpoint { edp_idx: if receiver == peer_ptr { target_index } else { source_index } })
            &&& pre.ctn_mp.dom().contains(thread.owning_ctn)
            &&& pre.ctn_mp.dom().contains(pre.thrd_mp[peer_ptr].owning_ctn)
            &&& pre.thrd_mp[if receiver == peer_ptr { thrd_ptr } else { peer_ptr }].edp_descriptors[source_index as int] == Some(payload_ptr)
            &&& pre.edp_mp.dom().contains(payload_ptr)
            &&& pre.edp_mp[payload_ptr].lock_state is Unlocked
        },
    ensures
        ipc_endpoint_exit_step_pre(pre, cpu_id),
{ reveal(ipc_endpoint_exit_step_pre); }

/// Scheduling the transit peer with `result` while releasing the transfer context is the exit step on `pre`/`post`.
pub(super) proof fn ipc_endpoint_exit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, peer_ptr: RwLockThreadPtr,
    payload_ptr: RwLockEndpointPtr, receiver: RwLockThreadPtr, source_index: EndpointIdx, target_index: EndpointIdx, result: RetValueType,
    descriptor: Option<(RwLockThreadPtr, EndpointIdx)>, wake_cpu_id: CpuId,
)
    requires
        wake_cpu_id == if pre.thrd_mp[peer_ptr].owning_ctn == pre.thrd_mp[thrd_ptr].owning_ctn { cpu_id } else { pre.thrd_mp[peer_ptr].last_cpu },
        receiver == thrd_ptr || receiver == peer_ptr,
        thrd_ptr != peer_ptr,
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp[thrd_ptr].syscall_progress == Some(SyscallProgress::IpcEndpoint { peer: peer_ptr, caller_sends: receiver == peer_ptr, payload_edp_idx: if receiver == peer_ptr { source_index } else { target_index } }),
        pre.thrd_mp[peer_ptr].ipc_payload == (IpcPayload::Endpoint { edp_idx: if receiver == peer_ptr { target_index } else { source_index } }),
        pre.thrd_mp[if receiver == peer_ptr { thrd_ptr } else { peer_ptr }].edp_descriptors[source_index as int] == Some(payload_ptr),
        ipc_endpoint_exit_step_pre(pre, cpu_id),
        result == ipc_endpoint_finish_result(pre, cpu_id),
        descriptor == (if result is Success { Some((receiver, target_index)) } else { None }),
        {
            let threads = match descriptor {
                Some((r, index)) => pre.thrd_mp.insert(r, ThreadU { edp_descriptors: pre.thrd_mp[r].edp_descriptors.update(index as int, Some(payload_ptr)), ..pre.thrd_mp[r] }),
                None => pre.thrd_mp,
            };
            let container = pre.thrd_mp[peer_ptr].owning_ctn;
            post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(pre.cpu_arr[cpu_id as int].state), ..pre.cpu_arr[cpu_id as int] }),
                ctn_mp: pre.ctn_mp.insert(container, ContainerU {
                    run_queues: pre.ctn_mp[container].run_queues.update(wake_cpu_id as int, pre.ctn_mp[container].run_queues[wake_cpu_id as int].push(peer_ptr)), ..pre.ctn_mp[container]
                }),
                thrd_mp: threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..threads[thrd_ptr] }).insert(peer_ptr, ThreadU {
                    lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(result), ..threads[peer_ptr]
                }),
                edp_mp: pre.edp_mp.insert(payload_ptr, EndpointU { lock_state: LockStateU::Unlocked, queue: pre.edp_mp[payload_ptr].queue,
                    owning_thrds: if descriptor is Some { pre.edp_mp[payload_ptr].owning_thrds.insert(descriptor->Some_0) } else { pre.edp_mp[payload_ptr].owning_thrds },
                    ..pre.edp_mp[payload_ptr]
                }),
                ..pre
            })
        },
    ensures
        ipc_endpoint_exit_step(pre, post, cpu_id),
{ reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); }

/// The one block step pushed since `before` is the complete blocking trace.
pub(super) proof fn ipc_ordinary_trace_block_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ipc_block_step_pre(pre, cpu_id, edp_idx, waiting_state),
        !pre.cpu_arr[cpu_id as int].being_killed,
        ipc_block_step(pre, post, cpu_id, edp_idx, waiting_state, payload, flushed_default_pcid),
    ensures
        ipc_ordinary_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, waiting_state,
            payload, flushed_default_pcid, RetValueType::CpuIdle),
{ reveal(ipc_ordinary_syscall_trace); reveal(ipc_block_step_pre); reveal(ipc_endpoint_at_entry); }

/// A blocking trace since `before` is the payload's syscall trace.
pub(super) proof fn ipc_syscall_trace_from_block(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool)
    requires
        payload is Pages ==> payload->Pages_va_range.wf() && payload->Pages_va_range.len > 0,
        ipc_ordinary_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, waiting_state,
            payload, flushed_default_pcid, RetValueType::CpuIdle),
    ensures
        payload is Pages ==> ipc_pages_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Pages_va_range, flushed_default_pcid, RetValueType::CpuIdle),
        payload is Endpoint ==> ipc_endpoint_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Endpoint_edp_idx, flushed_default_pcid, RetValueType::CpuIdle),
{ reveal(ipc_pages_syscall_trace); reveal(ipc_endpoint_syscall_trace); }

/// The rendezvous outcome since `before`, per payload kind, is the payload's syscall trace.
pub(super) proof fn ipc_syscall_trace_from_rendezvous(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, ret: RetValueType)
    requires
        !(ret is CpuIdle),
        payload is Pages ==> ipc_pages_rendezvous_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Pages_va_range, ret),
        payload is Endpoint ==> ipc_endpoint_rendezvous_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Endpoint_edp_idx, ret),
        (payload is Empty || payload is Usize || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> if ipc_ret_from_rendezvous_step(ret) {
            &&& steps.view() == before.push(KernelStep { old_u: pre, new_u: post })
            &&& ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, waiting_state, payload)
            &&& ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, waiting_state, payload)
            &&& ipc_rendezvous_step(pre, post, cpu_id, edp_idx, waiting_state, payload)
        } else {
            &&& steps.view() == before
            &&& post == pre
        },
    ensures
        payload is Pages ==> ipc_pages_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Pages_va_range, flushed_default_pcid, ret),
        payload is Endpoint ==> ipc_endpoint_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Endpoint_edp_idx, flushed_default_pcid, ret),
        (payload is Empty || payload is Usize || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> ipc_ordinary_syscall_trace(
            steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, waiting_state, payload, flushed_default_pcid, ret),
{ reveal(ipc_pages_syscall_trace); reveal(ipc_endpoint_syscall_trace); reveal(ipc_ordinary_syscall_trace); }

/// A call rejected before any visible change records no step for any payload kind.
pub(super) proof fn ipc_syscall_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, ret: RetValueType)
    requires
        trace.len() == 0,
        ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcNoPeer || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorReplyOutOfPhase
            || (ret is CpuIdle && ipc_entry_result(pre, cpu_id, edp_idx, waiting_state, false) == Some(RetValueType::CpuIdle)),
        ret is CpuIdle && payload is Pages ==> payload->Pages_va_range.wf() && payload->Pages_va_range.len > 0,
    ensures
        payload is Pages ==> ipc_pages_syscall_trace(trace, pre, pre, cpu_id, edp_idx, waiting_state, payload->Pages_va_range, flushed_default_pcid, ret),
        payload is Endpoint ==> ipc_endpoint_syscall_trace(trace, pre, pre, cpu_id, edp_idx, waiting_state, payload->Endpoint_edp_idx, flushed_default_pcid, ret),
        (payload is Empty || payload is Usize || payload is Cpu || payload is ReceiveCpu || payload is Pci) ==> ipc_ordinary_syscall_trace(trace, pre, pre, cpu_id, edp_idx, waiting_state, payload, flushed_default_pcid, ret),
{ reveal(ipc_entry_result); reveal(ipc_pages_syscall_trace); reveal(ipc_endpoint_syscall_trace); reveal(ipc_ordinary_syscall_trace); reveal(ipc_pages_rendezvous_trace); reveal(ipc_endpoint_rendezvous_trace); }

/// A rendezvous abandoned because the queue head died records no step for the Pages and Endpoint payloads.
pub(super) proof fn ipc_rendezvous_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, ret: RetValueType)
    requires
        trace.len() == 0,
        ret is ErrorIpcPeerKilled,
    ensures
        payload is Pages ==> ipc_pages_rendezvous_trace(trace, pre, pre, cpu_id, edp_idx, waiting_state, payload->Pages_va_range, ret),
        payload is Endpoint ==> ipc_endpoint_rendezvous_trace(trace, pre, pre, cpu_id, edp_idx, waiting_state, payload->Endpoint_edp_idx, ret),
{ reveal(ipc_pages_rendezvous_trace); reveal(ipc_endpoint_rendezvous_trace); }

/// The one rendezvous error step pushed since `before` is the Pages or Endpoint rendezvous trace.
pub(super) proof fn ipc_rendezvous_trace_error_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, ret: RetValueType)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, waiting_state, payload),
        ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, waiting_state, payload),
        ipc_rendezvous_step(pre, post, cpu_id, edp_idx, waiting_state, payload),
        payload is Pages ==> payload->Pages_va_range.wf() && payload->Pages_va_range.len > 0 && (ret is ErrorIpcSameProcess || ret is ErrorIpcTypeMismatch),
        payload is Endpoint ==> ret is ErrorIpcEndpointSourceInvalid || ret is ErrorIpcEndpointTargetInUse || ret is ErrorIpcTypeMismatch,
    ensures
        payload is Pages ==> ipc_pages_rendezvous_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Pages_va_range, ret),
        payload is Endpoint ==> ipc_endpoint_rendezvous_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx,
            waiting_state, payload->Endpoint_edp_idx, ret),
{ reveal(ipc_pages_rendezvous_trace); reveal(ipc_endpoint_rendezvous_trace); }

/// The transit step pushed since `before` is the partial endpoint trace after transit.
pub(super) proof fn ipc_endpoint_trace_transit_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ipc_endpoint_transit_step_pre(pre, cpu_id, edp_idx, waiting_state, payload_edp_idx),
        ipc_endpoint_transit_step(pre, post, cpu_id, edp_idx, waiting_state, payload_edp_idx),
    ensures
        ipc_endpoint_trace_after_transit(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, cpu_id, edp_idx, waiting_state, payload_edp_idx),
{ reveal(ipc_endpoint_trace_after_transit); }

/// The exit step pushed after the partial trace that starts at `start` completes the endpoint rendezvous trace.
pub(super) proof fn ipc_endpoint_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload_edp_idx: EndpointIdx, ret: RetValueType)
    requires
        0 <= start <= before.len(),
        ipc_endpoint_trace_after_transit(before.subrange(start, before.len() as int), pre, cpu_id, edp_idx, waiting_state, payload_edp_idx),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: post }),
        ipc_endpoint_exit_step_pre(finish_pre, cpu_id),
        ipc_endpoint_exit_step(finish_pre, post, cpu_id),
        ret == ipc_endpoint_finish_result(finish_pre, cpu_id),
    ensures
        ipc_endpoint_rendezvous_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, edp_idx, waiting_state, payload_edp_idx, ret),
{ reveal(ipc_endpoint_rendezvous_trace); reveal(ipc_endpoint_trace_after_transit); }
} // verus!
