use vstd::prelude::*;
use crate::*;

verus! {
/// Writes `payload_ep_ptr` into descriptor `target_ep_idx` of the write-held receiver and records the
/// reference on the write-held endpoint; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_copy_endpoint_reference_eof_transition_framing(
    pre: KernelK, post: KernelK, receiver_thrd_ptr: RwLockThreadPtr, target_ep_idx: EndpointIdx, payload_ep_ptr: RwLockEndpointPtr,
) -> bool {
    let thread_before = pre.thrd_mp.spec_index(receiver_thrd_ptr);
    let thread_after = post.thrd_mp.spec_index(receiver_thrd_ptr);
    let endpoint_before = pre.ep_mp.spec_index(payload_ep_ptr);
    let endpoint_after = post.ep_mp.spec_index(payload_ep_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, receiver_thrd_ptr)
    &&& post.ep_mp.unchanged_except(&pre.ep_mp, payload_ep_ptr)
    &&& thread_after.is_init()
    &&& thread_after.view_rodata() == thread_before.view_rodata()
    &&& thread_after.view_ghost() == thread_before.view_ghost()
    &&& thread_after.locking_thread() == thread_before.locking_thread()
    &&& thread_after.being_killed() == thread_before.being_killed()
    &&& thread_after.killer_info() == thread_before.killer_info()
    &&& thread_after.view() == (Thread { endpoint_descriptors: thread_after.view().endpoint_descriptors, ..thread_before.view() })
    &&& thread_after.view().endpoint_descriptors.wf()
    &&& thread_after.view().endpoint_descriptors.view() =~= thread_before.view().endpoint_descriptors.view().update(target_ep_idx as int, Some(payload_ep_ptr))
    &&& endpoint_after.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.killer_info() == endpoint_before.killer_info()
    &&& endpoint_after.view() == (Endpoint { rf_counter: endpoint_after.view().rf_counter, owning_threads: endpoint_after.view().owning_threads, ..endpoint_before.view() })
    &&& endpoint_after.view().rf_counter == endpoint_before.view().rf_counter + 1
    &&& endpoint_after.view().owning_threads.view() =~= endpoint_before.view().owning_threads.view().insert((receiver_thrd_ptr, target_ep_idx))
}

/// Dequeues the head waiter `peer_thrd_ptr` of the write-held channel endpoint and moves it into transit with the
/// running thread `current_thrd_ptr`; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_begin_transit_eof_transition_framing(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, channel_ep_ptr: RwLockEndpointPtr,
) -> bool {
    let peer_before = pre.thrd_mp.spec_index(peer_thrd_ptr);
    let peer_after = post.thrd_mp.spec_index(peer_thrd_ptr);
    let channel_before = pre.ep_mp.spec_index(channel_ep_ptr);
    let channel_after = post.ep_mp.spec_index(channel_ep_ptr);
    let node = peer_before.view().endpoint_linkedlist_node.addr();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, peer_thrd_ptr)
    &&& post.thrd_mp.spec_index(current_thrd_ptr) == pre.thrd_mp.spec_index(current_thrd_ptr)
    &&& peer_after.locking_thread() == peer_before.locking_thread()
    &&& peer_after.being_killed() == peer_before.being_killed()
    &&& peer_after.view_ghost() == peer_before.view_ghost()
    &&& peer_after.view().non_ipc_fields_unchanged(&peer_before.view())
    &&& peer_after.view().caller == peer_before.view().caller
    &&& peer_after.view().callee == peer_before.view().callee
    &&& peer_after.view().syscall_progress == peer_before.view().syscall_progress
    &&& peer_after.view().error_code == peer_before.view().error_code
    &&& peer_after.view().trap_frame == peer_before.view().trap_frame
    &&& peer_after.view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if peer_before.view().state is SENDING { IpcWait::Send } else { IpcWait::Receive } })
    &&& peer_after.view().blocking_endpoint_ptr is None
    &&& peer_after.view().blocking_endpoint_index is None
    &&& peer_after.view().endpoint_linkedlist_node.is_init()
    &&& peer_after.view().scheduler_linkedlist_node == peer_before.view().scheduler_linkedlist_node
    &&& peer_after.view().ipc_payload == peer_before.view().ipc_payload
    &&& post.ep_mp.unchanged_except(&pre.ep_mp, channel_ep_ptr)
    &&& channel_after.is_init() == channel_before.is_init()
    &&& channel_after.view_rodata() == channel_before.view_rodata()
    &&& channel_after.view_ghost() == channel_before.view_ghost()
    &&& channel_after.locking_thread() == channel_before.locking_thread()
    &&& channel_after.being_killed() == channel_before.being_killed()
    &&& channel_after.view().queue.wf()
    &&& channel_after.view().queue.container_depth == channel_before.view().queue.container_depth
    &&& channel_after.view().queue.lock_minor() == channel_before.view().queue.lock_minor()
    &&& channel_after.view().queue.length as int == channel_before.view().queue.length as int - 1
    &&& channel_after.view().queue.dom() == channel_before.view().queue.dom().remove(node)
    &&& channel_after.view().rf_counter == channel_before.view().rf_counter
    &&& channel_after.view().owning_threads == channel_before.view().owning_threads
    &&& channel_after.view().owning_container == channel_before.view().owning_container
    &&& channel_after.view().queue.view() == channel_before.view().queue.view().skip(1)
    &&& channel_after.view().queue.map() == channel_before.view().queue.map().remove(node)
    &&& channel_after.view().queue_state == channel_before.view().queue_state
    &&& channel_before.view().queue.map().dom().contains(node)
    &&& channel_before.view().queue.map().spec_index(node) == peer_thrd_ptr
    &&& !channel_after.view().queue.view().contains(peer_thrd_ptr)
    &&& forall|t_ptr: RwLockThreadPtr| #![trigger channel_before.view().queue.view().contains(t_ptr)] #![trigger channel_after.view().queue.view().contains(t_ptr)]
        channel_before.view().queue.view().contains(t_ptr) && t_ptr != peer_thrd_ptr ==> channel_after.view().queue.view().contains(t_ptr)
    &&& forall|t_ptr: RwLockThreadPtr| #![trigger channel_before.view().queue.view().contains(t_ptr)] #![trigger channel_after.view().queue.view().contains(t_ptr)]
        channel_after.view().queue.view().contains(t_ptr) ==> channel_before.view().queue.view().contains(t_ptr)
}
/// Schedules the transit peer on `wake_cpu`; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_finish_transit_eof_transition_framing(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, peer_sched_ptr: RwLockSchedulerPtr,
    wake_cpu: CpuId, peer_result: RetValueType,
) -> bool {
    let before = pre.thrd_mp.spec_index(peer_thrd_ptr);
    let after = post.thrd_mp.spec_index(peer_thrd_ptr);
    let shards_before = pre.sched_mp.spec_index(peer_sched_ptr);
    let shards_after = post.sched_mp.spec_index(peer_sched_ptr);
    let node = after.view().scheduler_linkedlist_node.addr();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, peer_thrd_ptr)
    &&& after.locking_thread() == before.locking_thread()
    &&& after.being_killed() == before.being_killed()
    &&& after.view_ghost() == before.view_ghost()
    &&& post.thrd_mp.spec_index(current_thrd_ptr) == pre.thrd_mp.spec_index(current_thrd_ptr)
    &&& after.view().non_ipc_fields_unchanged(&before.view())
    &&& after.view().trap_frame == before.view().trap_frame
    &&& after.view().caller == before.view().caller
    &&& after.view().callee == before.view().callee
    &&& after.view().state == (ThreadState::SCHEDULED { cpu_id: wake_cpu })
    &&& after.view().blocking_endpoint_ptr is None
    &&& after.view().blocking_endpoint_index is None
    &&& after.view().endpoint_linkedlist_node.is_init()
    &&& !after.view().scheduler_linkedlist_node.is_init()
    &&& after.view().error_code == Some(peer_result)
    &&& after.view().ipc_payload is Empty
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, peer_sched_ptr)
    &&& shards_after.owning_container == shards_before.owning_container
    &&& shards_after.shards.entries_unchanged_except(&shards_before.shards, wake_cpu)
    &&& shards_after.shards.spec_index(wake_cpu).view().locking_thread() == shards_before.shards.spec_index(wake_cpu).view().locking_thread()
    &&& shards_after.shards.spec_index(wake_cpu).view().being_killed() == shards_before.shards.spec_index(wake_cpu).view().being_killed()
    &&& shards_after.shard(wake_cpu).queue.view() == shards_before.shard(wake_cpu).queue.view().push(peer_thrd_ptr)
    &&& shards_after.shard(wake_cpu).queue.map() == shards_before.shard(wake_cpu).queue.map().insert(node, peer_thrd_ptr)
    &&& shards_after.shard(wake_cpu).queue.dom() == shards_before.shard(wake_cpu).queue.dom().insert(node)
    &&& shards_after.shard(wake_cpu).queue.length == shards_before.shard(wake_cpu).queue.length + 1
    &&& !shards_before.shard(wake_cpu).queue.dom().contains(node)
    &&& !shards_before.shard(wake_cpu).queue.map().dom().contains(node)
    &&& scheduler_shards_of(shards_after) == scheduler_shards_of(shards_before).update(wake_cpu as int, scheduler_shards_of(shards_before)[wake_cpu as int].push(peer_thrd_ptr))
}
/// Complete release of the scheduled peer, current thread, payload endpoint, scheduler shard, and CPU.
#[verifier::opaque]
pub(super) open spec fn ipc_finish_endpoint_transit_release_eof_transition_framing(
    pre: KernelK, post: KernelK, cpu_id: CpuId, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr,
    payload_ep_ptr: RwLockEndpointPtr, peer_sched_ptr: RwLockSchedulerPtr, wake_cpu: CpuId,
) -> bool {
    let before = pre.sched_mp.spec_index(peer_sched_ptr);
    let after = post.sched_mp.spec_index(peer_sched_ptr);
    let old_shard = before.shards.spec_index(wake_cpu).view();
    let new_shard = after.shards.spec_index(wake_cpu).view();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, sched_mp: post.sched_mp, cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..pre })
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t)] #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) && t != current_thrd_ptr && t != peer_thrd_ptr
            ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    &&& post.thrd_mp.spec_index(current_thrd_ptr).locking_thread() == RwLockState::None
    &&& post.thrd_mp.spec_index(peer_thrd_ptr).locking_thread() == RwLockState::None
    &&& post.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
        syscall_progress: Ghost(None), ..pre.thrd_mp.spec_index(current_thrd_ptr).view()
    })
    &&& post.thrd_mp.spec_index(peer_thrd_ptr).view() == pre.thrd_mp.spec_index(peer_thrd_ptr).view()
    &&& post.ep_mp.unchanged_except(&pre.ep_mp, payload_ep_ptr)
    &&& post.ep_mp.spec_index(payload_ep_ptr).locking_thread() == RwLockState::None
    &&& post.ep_mp.spec_index(payload_ep_ptr).view() == pre.ep_mp.spec_index(payload_ep_ptr).view()
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, peer_sched_ptr)
    &&& after.owning_container == before.owning_container
    &&& after.shards.unchanged_except(&before.shards, wake_cpu)
    &&& new_shard.locking_thread() == RwLockState::None
    &&& new_shard.view() == old_shard.view()
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id)
    &&& post.cpu_arr.spec_index(cpu_id).view().locking_thread() == RwLockState::None
    &&& post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view()
    &&& post.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id)
    &&& post.cpu_arr.spec_index(cpu_id).view().view_ghost() is None
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(
        cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).view().view().view().state))
}

} // verus!
