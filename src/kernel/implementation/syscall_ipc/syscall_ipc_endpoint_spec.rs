use vstd::prelude::*;
use crate::*;

verus! {
/// Writes `payload_edp_ptr` into descriptor `target_edp_idx` of the write-held receiver and records the
/// reference on the write-held endpoint; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_copy_endpoint_reference_eof_transition_framing(
    pre: KernelK, post: KernelK, receiver_thrd_ptr: RwLockThreadPtr, target_edp_idx: EndpointIdx, payload_edp_ptr: RwLockEndpointPtr,
) -> bool {
    let thread_before = pre.thrd_mp.spec_index(receiver_thrd_ptr);
    let thread_after = post.thrd_mp.spec_index(receiver_thrd_ptr);
    let endpoint_before = pre.edp_mp.spec_index(payload_edp_ptr);
    let endpoint_after = post.edp_mp.spec_index(payload_edp_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, receiver_thrd_ptr)
    &&& post.edp_mp.unchanged_except(&pre.edp_mp, payload_edp_ptr)
    &&& thread_after.is_init()
    &&& thread_after.view_rodata() == thread_before.view_rodata()
    &&& thread_after.view_ghost() == thread_before.view_ghost()
    &&& thread_after.locking_thread() == thread_before.locking_thread()
    &&& thread_after.being_killed() == thread_before.being_killed()
    &&& thread_after.killer_info() == thread_before.killer_info()
    &&& thread_after.view() == (Thread { edp_descriptors: thread_after.view().edp_descriptors, ..thread_before.view() })
    &&& thread_after.view().edp_descriptors.wf()
    &&& thread_after.view().edp_descriptors.view() =~= thread_before.view().edp_descriptors.view().update(target_edp_idx as int, Some(payload_edp_ptr))
    &&& endpoint_after.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.killer_info() == endpoint_before.killer_info()
    &&& endpoint_after.view() == (Endpoint { rf_counter: endpoint_after.view().rf_counter, owning_thrds: endpoint_after.view().owning_thrds, ..endpoint_before.view() })
    &&& endpoint_after.view().rf_counter == endpoint_before.view().rf_counter + 1
    &&& endpoint_after.view().owning_thrds.view() =~= endpoint_before.view().owning_thrds.view().insert((receiver_thrd_ptr, target_edp_idx))
}

/// Dequeues the head waiter `peer_thrd_ptr` of the write-held channel endpoint and moves it into transit with the
/// running thread `current_thrd_ptr`; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_begin_transit_eof_transition_framing(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, channel_edp_ptr: RwLockEndpointPtr,
) -> bool {
    let peer_before = pre.thrd_mp.spec_index(peer_thrd_ptr);
    let peer_after = post.thrd_mp.spec_index(peer_thrd_ptr);
    let channel_before = pre.edp_mp.spec_index(channel_edp_ptr);
    let channel_after = post.edp_mp.spec_index(channel_edp_ptr);
    let node = peer_before.view().edp_linkedlist_node.addr();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, peer_thrd_ptr)
    &&& post.thrd_mp.spec_index(current_thrd_ptr) == pre.thrd_mp.spec_index(current_thrd_ptr)
    &&& peer_after.locking_thread() == peer_before.locking_thread()
    &&& peer_after.being_killed() == peer_before.being_killed()
    &&& peer_after.view_ghost() == peer_before.view_ghost()
    &&& peer_after.view().non_ipc_fields_unchanged(&peer_before.view())
    &&& peer_after.view().caller == peer_before.view().caller
    &&& peer_after.view().callee == peer_before.view().callee
    &&& peer_after.view().syscall_progress == peer_before.view().syscall_progress
    &&& peer_after.view().pending_ret == peer_before.view().pending_ret
    &&& peer_after.view().trap_frame == peer_before.view().trap_frame
    &&& peer_after.view().uses_fp == peer_before.view().uses_fp
    &&& peer_after.view().fp_area == peer_before.view().fp_area
    &&& peer_after.view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if peer_before.view().state is SENDING { IpcWait::Send } else { IpcWait::Receive } })
    &&& peer_after.view().blocking_edp_ptr is None
    &&& peer_after.view().blocking_edp_idx is None
    &&& peer_after.view().edp_linkedlist_node.is_init()
    &&& peer_after.view().sched_linkedlist_node == peer_before.view().sched_linkedlist_node
    &&& peer_after.view().ipc_payload == peer_before.view().ipc_payload
    &&& post.edp_mp.unchanged_except(&pre.edp_mp, channel_edp_ptr)
    &&& channel_after.is_init() == channel_before.is_init()
    &&& channel_after.view_rodata() == channel_before.view_rodata()
    &&& channel_after.view_ghost() == channel_before.view_ghost()
    &&& channel_after.locking_thread() == channel_before.locking_thread()
    &&& channel_after.being_killed() == channel_before.being_killed()
    &&& channel_after.view().queue.wf()
    &&& channel_after.view().queue.ctn_depth == channel_before.view().queue.ctn_depth
    &&& channel_after.view().queue.lock_minor() == channel_before.view().queue.lock_minor()
    &&& channel_after.view().queue.length as int == channel_before.view().queue.length as int - 1
    &&& channel_after.view().queue.dom() == channel_before.view().queue.dom().remove(node)
    &&& channel_after.view().rf_counter == channel_before.view().rf_counter
    &&& channel_after.view().owning_thrds == channel_before.view().owning_thrds
    &&& channel_after.view().owning_ctn == channel_before.view().owning_ctn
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
/// Schedules the transit peer on `wake_cpu_id`; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_finish_transit_eof_transition_framing(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, peer_sched_ptr: RwLockSchedulerPtr,
    wake_cpu_id: CpuId, peer_result: RetValueType,
) -> bool {
    let before = pre.thrd_mp.spec_index(peer_thrd_ptr);
    let after = post.thrd_mp.spec_index(peer_thrd_ptr);
    let shards_before = pre.sched_mp.spec_index(peer_sched_ptr);
    let shards_after = post.sched_mp.spec_index(peer_sched_ptr);
    let node = after.view().sched_linkedlist_node.addr();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, peer_thrd_ptr)
    &&& after.locking_thread() == before.locking_thread()
    &&& after.being_killed() == before.being_killed()
    &&& after.view_ghost() == before.view_ghost()
    &&& post.thrd_mp.spec_index(current_thrd_ptr) == pre.thrd_mp.spec_index(current_thrd_ptr)
    &&& after.view().non_ipc_fields_unchanged(&before.view())
    &&& after.view().trap_frame == before.view().trap_frame
    &&& after.view().uses_fp == before.view().uses_fp
    &&& after.view().fp_area == before.view().fp_area
    &&& after.view().caller == before.view().caller
    &&& after.view().callee == before.view().callee
    &&& after.view().state == (ThreadState::SCHEDULED { cpu_id: wake_cpu_id })
    &&& after.view().blocking_edp_ptr is None
    &&& after.view().blocking_edp_idx is None
    &&& after.view().edp_linkedlist_node.is_init()
    &&& !after.view().sched_linkedlist_node.is_init()
    &&& after.view().pending_ret == Some(peer_result)
    &&& after.view().ipc_payload is Empty
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, peer_sched_ptr)
    &&& shards_after.owning_ctn == shards_before.owning_ctn
    &&& shards_after.shards.entries_unchanged_except(&shards_before.shards, wake_cpu_id)
    &&& shards_after.shards.spec_index(wake_cpu_id).view().locking_thread() == shards_before.shards.spec_index(wake_cpu_id).view().locking_thread()
    &&& shards_after.shards.spec_index(wake_cpu_id).view().being_killed() == shards_before.shards.spec_index(wake_cpu_id).view().being_killed()
    &&& shards_after.shard(wake_cpu_id).queue.view() == shards_before.shard(wake_cpu_id).queue.view().push(peer_thrd_ptr)
    &&& shards_after.shard(wake_cpu_id).queue.map() == shards_before.shard(wake_cpu_id).queue.map().insert(node, peer_thrd_ptr)
    &&& shards_after.shard(wake_cpu_id).queue.dom() == shards_before.shard(wake_cpu_id).queue.dom().insert(node)
    &&& shards_after.shard(wake_cpu_id).queue.length == shards_before.shard(wake_cpu_id).queue.length + 1
    &&& !shards_before.shard(wake_cpu_id).queue.dom().contains(node)
    &&& !shards_before.shard(wake_cpu_id).queue.map().dom().contains(node)
    &&& scheduler_shards_of(shards_after) == scheduler_shards_of(shards_before).update(wake_cpu_id as int, scheduler_shards_of(shards_before)[wake_cpu_id as int].push(peer_thrd_ptr))
}
} // verus!
