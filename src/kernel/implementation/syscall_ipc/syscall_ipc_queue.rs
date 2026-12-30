// Module group: `syscall_ipc_queue`, `syscall_ipc_queue_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::simple_pptr::*;
use crate::*;

// ---- syscall_ipc_queue.rs ----
verus! {
pub(super) fn ipc_block_thread_on_endpoint(
    thread_map: &mut ThreadLockedMap, Tracked(lctx): Tracked<&LocalContext>, thrd_ptr: RwLockThreadPtr,
    edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, frame: Tracked<TrapFramePerm>,
    thread_lock_perm: Tracked<&LockPerm>, cpu_arr: &CpuLockedArray, cpu_id: CpuId, Tracked(cpu_fp): Tracked<&CpuFpArray>, Tracked(cpu_op): Tracked<&CpuOpArray>,
    cpu_lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>, bool))
    requires
        thread_objects_wf(*old(thread_map)),
        old(thread_map).typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(thread_map).dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.view().state() is WriteLock,
        thread_lock_perm.view().thread_id() == lctx.thread_id(),
        thread_lock_perm.view().token() == old(thread_map).spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(thread_map).spec_index(thrd_ptr).view().state is RUNNING,
        frame.view().addr() == old(thread_map).spec_index(thrd_ptr).view().trap_frame.addr(),
        old(thread_map).spec_index(thrd_ptr).view().syscall_progress.view() is None,
        waiting_state.is_endpoint_waiting(),
        payload.wf(),
        waiting_state is RECEIVING_CALL ==> old(thread_map).spec_index(thrd_ptr).view().caller is None,
        edp_idx_valid(edp_idx),
        old(thread_map).spec_index(thrd_ptr).view().edp_descriptors.wf(),
        old(thread_map).spec_index(thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        cpu_op.view().spec_index(cpu_id as int) is InStep,
        cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_arr.spec_index(cpu_id).view().is_init(),
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == lctx.thread_id(),
        cpu_lock_perm.view().token() == cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(thread_map).spec_index(thrd_ptr).view().uses_fp ==> {
            &&& cpu_arr.spec_index(cpu_id).view().view().view().fp_on
            &&& fp_state_wf(cpu_fp.view().spec_index(cpu_id as int))
            &&& page_ptr_valid(thrd_ptr)
        },
    ensures
        thread_objects_wf(*final(thread_map)),
        final(thread_map).typed_lock_map_aligned(
            lctx.thread_lock_map().insert(thrd_ptr, TypedHeldLock { lock_id: final(thread_map).lock_id_by_key(thrd_ptr), mode: lctx.thread_lock_map().index(thrd_ptr).mode }), lctx.thread_id()),
        lctx.thread_lock_map().index(thrd_ptr).lock_id == old(thread_map).lock_id_by_key(thrd_ptr),
        final(thread_map).unchanged_except(old(thread_map), thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).locking_thread() == old(thread_map).spec_index(thrd_ptr).locking_thread(),
        final(thread_map).spec_index(thrd_ptr).being_killed() == old(thread_map).spec_index(thrd_ptr).being_killed(),
        final(thread_map).spec_index(thrd_ptr).view_ghost() == old(thread_map).spec_index(thrd_ptr).view_ghost(),
        final(thread_map).spec_index(thrd_ptr).view().non_ipc_fields_unchanged(&old(thread_map).spec_index(thrd_ptr).view()),
        final(thread_map).spec_index(thrd_ptr).view().caller == old(thread_map).spec_index(thrd_ptr).view().caller,
        final(thread_map).spec_index(thrd_ptr).view().syscall_progress == old(thread_map).spec_index(thrd_ptr).view().syscall_progress,
        final(thread_map).spec_index(thrd_ptr).view().callee == old(thread_map).spec_index(thrd_ptr).view().callee,
        final(thread_map).spec_index(thrd_ptr).view().pending_ret == old(thread_map).spec_index(thrd_ptr).view().pending_ret,
        final(thread_map).spec_index(thrd_ptr).view().state == waiting_state,
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_ptr == Some(edp_ptr),
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_idx == Some(edp_idx),
        final(thread_map).spec_index(thrd_ptr).view().ipc_payload =~= payload,
        final(thread_map).spec_index(thrd_ptr).view().trap_frame.is_some(),
        final(thread_map).spec_index(thrd_ptr).view().trap_frame.view() == Some(frame.view().value()),
        final(thread_map).spec_index(thrd_ptr).view().trap_frame.addr() == old(thread_map).spec_index(thrd_ptr).view().trap_frame.addr(),
        final(thread_map).spec_index(thrd_ptr).view().uses_fp == old(thread_map).spec_index(thrd_ptr).view().uses_fp,
        final(thread_map).spec_index(thrd_ptr).view().fp_area.addr() == old(thread_map).spec_index(thrd_ptr).view().fp_area.addr(),
        ret.2 == old(thread_map).spec_index(thrd_ptr).view().uses_fp,
        ret.2 ==> final(thread_map).spec_index(thrd_ptr).view().fp_area.valid() && final(thread_map).spec_index(thrd_ptr).view().fp_area.view() == cpu_fp.view().spec_index(cpu_id as int),
        !ret.2 ==> final(thread_map).spec_index(thrd_ptr).view().fp_area == old(thread_map).spec_index(thrd_ptr).view().fp_area,
        ret.0 == final(thread_map).spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == thrd_ptr,
{
    proof { thread_objects_wf_implies_map_perms_wf(*old(thread_map)); thread_objects_wf_at(*old(thread_map), thrd_ptr); thread_objects_wf_implies_node_slot_addrs(*old(thread_map), thrd_ptr); }
    let ret = {
        let thread_mut = thread_map.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), thread_lock_perm);
        let uses_fp = cpu_arr.fp_save_own(cpu_id, thrd_ptr, thread_mut, Tracked(cpu_fp), Tracked(cpu_op), Tracked(lctx), cpu_lock_perm);
        let (node_addr, node_perm) = thread_mut.block_on_endpoint(thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, frame);
        (node_addr, node_perm, uses_fp)
    };
    proof { ipc_block_thread_on_endpoint_eof(*old(thread_map), *thread_map, thrd_ptr); }
    ret
}

pub(super) fn ipc_enqueue_endpoint_waiter(
    endpoint_map: &mut EndpointLockedMap, Tracked(lctx): Tracked<&LocalContext>, edp_ptr: RwLockEndpointPtr,
    thrd_ptr: RwLockThreadPtr, waiting_state: ThreadState, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
    endpoint_lock_perm: Tracked<&LockPerm>,
)
    requires
        endpoint_objects_wf(*old(endpoint_map)),
        old(endpoint_map).typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        old(endpoint_map).dom().contains(edp_ptr),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        endpoint_lock_perm.view().state() is WriteLock,
        endpoint_lock_perm.view().thread_id() == lctx.thread_id(),
        endpoint_lock_perm.view().token() == old(endpoint_map).spec_index(edp_ptr).locking_thread()->Write_lock_id,
        waiting_state.is_endpoint_waiting(),
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        node_perm.view().value().view() == thrd_ptr,
        !old(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(thrd_ptr),
        old(endpoint_map).spec_index(edp_ptr).view().queue.length != usize::MAX,
    ensures
        forall|key: usize| #![trigger old(endpoint_map).view().spec_index(key)] #![trigger final(endpoint_map).view().spec_index(key)] old(endpoint_map).dom().contains(key) ==> {
            &&& final(endpoint_map).view().spec_index(key).is_init() == old(endpoint_map).view().spec_index(key).is_init()
            &&& final(endpoint_map).view().spec_index(key).addr() == old(endpoint_map).view().spec_index(key).addr()
        },
        final(endpoint_map).spec_index(edp_ptr).is_init() == old(endpoint_map).spec_index(edp_ptr).is_init(),
        final(endpoint_map).spec_index(edp_ptr).view_rodata() == old(endpoint_map).spec_index(edp_ptr).view_rodata(),
        final(endpoint_map).spec_index(edp_ptr).view_ghost() == old(endpoint_map).spec_index(edp_ptr).view_ghost(),
        final(endpoint_map).spec_index(edp_ptr).view().queue.wf(),
        final(endpoint_map).spec_index(edp_ptr).view().queue.ctn_depth == old(endpoint_map).spec_index(edp_ptr).view().queue.ctn_depth,
        final(endpoint_map).spec_index(edp_ptr).view().queue.lock_minor() == old(endpoint_map).spec_index(edp_ptr).view().queue.lock_minor(),
        final(endpoint_map).spec_index(edp_ptr).view().queue.length as int == old(endpoint_map).spec_index(edp_ptr).view().queue.length as int + 1,
        final(endpoint_map).spec_index(edp_ptr).view().queue.dom() == old(endpoint_map).spec_index(edp_ptr).view().queue.dom().insert(node_addr),
        endpoint_objects_wf(*final(endpoint_map)),
        final(endpoint_map).typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        final(endpoint_map).unchanged_except(old(endpoint_map), edp_ptr),
        final(endpoint_map).spec_index(edp_ptr).locking_thread() == old(endpoint_map).spec_index(edp_ptr).locking_thread(),
        final(endpoint_map).spec_index(edp_ptr).being_killed() == old(endpoint_map).spec_index(edp_ptr).being_killed(),
        final(endpoint_map).lock_id_by_key(edp_ptr) == old(endpoint_map).lock_id_by_key(edp_ptr),
        final(endpoint_map).spec_index(edp_ptr).view().rf_counter == old(endpoint_map).spec_index(edp_ptr).view().rf_counter,
        final(endpoint_map).spec_index(edp_ptr).view().owning_thrds == old(endpoint_map).spec_index(edp_ptr).view().owning_thrds,
        final(endpoint_map).spec_index(edp_ptr).view().owning_ctn == old(endpoint_map).spec_index(edp_ptr).view().owning_ctn,
        final(endpoint_map).spec_index(edp_ptr).view().queue.view() == old(endpoint_map).spec_index(edp_ptr).view().queue.view().push(thrd_ptr),
        final(endpoint_map).spec_index(edp_ptr).view().queue.map() == old(endpoint_map).spec_index(edp_ptr).view().queue.map().insert(node_addr, thrd_ptr),
        !old(endpoint_map).spec_index(edp_ptr).view().queue.map().dom().contains(node_addr),
        final(endpoint_map).spec_index(edp_ptr).view().queue_state == if old(endpoint_map).spec_index(edp_ptr).view().queue.length == 0 {
            match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
        } else {
            old(endpoint_map).spec_index(edp_ptr).view().queue_state
        },
{
    proof { endpoint_objects_wf_implies_map_perms_wf(*old(endpoint_map)); endpoint_objects_wf_at(*old(endpoint_map), edp_ptr); }
    {
        let endpoint_mut = endpoint_map.borrow_mut_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(lctx), endpoint_lock_perm);
        endpoint_mut.enqueue_waiter(thrd_ptr, waiting_state, node_addr, node_perm);
    }
    proof { ipc_enqueue_endpoint_waiter_eof(*old(endpoint_map), *endpoint_map, edp_ptr); assert(endpoint_map.lock_id_by_key(edp_ptr) == old(endpoint_map).lock_id_by_key(edp_ptr)) by { lock_id_fields_eq_implies_eq(); }; }
}

pub(super) fn ipc_schedule_endpoint_waiter(
    thread_map: &mut ThreadLockedMap, Tracked(lctx): Tracked<&LocalContext>, thrd_ptr: RwLockThreadPtr, wake_cpu_id: CpuId,
    current_thrd_ptr: RwLockThreadPtr, result: RetValueType, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
    thread_lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        index_valid(NUM_CPUS, wake_cpu_id),
        thread_objects_wf(*old(thread_map)),
        old(thread_map).typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(thread_map).dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(thread_map).dom().contains(current_thrd_ptr),
        current_thrd_ptr != thrd_ptr,
        thread_lock_perm.view().state() is WriteLock,
        thread_lock_perm.view().thread_id() == lctx.thread_id(),
        thread_lock_perm.view().token() == old(thread_map).spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(thread_map).spec_index(thrd_ptr).view().state.is_endpoint_waiting(),
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(thread_map).spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        endpoint_node_perm.view().value().view() == thrd_ptr,
    ensures
        forall|key: usize| #![trigger old(thread_map).view().spec_index(key)] #![trigger final(thread_map).view().spec_index(key)] old(thread_map).dom().contains(key) ==> {
            &&& final(thread_map).view().spec_index(key).is_init() == old(thread_map).view().spec_index(key).is_init()
            &&& final(thread_map).view().spec_index(key).addr() == old(thread_map).view().spec_index(key).addr()
        },
        final(thread_map).spec_index(thrd_ptr).is_init() == old(thread_map).spec_index(thrd_ptr).is_init(),
        final(thread_map).spec_index(thrd_ptr).view_rodata() == old(thread_map).spec_index(thrd_ptr).view_rodata(),
        final(thread_map).spec_index(thrd_ptr).view_ghost() == old(thread_map).spec_index(thrd_ptr).view_ghost(),
        thread_objects_wf(*final(thread_map)),
        final(thread_map).typed_lock_map_aligned(
            lctx.thread_lock_map().insert(thrd_ptr, TypedHeldLock { lock_id: final(thread_map).lock_id_by_key(thrd_ptr), mode: lctx.thread_lock_map().index(thrd_ptr).mode }), lctx.thread_id()),
        lctx.thread_lock_map().index(thrd_ptr).lock_id == old(thread_map).lock_id_by_key(thrd_ptr),
        final(thread_map).unchanged_except(old(thread_map), thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).locking_thread() == old(thread_map).spec_index(thrd_ptr).locking_thread(),
        final(thread_map).spec_index(thrd_ptr).being_killed() == old(thread_map).spec_index(thrd_ptr).being_killed(),
        final(thread_map).spec_index(current_thrd_ptr) == old(thread_map).spec_index(current_thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).view().non_ipc_fields_unchanged(&old(thread_map).spec_index(thrd_ptr).view()),
        final(thread_map).spec_index(thrd_ptr).view().caller == old(thread_map).spec_index(thrd_ptr).view().caller,
        final(thread_map).spec_index(thrd_ptr).view().syscall_progress == old(thread_map).spec_index(thrd_ptr).view().syscall_progress,
        final(thread_map).spec_index(thrd_ptr).view().callee == old(thread_map).spec_index(thrd_ptr).view().callee,
        final(thread_map).spec_index(thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id: wake_cpu_id }),
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_ptr is None,
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_idx is None,
        final(thread_map).spec_index(thrd_ptr).view().edp_linkedlist_node.is_init(),
        final(thread_map).spec_index(thrd_ptr).view().sched_linkedlist_node.is_init() == false,
        final(thread_map).spec_index(thrd_ptr).view().pending_ret == Some(result),
        final(thread_map).spec_index(thrd_ptr).view().ipc_payload is Empty,
        final(thread_map).spec_index(thrd_ptr).view().trap_frame == old(thread_map).spec_index(thrd_ptr).view().trap_frame,
        final(thread_map).spec_index(thrd_ptr).view().uses_fp == old(thread_map).spec_index(thrd_ptr).view().uses_fp,
        final(thread_map).spec_index(thrd_ptr).view().fp_area == old(thread_map).spec_index(thrd_ptr).view().fp_area,
        final(thread_map).spec_index(thrd_ptr).view().prc_linkedlist_node == old(thread_map).spec_index(thrd_ptr).view().prc_linkedlist_node,
        ret.0 == final(thread_map).spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == thrd_ptr,
{
    proof { thread_objects_wf_implies_map_perms_wf(*old(thread_map)); thread_objects_wf_at(*old(thread_map), thrd_ptr); }
    let ret = {
        let thread_mut = thread_map.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), thread_lock_perm);
        thread_mut.endpoint_waiter_to_scheduled(thrd_ptr, wake_cpu_id, result, endpoint_node_perm)
    };
    proof { ipc_schedule_endpoint_waiter_eof(*old(thread_map), *thread_map, thrd_ptr); }
    ret
}

/// Moves the dequeued waiter `thrd_ptr` into transit with the running thread `current_thrd_ptr`, whose progress already names it.
pub(super) fn ipc_move_endpoint_waiter_to_transit(
    thread_map: &mut ThreadLockedMap, Tracked(lctx): Tracked<&LocalContext>, thrd_ptr: RwLockThreadPtr, current_thrd_ptr: RwLockThreadPtr,
    endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>, thread_lock_perm: Tracked<&LockPerm>,
)
    requires
        thread_objects_wf(*old(thread_map)),
        old(thread_map).typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(thread_map).dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(thread_map).dom().contains(current_thrd_ptr),
        current_thrd_ptr != thrd_ptr,
        thread_lock_perm.view().state() is WriteLock,
        thread_lock_perm.view().thread_id() == lctx.thread_id(),
        thread_lock_perm.view().token() == old(thread_map).spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(thread_map).spec_index(thrd_ptr).view().state is SENDING || old(thread_map).spec_index(thrd_ptr).view().state is RECEIVING,
        !old(thread_map).spec_index(thrd_ptr).being_killed(),
        old(thread_map).spec_index(current_thrd_ptr).view().state is RUNNING,
        progress_peer_of(old(thread_map).spec_index(current_thrd_ptr).view().syscall_progress.view()) == Some(thrd_ptr),
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(thread_map).spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        endpoint_node_perm.view().value().view() == thrd_ptr,
    ensures
        final(thread_map).spec_index(thrd_ptr).view().pending_ret == old(thread_map).spec_index(thrd_ptr).view().pending_ret,
        final(thread_map).spec_index(thrd_ptr).view().trap_frame == old(thread_map).spec_index(thrd_ptr).view().trap_frame,
        final(thread_map).spec_index(thrd_ptr).view().uses_fp == old(thread_map).spec_index(thrd_ptr).view().uses_fp,
        final(thread_map).spec_index(thrd_ptr).view().fp_area == old(thread_map).spec_index(thrd_ptr).view().fp_area,
        thread_objects_wf(*final(thread_map)),
        final(thread_map).typed_lock_map_aligned(
            lctx.thread_lock_map().insert(thrd_ptr, TypedHeldLock { lock_id: final(thread_map).lock_id_by_key(thrd_ptr), mode: lctx.thread_lock_map().index(thrd_ptr).mode }), lctx.thread_id()),
        lctx.thread_lock_map().index(thrd_ptr).lock_id == old(thread_map).lock_id_by_key(thrd_ptr),
        final(thread_map).unchanged_except(old(thread_map), thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).locking_thread() == old(thread_map).spec_index(thrd_ptr).locking_thread(),
        final(thread_map).spec_index(thrd_ptr).being_killed() == old(thread_map).spec_index(thrd_ptr).being_killed(),
        final(thread_map).spec_index(thrd_ptr).view_ghost() == old(thread_map).spec_index(thrd_ptr).view_ghost(),
        final(thread_map).spec_index(current_thrd_ptr) == old(thread_map).spec_index(current_thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).view().non_ipc_fields_unchanged(&old(thread_map).spec_index(thrd_ptr).view()),
        final(thread_map).spec_index(thrd_ptr).view().caller == old(thread_map).spec_index(thrd_ptr).view().caller,
        final(thread_map).spec_index(thrd_ptr).view().syscall_progress == old(thread_map).spec_index(thrd_ptr).view().syscall_progress,
        final(thread_map).spec_index(thrd_ptr).view().callee == old(thread_map).spec_index(thrd_ptr).view().callee,
        final(thread_map).spec_index(thrd_ptr).view().state
            == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if old(thread_map).spec_index(thrd_ptr).view().state is SENDING { IpcWait::Send } else { IpcWait::Receive } }),
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_ptr is None,
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_idx is None,
        final(thread_map).spec_index(thrd_ptr).view().edp_linkedlist_node.is_init(),
        final(thread_map).spec_index(thrd_ptr).view().sched_linkedlist_node == old(thread_map).spec_index(thrd_ptr).view().sched_linkedlist_node,
        final(thread_map).spec_index(thrd_ptr).view().ipc_payload == old(thread_map).spec_index(thrd_ptr).view().ipc_payload,
{
    proof { thread_objects_wf_implies_map_perms_wf(*old(thread_map)); thread_objects_wf_at(*old(thread_map), thrd_ptr); }
    {
        let thread_mut = thread_map.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), thread_lock_perm);
        thread_mut.endpoint_waiter_to_ipc_transit(thrd_ptr, current_thrd_ptr, endpoint_node_perm);
    }
    proof { ipc_move_endpoint_waiter_to_transit_eof(*old(thread_map), *thread_map, thrd_ptr, current_thrd_ptr); }
}

/// Schedules the transit peer `thrd_ptr` on `wake_cpu_id` with the rendezvous result.
pub(super) fn ipc_schedule_transit_peer(
    thread_map: &mut ThreadLockedMap, Tracked(lctx): Tracked<&LocalContext>, thrd_ptr: RwLockThreadPtr, wake_cpu_id: CpuId,
    current_thrd_ptr: RwLockThreadPtr, result: RetValueType, thread_lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        index_valid(NUM_CPUS, wake_cpu_id),
        thread_objects_wf(*old(thread_map)),
        old(thread_map).typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(thread_map).dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(thread_map).dom().contains(current_thrd_ptr),
        current_thrd_ptr != thrd_ptr,
        thread_lock_perm.view().state() is WriteLock,
        thread_lock_perm.view().thread_id() == lctx.thread_id(),
        thread_lock_perm.view().token() == old(thread_map).spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(thread_map).spec_index(thrd_ptr).view().state is IPC_TRANSIT,
    ensures
        final(thread_map).spec_index(thrd_ptr).view().trap_frame == old(thread_map).spec_index(thrd_ptr).view().trap_frame,
        final(thread_map).spec_index(thrd_ptr).view().uses_fp == old(thread_map).spec_index(thrd_ptr).view().uses_fp,
        final(thread_map).spec_index(thrd_ptr).view().fp_area == old(thread_map).spec_index(thrd_ptr).view().fp_area,
        thread_objects_wf(*final(thread_map)),
        final(thread_map).typed_lock_map_aligned(
            lctx.thread_lock_map().insert(thrd_ptr, TypedHeldLock { lock_id: final(thread_map).lock_id_by_key(thrd_ptr), mode: lctx.thread_lock_map().index(thrd_ptr).mode }), lctx.thread_id()),
        lctx.thread_lock_map().index(thrd_ptr).lock_id == old(thread_map).lock_id_by_key(thrd_ptr),
        final(thread_map).unchanged_except(old(thread_map), thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).locking_thread() == old(thread_map).spec_index(thrd_ptr).locking_thread(),
        final(thread_map).spec_index(thrd_ptr).being_killed() == old(thread_map).spec_index(thrd_ptr).being_killed(),
        final(thread_map).spec_index(thrd_ptr).view_ghost() == old(thread_map).spec_index(thrd_ptr).view_ghost(),
        final(thread_map).spec_index(current_thrd_ptr) == old(thread_map).spec_index(current_thrd_ptr),
        final(thread_map).spec_index(thrd_ptr).view().non_ipc_fields_unchanged(&old(thread_map).spec_index(thrd_ptr).view()),
        final(thread_map).spec_index(thrd_ptr).view().caller == old(thread_map).spec_index(thrd_ptr).view().caller,
        final(thread_map).spec_index(thrd_ptr).view().syscall_progress == old(thread_map).spec_index(thrd_ptr).view().syscall_progress,
        final(thread_map).spec_index(thrd_ptr).view().callee == old(thread_map).spec_index(thrd_ptr).view().callee,
        final(thread_map).spec_index(thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id: wake_cpu_id }),
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_ptr is None,
        final(thread_map).spec_index(thrd_ptr).view().blocking_edp_idx is None,
        final(thread_map).spec_index(thrd_ptr).view().edp_linkedlist_node.is_init(),
        final(thread_map).spec_index(thrd_ptr).view().sched_linkedlist_node.is_init() == false,
        final(thread_map).spec_index(thrd_ptr).view().pending_ret == Some(result),
        final(thread_map).spec_index(thrd_ptr).view().ipc_payload is Empty,
        ret.0 == final(thread_map).spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == thrd_ptr,
{
    proof { thread_objects_wf_implies_map_perms_wf(*old(thread_map)); thread_objects_wf_at(*old(thread_map), thrd_ptr); }
    let ret = {
        let thread_mut = thread_map.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), thread_lock_perm);
        thread_mut.ipc_transit_to_scheduled(thrd_ptr, wake_cpu_id, result)
    };
    proof { ipc_schedule_transit_peer_eof(*old(thread_map), *thread_map, thrd_ptr); }
    ret
}

pub(super) fn ipc_dequeue_endpoint_waiter(endpoint_map: &mut EndpointLockedMap, Tracked(lctx): Tracked<&LocalContext>, edp_ptr: RwLockEndpointPtr, thrd_ptr: RwLockThreadPtr, endpoint_lock_perm: Tracked<&LockPerm>) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        endpoint_objects_wf(*old(endpoint_map)),
        old(endpoint_map).typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        old(endpoint_map).dom().contains(edp_ptr),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        endpoint_lock_perm.view().state() is WriteLock,
        endpoint_lock_perm.view().thread_id() == lctx.thread_id(),
        endpoint_lock_perm.view().token() == old(endpoint_map).spec_index(edp_ptr).locking_thread()->Write_lock_id,
        old(endpoint_map).spec_index(edp_ptr).view().queue.len() != 0,
        old(endpoint_map).spec_index(edp_ptr).view().queue.view().spec_index(0) == thrd_ptr,
    ensures
        forall|key: usize| #![trigger old(endpoint_map).view().spec_index(key)] #![trigger final(endpoint_map).view().spec_index(key)] old(endpoint_map).dom().contains(key) ==> {
            &&& final(endpoint_map).view().spec_index(key).is_init() == old(endpoint_map).view().spec_index(key).is_init()
            &&& final(endpoint_map).view().spec_index(key).addr() == old(endpoint_map).view().spec_index(key).addr()
        },
        final(endpoint_map).spec_index(edp_ptr).is_init() == old(endpoint_map).spec_index(edp_ptr).is_init(),
        final(endpoint_map).spec_index(edp_ptr).view_rodata() == old(endpoint_map).spec_index(edp_ptr).view_rodata(),
        final(endpoint_map).spec_index(edp_ptr).view_ghost() == old(endpoint_map).spec_index(edp_ptr).view_ghost(),
        final(endpoint_map).spec_index(edp_ptr).being_killed() == old(endpoint_map).spec_index(edp_ptr).being_killed(),
        final(endpoint_map).spec_index(edp_ptr).view().queue.wf(),
        final(endpoint_map).spec_index(edp_ptr).view().queue.ctn_depth == old(endpoint_map).spec_index(edp_ptr).view().queue.ctn_depth,
        final(endpoint_map).spec_index(edp_ptr).view().queue.lock_minor() == old(endpoint_map).spec_index(edp_ptr).view().queue.lock_minor(),
        final(endpoint_map).spec_index(edp_ptr).view().queue.length as int == old(endpoint_map).spec_index(edp_ptr).view().queue.length as int - 1,
        final(endpoint_map).spec_index(edp_ptr).view().queue.dom() == old(endpoint_map).spec_index(edp_ptr).view().queue.dom().remove(ret.0),
        endpoint_objects_wf(*final(endpoint_map)),
        final(endpoint_map).typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        final(endpoint_map).unchanged_except(old(endpoint_map), edp_ptr),
        final(endpoint_map).spec_index(edp_ptr).locking_thread() == old(endpoint_map).spec_index(edp_ptr).locking_thread(),
        final(endpoint_map).lock_id_by_key(edp_ptr) == old(endpoint_map).lock_id_by_key(edp_ptr),
        final(endpoint_map).spec_index(edp_ptr).view().rf_counter == old(endpoint_map).spec_index(edp_ptr).view().rf_counter,
        final(endpoint_map).spec_index(edp_ptr).view().owning_thrds == old(endpoint_map).spec_index(edp_ptr).view().owning_thrds,
        final(endpoint_map).spec_index(edp_ptr).view().owning_ctn == old(endpoint_map).spec_index(edp_ptr).view().owning_ctn,
        final(endpoint_map).spec_index(edp_ptr).view().queue.view() == old(endpoint_map).spec_index(edp_ptr).view().queue.view().skip(1),
        final(endpoint_map).spec_index(edp_ptr).view().queue.map() == old(endpoint_map).spec_index(edp_ptr).view().queue.map().remove(ret.0),
        final(endpoint_map).spec_index(edp_ptr).view().queue_state == old(endpoint_map).spec_index(edp_ptr).view().queue_state,
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == thrd_ptr,
        old(endpoint_map).spec_index(edp_ptr).view().queue.map().dom().contains(ret.0),
        old(endpoint_map).spec_index(edp_ptr).view().queue.map().spec_index(ret.0) == thrd_ptr,
        !final(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(thrd_ptr),
        forall|t_ptr: RwLockThreadPtr| #![trigger old(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr)] #![trigger final(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr)]
            old(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr) && t_ptr != thrd_ptr ==>
                final(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr),
        forall|t_ptr: RwLockThreadPtr| #![trigger old(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr)] #![trigger final(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr)]
            final(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr) ==>
                old(endpoint_map).spec_index(edp_ptr).view().queue.view().contains(t_ptr),
{
    proof { endpoint_objects_wf_implies_map_perms_wf(*old(endpoint_map)); endpoint_objects_wf_at(*old(endpoint_map), edp_ptr); }
    let ret = {
        let endpoint_mut = endpoint_map.borrow_mut_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(lctx), endpoint_lock_perm);
        endpoint_mut.dequeue_waiter(thrd_ptr)
    };
    proof { ipc_dequeue_endpoint_waiter_eof(*old(endpoint_map), *endpoint_map, edp_ptr); }
    ret
}
} // verus!

// ---- syscall_ipc_queue_eof.rs ----
verus! {
/// Closes `thread_objects_wf` after `ipc_block_thread_on_endpoint`: only the write-held thread entry changed, and with no recorded
/// progress it is no transit thread's partner.
pub(super) proof fn ipc_block_thread_on_endpoint_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        pre.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !(post.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
        post.spec_index(thrd_ptr).view().syscall_progress.view() is None,
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `endpoint_objects_wf` after `ipc_enqueue_endpoint_waiter`: only the write-held endpoint entry changed.
pub(super) proof fn ipc_enqueue_endpoint_waiter_eof(pre: EndpointLockedMap, post: EndpointLockedMap, edp_ptr: RwLockEndpointPtr)
    requires
        endpoint_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, edp_ptr),
        post.spec_index(edp_ptr).is_init(),
        post.spec_index(edp_ptr).view().inv(),
        post.spec_index(edp_ptr).locking_thread() is Write,
    ensures endpoint_objects_wf(post),
{ reveal(endpoint_objects_wf); }

/// Closes `thread_objects_wf` after `ipc_schedule_endpoint_waiter`: only the write-held waiter entry changed, and a waiter is no transit
/// thread's partner.
pub(super) proof fn ipc_schedule_endpoint_waiter_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        !(pre.spec_index(thrd_ptr).view().state is RUNNING),
        !(post.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
        post.spec_index(thrd_ptr).view().syscall_progress.view() is None,
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `thread_objects_wf` after `ipc_move_endpoint_waiter_to_transit`: only the write-held waiter entry changed, into unmarked transit
/// with the running thread whose progress names it.
pub(super) proof fn ipc_move_endpoint_waiter_to_transit_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr, current_thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        current_thrd_ptr != thrd_ptr,
        pre.dom().contains(current_thrd_ptr),
        pre.spec_index(current_thrd_ptr).view().state is RUNNING,
        progress_peer_of(pre.spec_index(current_thrd_ptr).view().syscall_progress.view()) == Some(thrd_ptr),
        !(pre.spec_index(thrd_ptr).view().state is RUNNING),
        post.spec_index(thrd_ptr).view().state is IPC_TRANSIT,
        post.spec_index(thrd_ptr).view().state->IPC_TRANSIT_partner == current_thrd_ptr,
        !post.spec_index(thrd_ptr).being_killed(),
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `thread_objects_wf` after `ipc_schedule_transit_peer`: only the write-held transit entry changed, and a transit thread is no
/// transit thread's partner.
pub(super) proof fn ipc_schedule_transit_peer_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        pre.spec_index(thrd_ptr).view().state is IPC_TRANSIT,
        !(post.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
        post.spec_index(thrd_ptr).view().syscall_progress.view() is None,
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `endpoint_objects_wf` after `ipc_dequeue_endpoint_waiter`: only the write-held endpoint entry changed.
pub(super) proof fn ipc_dequeue_endpoint_waiter_eof(pre: EndpointLockedMap, post: EndpointLockedMap, edp_ptr: RwLockEndpointPtr)
    requires
        endpoint_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, edp_ptr),
        post.spec_index(edp_ptr).is_init(),
        post.spec_index(edp_ptr).view().inv(),
        post.spec_index(edp_ptr).locking_thread() is Write,
    ensures endpoint_objects_wf(post),
{ reveal(endpoint_objects_wf); }
} // verus!
