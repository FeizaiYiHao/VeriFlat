//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn thrd_mp_running_to_scheduled_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
    frame: Tracked<TrapFramePerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        index_valid(NUM_CPUS, cpu_id),
        frame.view().addr() == old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.running_to_scheduled(key, cpu_id, frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_scheduled_to_running_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
    node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
) -> (ret: (Option<RetValueType>, usize, Tracked<TrapFramePerm>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is SCHEDULED,
        index_valid(NUM_CPUS, cpu_id),
        node_perm.view().is_init(),
        node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().scheduler_linkedlist_node.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.scheduled_to_running(cpu_id, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_move_scheduled_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is SCHEDULED,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.move_scheduled(cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_block_on_endpoint_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, ep_ptr: RwLockEndpointPtr,
    ep_idx: EndpointIdx, waiting_state: ThreadState,
    payload: IPCPayLoad, frame: Tracked<TrapFramePerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        frame.view().addr() == old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr(),
        waiting_state.is_endpoint_waiting(),
        waiting_state is RECEIVING_CALL ==> old(krnl).thrd_mp.spec_index(key).view().caller is None,
        payload.wf(),
        edp_idx_valid(ep_idx),
        old(krnl).thrd_mp.spec_index(key).view().endpoint_descriptors.spec_index(ep_idx) == Some(ep_ptr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.block_on_endpoint(key, ep_ptr, ep_idx, waiting_state, payload, frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_endpoint_waiter_to_scheduled_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
    result: RetValueType, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state.is_endpoint_waiting(),
        index_valid(NUM_CPUS, cpu_id),
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.addr(),
        endpoint_node_perm.view().value().view() == key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.endpoint_waiter_to_scheduled(key, cpu_id, result, endpoint_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_endpoint_waiter_to_ipc_transit_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, partner: RwLockThreadPtr,
    endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is SENDING || old(krnl).thrd_mp.spec_index(key).view().state is RECEIVING,
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.addr(),
        endpoint_node_perm.view().value().view() == key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.endpoint_waiter_to_ipc_transit(key, partner, endpoint_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_ipc_transit_to_scheduled_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
    result: RetValueType,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is IPC_TRANSIT,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.ipc_transit_to_scheduled(key, cpu_id, result);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_endpoint_caller_to_waiting_reply_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, callee_ptr: RwLockThreadPtr,
    endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is CALLING,
        key != callee_ptr,
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.addr(),
        endpoint_node_perm.view().value().view() == key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.endpoint_caller_to_waiting_reply(key, callee_ptr, endpoint_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_running_caller_to_waiting_reply_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, callee_ptr: RwLockThreadPtr,
    in_interrupt: bool, frame: Tracked<TrapFramePerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        old(krnl).thrd_mp.spec_index(key).view().callee is None,
        callee_ptr != key,
        frame.view().addr() == old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.running_caller_to_waiting_reply(callee_ptr, key, in_interrupt, frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_endpoint_receiver_to_running_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, caller_ptr: RwLockThreadPtr,
    caller_depth: Ghost<nat>, cpu_id: CpuId,
    endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
) -> (ret: (usize, Tracked<TrapFramePerm>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RECEIVING_CALL,
        old(krnl).thrd_mp.spec_index(key).view().caller is None,
        old(krnl).thrd_mp.spec_index(key).view().callee is None,
        key != caller_ptr,
        index_valid(NUM_CPUS, cpu_id),
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.addr(),
        endpoint_node_perm.view().value().view() == key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.endpoint_receiver_to_running(key, caller_ptr, caller_depth, cpu_id, endpoint_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_waiting_reply_to_running_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
) -> (ret: (usize, Tracked<TrapFramePerm>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is WAITING_REPLY,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.waiting_reply_to_running(cpu_id);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_waiting_reply_to_scheduled_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, cpu_id: CpuId,
    result: RetValueType,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is WAITING_REPLY,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.waiting_reply_to_scheduled(key, cpu_id, result);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thrd_mp_release_caller_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING || old(krnl).thrd_mp.spec_index(key).view().state is KILLED || old(krnl).thrd_mp.spec_index(key).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(key).view().caller is Some,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.release_caller();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_scheduled_to_killed_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, scheduler_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is SCHEDULED,
        scheduler_node_perm.view().is_init(),
        scheduler_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().scheduler_linkedlist_node.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.scheduled_to_killed(scheduler_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_endpoint_waiter_to_killed_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state.is_endpoint_waiting(),
        endpoint_node_perm.view().is_init(),
        endpoint_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.endpoint_waiter_to_killed(endpoint_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_running_to_killed_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, frame: Tracked<TrapFramePerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        frame.view().addr() == old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.running_to_killed(frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_running_to_zombie_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, frame: Tracked<TrapFramePerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is RUNNING,
        frame.view().addr() == old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.running_to_zombie(frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_zombie_to_killed_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is ZOMBIE,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.zombie_to_killed();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_waiting_reply_to_dangling_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, proc_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(key).view().temp_alloc_clean(),
        !old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.is_init(),
        proc_node_perm.view().is_init(),
        proc_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.waiting_reply_to_dangling(proc_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_killed_leave_process_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>, proc_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(key).view().temp_alloc_clean(),
        !old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.is_init(),
        proc_node_perm.view().is_init(),
        proc_node_perm.view().addr() == old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.killed_leave_process(proc_node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_dangling_to_killed_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is DANGLING,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.dangling_to_killed();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_take_proc_node_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    key: RwLockThreadPtr, Tracked(lctx): Tracked<&LocalContext>,
    lock_perm: Tracked<&LockPerm>,
) -> (ret: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        old(krnl).thrd_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(key).view().inv(),
        old(krnl).thrd_mp.spec_index(key).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.take_proc_node();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

}
