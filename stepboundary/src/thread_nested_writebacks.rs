//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {


pub fn thread_proc_node_take_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.proc_linkedlist_node.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thread_proc_node_put_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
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
        !old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.is_init(),
        old(krnl).thrd_mp.spec_index(key).view().proc_linkedlist_node.addr() == node.view().addr(),
        node.view().is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.proc_linkedlist_node.put(node);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thread_scheduler_node_take_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().scheduler_linkedlist_node.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.scheduler_linkedlist_node.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thread_scheduler_node_put_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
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
        !old(krnl).thrd_mp.spec_index(key).view().scheduler_linkedlist_node.is_init(),
        old(krnl).thrd_mp.spec_index(key).view().scheduler_linkedlist_node.addr() == node.view().addr(),
        node.view().is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.scheduler_linkedlist_node.put(node);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thread_endpoint_node_take_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.endpoint_linkedlist_node.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thread_endpoint_node_put_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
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
        !old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.is_init(),
        old(krnl).thrd_mp.spec_index(key).view().endpoint_linkedlist_node.addr() == node.view().addr(),
        node.view().is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.endpoint_linkedlist_node.put(node);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thread_trap_frame_take_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().trap_frame.is_some(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.trap_frame.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn thread_trap_frame_put_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, frame: Tracked<TrapFramePerm>,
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
        old(krnl).thrd_mp.spec_index(key).view().trap_frame.addr() == frame.view().addr(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.trap_frame.put(frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thread_descriptor_set_writeback_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, index: EndpointIdx, endpoint: Option<RwLockEndpointPtr>,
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
        old(krnl).thrd_mp.spec_index(key).view().endpoint_descriptors.wf(),
        edp_idx_valid(index),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.thrd_mp.borrow_mut_typed(key, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    value.endpoint_descriptors.set(index, endpoint);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
