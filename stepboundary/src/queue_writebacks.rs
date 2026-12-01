//! Concrete linked-list and node ownership changes under the original write permission.
use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn ctn_mp_children_push_tail_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockContainerPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockContainerPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        old(krnl).ctn_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.container_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ctn_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.spec_index(key).view().children.wf(),
        old(krnl).ctn_mp.spec_index(key).view().children.length != usize::MAX,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).ctn_mp.spec_index(key).view().children.view().contains(node_perm.view().value().view()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ctn_mp.borrow_mut_typed(key, Ghost(lctx.container_lock_map()), Tracked(lctx), lock_perm);
    value.children.push_tail(node_addr, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn ctn_mp_children_remove_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockContainerPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockContainerPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        old(krnl).ctn_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.container_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ctn_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.spec_index(key).view().children.wf(),
        old(krnl).ctn_mp.spec_index(key).view().children.dom().contains(node_addr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ctn_mp.borrow_mut_typed(key, Ghost(lctx.container_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.children.remove(node_addr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn ctn_mp_parent_linkedlist_node_take_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockContainerPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockContainerPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        old(krnl).ctn_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.container_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ctn_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.spec_index(key).view().parent_linkedlist_node.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ctn_mp.borrow_mut_typed(key, Ghost(lctx.container_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.parent_linkedlist_node.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn prc_mp_children_push_tail_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockProcessPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().children.wf(),
        old(krnl).prc_mp.spec_index(key).view().children.length != usize::MAX,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).prc_mp.spec_index(key).view().children.view().contains(node_perm.view().value().view()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    value.children.push_tail(node_addr, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn prc_mp_children_remove_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockProcessPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().children.wf(),
        old(krnl).prc_mp.spec_index(key).view().children.dom().contains(node_addr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.children.remove(node_addr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn prc_mp_owned_threads_push_tail_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().owned_threads.wf(),
        old(krnl).prc_mp.spec_index(key).view().owned_threads.length != usize::MAX,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).prc_mp.spec_index(key).view().owned_threads.view().contains(node_perm.view().value().view()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    value.owned_threads.push_tail(node_addr, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn prc_mp_owned_threads_remove_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().owned_threads.wf(),
        old(krnl).prc_mp.spec_index(key).view().owned_threads.dom().contains(node_addr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.owned_threads.remove(node_addr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn prc_mp_parent_linkedlist_node_take_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockProcessPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).prc_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.process_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).prc_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(key).view().parent_linkedlist_node.is_init(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.prc_mp.borrow_mut_typed(key, Ghost(lctx.process_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.parent_linkedlist_node.take();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn ep_mp_queue_push_tail_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockEndpointPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ep_mp.perms_wf(),
        old(krnl).ep_mp.dom().contains(key),
        old(krnl).ep_mp.typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        old(krnl).ep_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ep_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ep_mp.spec_index(key).view().queue.wf(),
        old(krnl).ep_mp.spec_index(key).view().queue.length != usize::MAX,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).ep_mp.spec_index(key).view().queue.view().contains(node_perm.view().value().view()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ep_mp.borrow_mut_typed(key, Ghost(lctx.endpoint_lock_map()), Tracked(lctx), lock_perm);
    value.queue.push_tail(node_addr, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn ep_mp_queue_pop_head_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockEndpointPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ep_mp.perms_wf(),
        old(krnl).ep_mp.dom().contains(key),
        old(krnl).ep_mp.typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        old(krnl).ep_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ep_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ep_mp.spec_index(key).view().queue.wf(),
        old(krnl).ep_mp.spec_index(key).view().queue.len() != 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ep_mp.borrow_mut_typed(key, Ghost(lctx.endpoint_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.queue.pop_head();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn ep_mp_queue_remove_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockEndpointPtr,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ep_mp.perms_wf(),
        old(krnl).ep_mp.dom().contains(key),
        old(krnl).ep_mp.typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id()),
        old(krnl).ep_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).ep_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).ep_mp.spec_index(key).view().queue.wf(),
        old(krnl).ep_mp.spec_index(key).view().queue.dom().contains(node_addr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.ep_mp.borrow_mut_typed(key, Ghost(lctx.endpoint_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.queue.remove(node_addr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn sched_mp_queue_push_tail_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        old(krnl).sched_mp.spec_index(sched_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).sched_mp.typed_shard_lock_map_aligned(lctx.scheduler_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.length != usize::MAX,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().contains(node_perm.view().value().view()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.sched_mp.borrow_mut_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(lctx), lock_perm);
    value.queue.push_tail(node_addr, node_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn sched_mp_queue_pop_head_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        old(krnl).sched_mp.spec_index(sched_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).sched_mp.typed_shard_lock_map_aligned(lctx.scheduler_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.len() != 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.sched_mp.borrow_mut_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.queue.pop_head();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn sched_mp_queue_remove_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, node_addr: usize,
) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        old(krnl).sched_mp.spec_index(sched_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).sched_mp.typed_shard_lock_map_aligned(lctx.scheduler_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.dom().contains(node_addr),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.sched_mp.borrow_mut_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(lctx), lock_perm);
    let ret = value.queue.remove(node_addr);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

}
