use vstd::prelude::*;
use crate::*;
use super::rebalance_pull::RebalanceResult;

verus! {
/// The result of `rebalance_pull` from the state at entry: a cpu a killer marked is refused; an Idle cpu whose own shard is
/// empty takes the live head of the lowest-numbered other nonempty shard of its container's scheduler, and is refused when
/// that head is a marked thread; otherwise nothing moves. The victim's range and nonemptiness restate what
/// `first_nonempty_shard` returns.
pub open spec fn rebalance_pull_syscall_result(pre: KernelU, cpu_id: CpuId) -> RebalanceResult {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let queues = pre.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
    let victim_cpu_id = first_nonempty_shard(queues, 0, cpu_id);
    let victim_queue = queues.spec_index(victim_cpu_id->Some_0 as int);
    let ready = cpu.state is Idle && queues.spec_index(cpu_id as int).len() == 0 && victim_cpu_id is Some && index_valid(NUM_CPUS, victim_cpu_id->Some_0)
        && victim_queue.len() > 0;
    if cpu.being_killed { RebalanceResult::Refused }
    else if ready && !pre.thrd_mp.spec_index(victim_queue.spec_index(0)).being_killed { RebalanceResult::Pulled { thrd_ptr: victim_queue.spec_index(0) } }
    else if ready { RebalanceResult::Refused }
    else { RebalanceResult::Nothing }
}

/// Moves the head of shard `victim_cpu_id` of `sched_ptr` to the tail of the empty shard `cpu_id` and retargets
/// that thread's scheduled state; every other object is unchanged.
#[verifier::opaque]
pub(super) open spec fn rebalance_pull_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let before = pre.thrd_mp.spec_index(thrd_ptr);
    let after = post.thrd_mp.spec_index(thrd_ptr);
    let scheduler_before = pre.sched_mp.spec_index(sched_ptr);
    let scheduler_after = post.sched_mp.spec_index(sched_ptr);
    let node = before.view().sched_linkedlist_node.addr();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& after.is_init() == before.is_init()
    &&& after.view_rodata() == before.view_rodata()
    &&& after.view_ghost() == before.view_ghost()
    &&& after.being_killed() == before.being_killed()
    &&& after.locking_thread() == before.locking_thread()
    &&& after.view() == (Thread { state: ThreadState::SCHEDULED { cpu_id }, ..before.view() })
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr)
    &&& scheduler_after.owning_ctn == scheduler_before.owning_ctn
    &&& forall|c: CpuId| #![trigger scheduler_after.shards.spec_index(c)]
        index_valid(NUM_CPUS, c) && c != victim_cpu_id && c != cpu_id ==> scheduler_after.shards.spec_index(c) == scheduler_before.shards.spec_index(c)
    &&& forall|c: CpuId| #![trigger scheduler_after.shards.spec_index(c)] index_valid(NUM_CPUS, c) && (c == victim_cpu_id || c == cpu_id) ==> {
        let shard_before = scheduler_before.shards.spec_index(c).view();
        let shard_after = scheduler_after.shards.spec_index(c).view();
        &&& shard_after.is_init() == shard_before.is_init()
        &&& shard_after.view_rodata() == shard_before.view_rodata()
        &&& shard_after.view_ghost() == shard_before.view_ghost()
        &&& shard_after.being_killed() == shard_before.being_killed()
        &&& shard_after.locking_thread() == shard_before.locking_thread()
    }
    &&& scheduler_after.shard(victim_cpu_id).queue.view() == scheduler_before.shard(victim_cpu_id).queue.view().skip(1)
    &&& scheduler_after.shard(victim_cpu_id).queue.map() == scheduler_before.shard(victim_cpu_id).queue.map().remove(node)
    &&& scheduler_after.shard(victim_cpu_id).queue.dom() == scheduler_before.shard(victim_cpu_id).queue.dom().remove(node)
    &&& scheduler_after.shard(cpu_id).queue.view() == scheduler_before.shard(cpu_id).queue.view().push(thrd_ptr)
    &&& scheduler_after.shard(cpu_id).queue.map() == scheduler_before.shard(cpu_id).queue.map().insert(node, thrd_ptr)
    &&& scheduler_after.shard(cpu_id).queue.dom() == scheduler_before.shard(cpu_id).queue.dom().insert(node)
}

/// User-visible precondition of the pull step on `cpu_id`: the Idle cpu's shard is empty, and the head of
/// the lowest-numbered other nonempty shard is live, unlocked, and queued on that shard.
#[verifier::opaque]
pub open spec fn rebalance_pull_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let queues = old_u.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
    let victim_cpu_id = first_nonempty_shard(queues, 0, cpu_id)->Some_0;
    let thread = old_u.thrd_mp.spec_index(queues.spec_index(victim_cpu_id as int).spec_index(0));
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& cpu.state is Idle
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& queues.spec_index(cpu_id as int).len() == 0
    &&& first_nonempty_shard(queues, 0, cpu_id) is Some
    &&& old_u.thrd_mp.dom().contains(queues.spec_index(victim_cpu_id as int).spec_index(0))
    &&& thread.lock_state is Unlocked
    &&& !thread.being_killed
    &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& thread.owning_ctn == cpu.owning_ctn
}

/// User-visible pull step: the head of the lowest-numbered other nonempty shard moves to shard `cpu_id`.
pub open spec fn rebalance_pull_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let queues = old_u.ctn_mp.spec_index(old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn).run_queues;
    let victim_cpu_id = first_nonempty_shard(queues, 0, cpu_id)->Some_0;
    kernel_u_rebalance_pull_changed(old_u, new_u, cpu_id, victim_cpu_id, queues.spec_index(victim_cpu_id as int).spec_index(0))
}

/// Complete trace of one `rebalance_pull` call: the single pull step when a thread was pulled; otherwise no step and an unchanged
/// state.
#[verifier::opaque]
pub open spec fn rebalance_pull_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, pulled: bool) -> bool {
    if pulled {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& rebalance_pull_step_pre(pre, cpu_id)
        &&& rebalance_pull_step(pre, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// Cpu `c` is an on cpu of the cpu set `cpu_set`: owned by it and not off.
pub(super) open spec fn cpu_set_on_cpu(cpu_set: CpuSet, c: CpuId) -> bool {
    cpu_set.owned_cpus.view().contains(c) && !cpu_set.owned_cpus.off_view().contains(c)
}

/// The first index at or after `from`, other than `own`, whose cpu is not an on cpu of the cpu set `cpu_set`.
pub(super) open spec fn first_cpu_set_orphan(cpu_set: CpuSet, from: int, own: CpuId) -> Option<CpuId>
    decreases NUM_CPUS - from,
{
    if from < 0 || from >= NUM_CPUS { None }
    else if from != own as int && !cpu_set_on_cpu(cpu_set, from as CpuId) { Some(from as CpuId) }
    else { first_cpu_set_orphan(cpu_set, from + 1, own) }
}

/// The first index at or after `cursor`, wrapping around to 0, other than `own`, whose cpu is not an on cpu of the cpu
/// set `cpu_set`.
pub(super) open spec fn cpu_set_orphan_victim(cpu_set: CpuSet, cursor: CpuId, own: CpuId) -> Option<CpuId> {
    match first_cpu_set_orphan(cpu_set, cursor as int, own) { Some(v) => Some(v), None => first_cpu_set_orphan(cpu_set, 0, own) }
}

/// The result of `rebalance_orphan_pull` from the state at entry: a cpu a killer marked is refused; a non-Off cpu of a
/// container whose cpu set is unmarked takes the live head of the first orphan shard of its container's scheduler at or
/// after `cursor`, wrapping around, and is refused when that head is a marked thread; otherwise nothing moves.
pub open spec fn rebalance_orphan_pull_syscall_result(pre: KernelU, cpu_id: CpuId, cursor: CpuId) -> RebalanceResult {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let queues = container.run_queues;
    let victim_cpu_id = orphan_victim(pre, cpu.owning_ctn, cursor, cpu_id);
    let victim_queue = queues.spec_index(victim_cpu_id->Some_0 as int);
    let ready = !(cpu.state is Off) && !container.cpu_set_killed && victim_cpu_id is Some && victim_queue.len() > 0;
    if cpu.being_killed { RebalanceResult::Refused }
    else if ready && !pre.thrd_mp.spec_index(victim_queue.spec_index(0)).being_killed { RebalanceResult::Pulled { thrd_ptr: victim_queue.spec_index(0) } }
    else if ready { RebalanceResult::Refused }
    else { RebalanceResult::Nothing }
}

/// Moves the head of shard `victim_cpu_id` of `sched_ptr` to the tail of shard `cpu_id` and retargets that thread's scheduled
/// state; every other object is unchanged.
#[verifier::opaque]
pub(super) open spec fn rebalance_orphan_pull_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let before = pre.thrd_mp.spec_index(thrd_ptr);
    let after = post.thrd_mp.spec_index(thrd_ptr);
    let scheduler_before = pre.sched_mp.spec_index(sched_ptr);
    let scheduler_after = post.sched_mp.spec_index(sched_ptr);
    let node = before.view().sched_linkedlist_node.addr();
    &&& post == (KernelK { thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& after.is_init() == before.is_init()
    &&& after.view_rodata() == before.view_rodata()
    &&& after.view_ghost() == before.view_ghost()
    &&& after.being_killed() == before.being_killed()
    &&& after.locking_thread() == before.locking_thread()
    &&& after.view() == (Thread { state: ThreadState::SCHEDULED { cpu_id }, ..before.view() })
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr)
    &&& scheduler_after.owning_ctn == scheduler_before.owning_ctn
    &&& forall|c: CpuId| #![trigger scheduler_after.shards.spec_index(c)]
        index_valid(NUM_CPUS, c) && c != victim_cpu_id && c != cpu_id ==> scheduler_after.shards.spec_index(c) == scheduler_before.shards.spec_index(c)
    &&& forall|c: CpuId| #![trigger scheduler_after.shards.spec_index(c)] index_valid(NUM_CPUS, c) && (c == victim_cpu_id || c == cpu_id) ==> {
        let shard_before = scheduler_before.shards.spec_index(c).view();
        let shard_after = scheduler_after.shards.spec_index(c).view();
        &&& shard_after.is_init() == shard_before.is_init()
        &&& shard_after.view_rodata() == shard_before.view_rodata()
        &&& shard_after.view_ghost() == shard_before.view_ghost()
        &&& shard_after.being_killed() == shard_before.being_killed()
        &&& shard_after.locking_thread() == shard_before.locking_thread()
    }
    &&& scheduler_after.shard(victim_cpu_id).queue.view() == scheduler_before.shard(victim_cpu_id).queue.view().skip(1)
    &&& scheduler_after.shard(victim_cpu_id).queue.map() == scheduler_before.shard(victim_cpu_id).queue.map().remove(node)
    &&& scheduler_after.shard(victim_cpu_id).queue.dom() == scheduler_before.shard(victim_cpu_id).queue.dom().remove(node)
    &&& scheduler_after.shard(cpu_id).queue.view() == scheduler_before.shard(cpu_id).queue.view().push(thrd_ptr)
    &&& scheduler_after.shard(cpu_id).queue.map() == scheduler_before.shard(cpu_id).queue.map().insert(node, thrd_ptr)
    &&& scheduler_after.shard(cpu_id).queue.dom() == scheduler_before.shard(cpu_id).queue.dom().insert(node)
}

/// User-visible precondition of the orphan pull step on `cpu_id`: the non-Off cpu is unlocked, and the head of the
/// first orphan shard at or after `cursor` is live, unlocked, and queued on that shard.
#[verifier::opaque]
pub open spec fn rebalance_orphan_pull_step_pre(old_u: KernelU, cpu_id: CpuId, cursor: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let queues = old_u.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
    let victim_cpu_id = orphan_victim(old_u, cpu.owning_ctn, cursor, cpu_id)->Some_0;
    let victim_queue = queues.spec_index(victim_cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(victim_queue.spec_index(0));
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& !(cpu.state is Off)
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& orphan_victim(old_u, cpu.owning_ctn, cursor, cpu_id) is Some
    &&& victim_queue.len() > 0
    &&& old_u.thrd_mp.dom().contains(victim_queue.spec_index(0))
    &&& thread.lock_state is Unlocked
    &&& !thread.being_killed
    &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& thread.owning_ctn == cpu.owning_ctn
}

/// User-visible orphan pull step: the head of the first orphan shard at or after `cursor` moves to the tail of shard
/// `cpu_id`.
pub open spec fn rebalance_orphan_pull_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, cursor: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let queues = old_u.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
    let victim_cpu_id = orphan_victim(old_u, cpu.owning_ctn, cursor, cpu_id)->Some_0;
    kernel_u_rebalance_orphan_pull_changed(old_u, new_u, cpu_id, victim_cpu_id, queues.spec_index(victim_cpu_id as int).spec_index(0))
}

/// Complete trace of one `rebalance_orphan_pull` call: the single orphan pull step when a thread was pulled; otherwise no step and
/// an unchanged state.
#[verifier::opaque]
pub open spec fn rebalance_orphan_pull_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, cursor: CpuId, pulled: bool) -> bool {
    if pulled {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& rebalance_orphan_pull_step_pre(pre, cpu_id, cursor)
        &&& rebalance_orphan_pull_step(pre, post, cpu_id, cursor)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}
}
