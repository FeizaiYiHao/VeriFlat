//! The world steps that push onto or pop from a run queue: each keeps the run-queue invariant and the cpu frame and does to
//! a waiting thread what `waiting_step` says (`run_steps` joins them with the steps that touch no run queue).
use vstd::prelude::*;
use crate::*;
use crate::run_queue::*;
use crate::family_new_thread::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;
use crate::family_new_process::*;
use crate::kill_own::kill_reclaim_label_implies_reclaim_step;
use veriflat_map_4k::*;
use veriflat_syscall_new_thread::syscall_new_thread::syscall_new_thread_spec::*;
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use crate::family_new_container::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_reply_spec::*};

verus! {
/// A step that pushes `n` at the tail of shard `s` of container `c0` and makes `n` SCHEDULED there, `n` not waiting before;
/// every other thread keeps what scheduling reads.
pub open spec fn push_shape(u: KernelU, u2: KernelU, c0: RwLockContainerPtr, s: CpuId, n: RwLockThreadPtr) -> bool {
    &&& index_valid(NUM_CPUS, s) && u.ctn_mp.dom().contains(c0)
    &&& u2.ctn_mp.dom() =~= u.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c].run_queues
        == if c == c0 { u.ctn_mp[c0].run_queues.update(s as int, u.ctn_mp[c0].run_queues[s as int].push(n)) } else { u.ctn_mp[c].run_queues }
    &&& u2.thrd_mp.dom().contains(n) && !waiting(u, n)
    &&& u2.thrd_mp[n].state == (ThreadState::SCHEDULED { cpu_id: s }) && u2.thrd_mp[n].owning_ctn == c0 && index_valid(NUM_CPUS, u2.thrd_mp[n].last_cpu)
    &&& forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) && x != n ==> u.thrd_mp.dom().contains(x)
        && (u2.thrd_mp[x].state == u.thrd_mp[x].state || !(u.thrd_mp[x].state is SCHEDULED) && !(u2.thrd_mp[x].state is SCHEDULED))
        && u2.thrd_mp[x].being_killed == u.thrd_mp[x].being_killed
        && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn && u2.thrd_mp[x].last_cpu == u.thrd_mp[x].last_cpu
    &&& forall|x: RwLockThreadPtr| #![trigger u.thrd_mp[x]] u.thrd_mp.dom().contains(x) ==> u2.thrd_mp.dom().contains(x)
}

/// A push keeps the run-queue invariant and leaves every waiting thread where it was.
proof fn push_shape_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, c0: RwLockContainerPtr, s: CpuId, n: RwLockThreadPtr, t: RwLockThreadPtr)
    requires queue_inv(u), push_shape(u, u2, c0, s, n), !(l is Schedule || l is RebalancePull || l is OrphanPull),
    ensures queue_inv(u2), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    reveal(queue_inv);
    let q = u.ctn_mp[c0].run_queues[s as int];
    assert(u.ctn_mp[c0].run_queues.len() == NUM_CPUS);
    assert(u2.ctn_mp[c0].run_queues[s as int] == q.push(n));
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        if x == n { assert(q.push(n)[q.len() as int] == n); } else {
            assert(u2.thrd_mp.dom().contains(x));
            assert(u.thrd_mp.dom().contains(x));
            assert(u2.thrd_mp[x].state == u.thrd_mp[x].state || !(u.thrd_mp[x].state is SCHEDULED) && !(u2.thrd_mp[x].state is SCHEDULED));
            assert(waiting(u, x));
            assert(queued(u, x));
            assert(u.ctn_mp[ctn_of(u, x)].run_queues.len() == NUM_CPUS);
            if ctn_of(u, x) == c0 && shard_of(u, x) == s { push_implies_seq_pos_kept(q, x, n); }
        }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies index_valid(NUM_CPUS, u2.thrd_mp[x].last_cpu) by {
        if x != n { assert(index_valid(NUM_CPUS, u.thrd_mp[x].last_cpu)); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].run_queues.len() == NUM_CPUS by {
        assert(u.ctn_mp[c].run_queues.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(t != n && u2.thrd_mp.dom().contains(t) && waiting(u2, t));
        assert(queued(u, t));
        assert(u.ctn_mp[ctn_of(u, t)].run_queues.len() == NUM_CPUS);
        if ctn_of(u, t) == c0 && shard_of(u, t) == s { push_implies_seq_pos_kept(q, t, n); } else { assert(queue_of(u2, t) == queue_of(u, t)); }
    }
}

/// A pull of cpu `d` moving the live head `x` of shard `v` of its container to the tail of shard `d`.
pub open spec fn pull_shape(u: KernelU, u2: KernelU, d: CpuId, v: CpuId, x: RwLockThreadPtr) -> bool {
    let cpu = u.cpu_arr[d as int];
    let container = u.ctn_mp[cpu.owning_ctn];
    let queues = container.run_queues;
    let tx = u.thrd_mp[x];
    &&& index_valid(NUM_CPUS, d) && index_valid(NUM_CPUS, v) && v != d && !(cpu.state is Off) && u.cpu_arr.len() == NUM_CPUS
    &&& u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& queues[v as int].len() > 0 && queues[v as int][0] == x
    &&& u.thrd_mp.dom().contains(x) && !tx.being_killed && tx.state == (ThreadState::SCHEDULED { cpu_id: v }) && tx.owning_ctn == cpu.owning_ctn
    &&& u2 == (KernelU {
        ctn_mp: u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: queues.update(v as int, queues[v as int].skip(1)).update(d as int, queues[d as int].push(x)), ..container
        }),
        thrd_mp: u.thrd_mp.insert(x, ThreadU { state: ThreadState::SCHEDULED { cpu_id: d }, ..tx }),
        ..u
    })
}

/// A pull keeps the run-queue invariant and the cpu frame; a waiting thread other than the pulled head keeps its shard,
/// and the pulled head moves from the head of shard `v` to shard `d`.
proof fn pull_shape_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, v: CpuId, x: RwLockThreadPtr, t: RwLockThreadPtr)
    requires
        queue_inv(u), pull_shape(u, u2, d, v, x), l is RebalancePull || l is OrphanPull, pops_head(u, l, d, u.cpu_arr[d as int].owning_ctn, v), u.cpu_arr[d as int].lock_state is Unlocked,
        l is RebalancePull ==> u.ctn_mp[u.cpu_arr[d as int].owning_ctn].run_queues[d as int].len() == 0,
        l is OrphanPull ==> !cpu_serves_container(u, u.cpu_arr[d as int].owning_ctn, v),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    reveal(queue_inv);
    let c0 = u.cpu_arr[d as int].owning_ctn;
    let queues = u.ctn_mp[c0].run_queues;
    let qv = queues[v as int];
    let qd = queues[d as int];
    assert(queues.len() == NUM_CPUS);
    assert(u2.ctn_mp[c0].run_queues[v as int] == qv.skip(1));
    assert(u2.ctn_mp[c0].run_queues[d as int] == qd.push(x));
    assert forall|y: RwLockThreadPtr| #![trigger waiting(u2, y)] waiting(u2, y) implies queued(u2, y) by {
        if y == x { assert(qd.push(x)[qd.len() as int] == x); } else {
            assert(u2.thrd_mp[y] == u.thrd_mp[y]);
            assert(waiting(u, y));
            assert(queued(u, y));
            assert(u.ctn_mp[ctn_of(u, y)].run_queues.len() == NUM_CPUS);
            if ctn_of(u, y) == c0 && shard_of(u, y) == v { skip_head_implies_seq_pos_lowered(qv, y); }
            else if ctn_of(u, y) == c0 && shard_of(u, y) == d { push_implies_seq_pos_kept(qd, y, x); }
        }
    };
    assert forall|y: RwLockThreadPtr| #![trigger u2.thrd_mp[y]] u2.thrd_mp.dom().contains(y) implies index_valid(NUM_CPUS, u2.thrd_mp[y].last_cpu) by {
        assert(index_valid(NUM_CPUS, u.thrd_mp[y].last_cpu));
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].run_queues.len() == NUM_CPUS by {
        assert(u.ctn_mp[c].run_queues.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(queued(u, t));
        assert(u.ctn_mp[ctn_of(u, t)].run_queues.len() == NUM_CPUS);
        if t == x {
            first_at_implies_seq_pos(qv, t, 0);
            assert(queue_of(u2, t) == qd.push(x));
            assert(qd.push(x)[qd.len() as int] == x);
            contains_implies_seq_pos_facts(qd.push(x), t);
        } else if ctn_of(u, t) == c0 && shard_of(u, t) == v {
            skip_head_implies_seq_pos_lowered(qv, t);
        } else if ctn_of(u, t) == c0 && shard_of(u, t) == d {
            push_implies_seq_pos_kept(qd, t, x);
        } else {
            assert(queue_of(u2, t) == queue_of(u, t));
        }
    }
}

/// A switch keeps the run-queue invariant and the cpu frame; the head of the cpu's shard runs and every other waiting
/// thread keeps its shard.
pub(crate) proof fn schedule_implies_run_step(u: KernelU, u2: KernelU, fp: Option<Pcid>, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::Schedule { flushed_pcid: fp }, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::Schedule { flushed_pcid: fp }, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::Schedule { flushed_pcid: fp }, d, t),
{
    reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    let cpu = u.cpu_arr[d as int];
    let c0 = cpu.owning_ctn;
    let q = u.ctn_mp[c0].run_queues[d as int];
    let next = q[0];
    let prev = cpu.current_thrd;
    let q2 = match prev { Some(p) => q.skip(1).push(p), None => q.skip(1) };
    assert(u.ctn_mp[c0].run_queues.len() == NUM_CPUS);
    assert(u2.ctn_mp[c0].run_queues[d as int] == q2);
    if prev is Some {
        assert(u.thrd_mp[prev->Some_0].state == (ThreadState::RUNNING { cpu_id: d }));
        assert(u.thrd_mp[prev->Some_0].owning_ctn == c0);
    }
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        if prev == Some(x) { assert(q2[q2.len() - 1] == x); } else {
            assert(x != next);
            assert(u2.thrd_mp[x] == u.thrd_mp[x]);
            assert(waiting(u, x));
            assert(queued(u, x));
            assert(u.ctn_mp[ctn_of(u, x)].run_queues.len() == NUM_CPUS);
            if ctn_of(u, x) == c0 && shard_of(u, x) == d { switch_queue_implies_seq_pos_lowered(q, x, prev); }
        }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies index_valid(NUM_CPUS, u2.thrd_mp[x].last_cpu) by {
        if x != next { assert(index_valid(NUM_CPUS, u.thrd_mp[x].last_cpu)); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].run_queues.len() == NUM_CPUS by {
        assert(u.ctn_mp[c].run_queues.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(queued(u, t));
        assert(u.ctn_mp[ctn_of(u, t)].run_queues.len() == NUM_CPUS);
        if ctn_of(u, t) == c0 && shard_of(u, t) == d { contains_implies_seq_pos_facts(q, t); }
        if t != next {
            assert(prev != Some(t));
            assert(u2.thrd_mp[t] == u.thrd_mp[t]);
            if ctn_of(u, t) == c0 && shard_of(u, t) == d { switch_queue_implies_seq_pos_lowered(q, t, prev); } else { assert(queue_of(u2, t) == queue_of(u, t)); }
        }
    }
}

/// A rebalance pull keeps the run-queue invariant and the cpu frame.
pub(crate) proof fn rebalance_pull_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::RebalancePull, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::RebalancePull, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::RebalancePull, d, t),
{
    reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    let c0 = u.cpu_arr[d as int].owning_ctn;
    let queues = u.ctn_mp[c0].run_queues;
    let v = first_nonempty_shard(queues, 0, d)->Some_0;
    pull_shape_implies_run_step(u, u2, StepLabel::RebalancePull, d, v, queues[v as int][0], t);
}

/// An orphan pull keeps the run-queue invariant and the cpu frame.
pub(crate) proof fn orphan_pull_implies_run_step(u: KernelU, u2: KernelU, cursor: CpuId, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::OrphanPull { cursor }, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::OrphanPull { cursor }, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::OrphanPull { cursor }, d, t),
{
    reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    let c0 = u.cpu_arr[d as int].owning_ctn;
    let queues = u.ctn_mp[c0].run_queues;
    let v = orphan_victim(u, c0, cursor, d)->Some_0;
    pull_shape_implies_run_step(u, u2, StepLabel::OrphanPull { cursor }, d, v, queues[v as int][0], t);
}

/// The kill's dequeue keeps the run-queue invariant and the cpu frame: it removes its killed victim from the victim's shard.
pub(crate) proof fn kill_dequeue_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::KillProcessDequeueScheduled, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::KillProcessDequeueScheduled, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::KillProcessDequeueScheduled, d, t),
{
    reveal(kill_process_kill_scheduled_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    assert(u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d })) by { reveal(kill_process_middle_step_pre); };
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    let vt = u.thrd_mp[v];
    let c0 = vt.owning_ctn;
    let sh = vt.state->SCHEDULED_cpu_id;
    let queues = u.ctn_mp[c0].run_queues;
    assert(queues.len() == NUM_CPUS);
    assert(u2.ctn_mp[c0].run_queues == queues.update(sh as int, queues[sh as int].remove_value(v)));
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        assert(u2.thrd_mp.dom().contains(x));
        assert(x != v);
        assert(waiting(u, x));
        assert(queued(u, x));
        assert(u.ctn_mp[ctn_of(u, x)].run_queues.len() == NUM_CPUS);
        if ctn_of(u, x) == c0 && shard_of(u, x) == sh { remove_value_implies_seq_pos_kept_or_lowered(queues[sh as int], x, v); }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies index_valid(NUM_CPUS, u2.thrd_mp[x].last_cpu) by {
        assert(index_valid(NUM_CPUS, u.thrd_mp[x].last_cpu));
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].run_queues.len() == NUM_CPUS by {
        assert(u.ctn_mp[c].run_queues.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(t != v && u2.thrd_mp[t] == u.thrd_mp[t]);
        assert(queued(u, t));
        assert(u.ctn_mp[ctn_of(u, t)].run_queues.len() == NUM_CPUS);
        if ctn_of(u, t) == c0 && shard_of(u, t) == sh && index_valid(NUM_CPUS, sh) {
            remove_value_implies_seq_pos_kept_or_lowered(queues[sh as int], t, v);
        } else { assert(queue_of(u2, t) == queue_of(u, t)); }
    }
}

/// Thread creation pushes the new thread at the tail of the creating cpu's shard.
pub(crate) proof fn new_thread_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::NewThreadFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::NewThreadFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::NewThreadFinish, d, t),
{
    reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[d as int];
    let n = u2.prc_mp[cpu.current_prc->Some_0].owned_thrds.last();
    assert(push_shape(u, u2, cpu.owning_ctn, d, n));
    push_shape_implies_run_step(u, u2, StepLabel::NewThreadFinish, d, cpu.owning_ctn, d, n, t);
}

/// Process creation pushes the child's first thread at the tail of the creating cpu's shard.
pub(crate) proof fn new_process_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::NewProcessFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::NewProcessFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::NewProcessFinish, d, t),
{
    reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[d as int];
    let th = u.thrd_mp[cpu.current_thrd->Some_0];
    let child = th.syscall_progress->Some_0->Share4k_origin->NewProcess_0.child->Some_0;
    let n = u2.prc_mp[child].owned_thrds.last();
    assert(push_shape(u, u2, th.owning_ctn, d, n));
    push_shape_implies_run_step(u, u2, StepLabel::NewProcessFinish, d, th.owning_ctn, d, n, t);
}

/// The offline step requeues the running thread, if any, at the tail of the cpu's own shard.
pub(crate) proof fn offline_implies_run_step(u: KernelU, u2: KernelU, f: bool, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, u, u2, d),
    ensures
        queue_inv(u2), cpu_frame(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d),
        waiting(u, t) ==> waiting_step(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d, t),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(cpu_offline_check_go_off_step_pre); reveal(kernel_u_cpu_went_off); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    let cpu = u.cpu_arr[d as int];
    if cpu.current_thrd is Some {
        assert(push_shape(u, u2, cpu.owning_ctn, d, cpu.current_thrd->Some_0));
        push_shape_implies_run_step(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d, cpu.owning_ctn, d, cpu.current_thrd->Some_0, t);
    } else {
        assert(sched_frame(u, u2));
        sched_frame_implies_run_step(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d, t);
    }
}

/// A rendezvous wakes the endpoint's head onto the caller's shard, or for a cross-container peer onto its last cpu's shard.
pub(crate) proof fn rendezvous_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), l is IpcRendezvous, labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(ipc_rendezvous_step_pre); reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    assert(u.cpu_arr[d as int].lock_state is Unlocked) by { reveal(ipc_endpoint_at_entry); };
    let ep_idx = l->IpcRendezvous_channel_index;
    let caller = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = u.thrd_mp[caller].edp_descriptors[ep_idx as int]->Some_0;
    let peer = u.edp_mp[ep].queue[0];
    let pt = u.thrd_mp[peer];
    let wake = if pt.owning_ctn == u.thrd_mp[caller].owning_ctn { d } else { pt.last_cpu };
    assert(index_valid(NUM_CPUS, pt.last_cpu));
    assert(push_shape(u, u2, pt.owning_ctn, wake, peer));
    push_shape_implies_run_step(u, u2, l, d, pt.owning_ctn, wake, peer, t);
}

/// The endpoint transfer's finish schedules the peer as a rendezvous does.
pub(crate) proof fn ipc_endpoint_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::IpcEndpointFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::IpcEndpointFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::IpcEndpointFinish, d, t),
{
    reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let thrd = u.cpu_arr[d as int].current_thrd->Some_0;
    let peer = u.thrd_mp[thrd].syscall_progress->Some_0->IpcEndpoint_peer;
    let pt = u.thrd_mp[peer];
    let wake = if pt.owning_ctn == u.thrd_mp[thrd].owning_ctn { d } else { pt.last_cpu };
    assert(index_valid(NUM_CPUS, pt.last_cpu));
    assert(push_shape(u, u2, pt.owning_ctn, wake, peer));
    push_shape_implies_run_step(u, u2, StepLabel::IpcEndpointFinish, d, pt.owning_ctn, wake, peer, t);
}

/// The pages transfer's finish schedules the peer as a rendezvous does.
pub(crate) proof fn ipc_pages_finish_implies_run_step(u: KernelU, u2: KernelU, ep_idx: EndpointIdx, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::IpcPagesFinish { channel_index: ep_idx }, u, u2, d),
    ensures
        queue_inv(u2), cpu_frame(u, u2, StepLabel::IpcPagesFinish { channel_index: ep_idx }, d),
        waiting(u, t) ==> waiting_step(u, u2, StepLabel::IpcPagesFinish { channel_index: ep_idx }, d, t),
{
    reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let thrd = u.cpu_arr[d as int].current_thrd->Some_0;
    let peer = u.thrd_mp[thrd].syscall_progress->Some_0->IpcPages_peer;
    let pt = u.thrd_mp[peer];
    let wake = if pt.owning_ctn == u.thrd_mp[thrd].owning_ctn { d } else { pt.last_cpu };
    assert(index_valid(NUM_CPUS, pt.last_cpu));
    assert(push_shape(u, u2, pt.owning_ctn, wake, peer));
    push_shape_implies_run_step(u, u2, StepLabel::IpcPagesFinish { channel_index: ep_idx }, d, pt.owning_ctn, wake, peer, t);
}

/// A reply wakes the live caller onto the replying cpu's shard of the caller's container.
pub(crate) proof fn reply_wake_implies_run_step(u: KernelU, u2: KernelU, payload: IpcPayload, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::IpcReplyWake { payload }, u, u2, d),
    ensures
        queue_inv(u2), cpu_frame(u, u2, StepLabel::IpcReplyWake { payload }, d),
        waiting(u, t) ==> waiting_step(u, u2, StepLabel::IpcReplyWake { payload }, d, t),
{
    reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); reveal(queue_inv);
    let caller = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].caller->Some_0;
    push_shape_implies_run_step(u, u2, StepLabel::IpcReplyWake { payload }, d, u.thrd_mp[caller].owning_ctn, d, caller, t);
}

/// The exit's entry wakes a live caller onto the exiting cpu's shard of the caller's container.
pub(crate) proof fn exit_enter_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::ThreadExitEnter, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::ThreadExitEnter, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::ThreadExitEnter, d, t),
{
    reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let th = u.thrd_mp[td];
    if th.caller is Some && !(u.thrd_mp[th.caller->Some_0].state is DANGLING) {
        let caller = th.caller->Some_0;
        assert(caller != td);
        assert(push_shape(u, u2, u.thrd_mp[caller].owning_ctn, d, caller));
        push_shape_implies_run_step(u, u2, StepLabel::ThreadExitEnter, d, u.thrd_mp[caller].owning_ctn, d, caller, t);
    } else {
        assert(sched_frame(u, u2));
        sched_frame_implies_run_step(u, u2, StepLabel::ThreadExitEnter, d, t);
    }
}

/// The reclaim step of a kill or an exit that wakes the caller of a killed thread pushes it onto shard `d` of its container.
pub(crate) proof fn reclaim_caller_woken_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires
        kernel_u_ownership_wf(u), queue_inv(u), labeled_step(l, u, u2, d),
        l is KillProcessCallerWoken,
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    caller_woken_implies_cpu_frame(u, u2, l, d);
    assert(index_valid(NUM_CPUS, d) && kernel_u_killed_thread_caller_woken(u, u2, d)) by {
        kill_reclaim_label_implies_reclaim_step(u, u2, l, d); reveal(kill_process_middle_step_pre);
    };
    reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let woken = u.thrd_mp.dom().filter(|x: RwLockThreadPtr| u.thrd_mp[x].state is WAITING_REPLY && u2.thrd_mp[x].state is SCHEDULED);
    if woken =~= Set::<RwLockThreadPtr>::empty() { assert(woken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| woken.contains(c);
    assert(woken.contains(c));
    let caller = u.thrd_mp[c];
    let k = caller.callee->Some_0;
    assert(k != c);
    assert(u.ctn_mp.dom().contains(caller.owning_ctn));
    assert(index_valid(NUM_CPUS, u.thrd_mp[c].last_cpu));
    assert(push_shape(u, u2, caller.owning_ctn, d, c));
    push_shape_implies_run_step(u, u2, l, d, caller.owning_ctn, d, c, t);
}

/// The kill's cut of a waiting first thread from its live caller keeps the cpu frame.
pub(crate) proof fn kill_cut_woken_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), l is KillProcessDanglingCallerWoken,
    ensures cpu_frame(u, u2, l, d),
{
    reveal(kill_process_dangling_caller_woken_step); reveal(kill_process_middle_step_pre); reveal(kernel_u_thread_ownership_wf);
    let c = veriflat_noninterference::ni_kill_empty::kill_process_victim_caller(u, d);
    assert(u.ctn_mp.dom().contains(u.thrd_mp[c].owning_ctn));
}

/// The kill's cut of a waiting first thread from its live caller pushes the caller onto shard `d` of its container.
pub(crate) proof fn kill_cut_woken_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(l, u, u2, d), l is KillProcessDanglingCallerWoken,
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    kill_cut_woken_implies_cpu_frame(u, u2, l, d);
    reveal(kill_process_dangling_caller_woken_step); reveal(kill_process_middle_step_pre); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let c = veriflat_noninterference::ni_kill_empty::kill_process_victim_caller(u, d);
    let caller = u.thrd_mp[c];
    assert(u.ctn_mp.dom().contains(caller.owning_ctn));
    assert(index_valid(NUM_CPUS, u.thrd_mp[c].last_cpu));
    assert(push_shape(u, u2, caller.owning_ctn, d, c));
    push_shape_implies_run_step(u, u2, l, d, caller.owning_ctn, d, c, t);
}

/// Container creation pushes the root process's first thread at the tail of the creating cpu's shard of the child container.
pub(crate) proof fn new_container_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::NewContainerFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::NewContainerFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::NewContainerFinish, d, t),
{
    reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[d as int];
    let th = u.thrd_mp[cpu.current_thrd->Some_0];
    let child = th.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_ctn->Some_0;
    let root = u.ctn_mp[child].root_prc;
    let n = u2.prc_mp[root].owned_thrds.last();
    assert(push_shape(u, u2, child, d, n));
    push_shape_implies_run_step(u, u2, StepLabel::NewContainerFinish, d, child, d, n, t);
}

/// Retiring a container keeps the cpu frame: the container disappears, and no other changes but the killer's thread.
pub(crate) proof fn kc_retire_implies_cpu_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(StepLabel::KillContainerRetire, u, u2, d),
    ensures cpu_frame(u, u2, StepLabel::KillContainerRetire, d),
        forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c)
            ==> u.ctn_mp.dom().contains(c) && u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues,
        u2.thrd_mp.dom() == u.thrd_mp.dom(),
        forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u.thrd_mp.dom().contains(x) && x != u.cpu_arr[d as int].current_thrd->Some_0
            ==> u2.thrd_mp[x] == u.thrd_mp[x],
        u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].state is RUNNING,
        u2.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].state == u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].state,
        u2.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].last_cpu == u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].last_cpu,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_container_middle_step_pre); reveal(kill_container_retire_step);
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
}

/// Retiring a container keeps the run-queue invariant: no waiting thread lives in the retired container, which has no
/// process.
pub(crate) proof fn kc_retire_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::KillContainerRetire, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::KillContainerRetire, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::KillContainerRetire, d, t),
{
    kc_retire_implies_cpu_frame(u, u2, d);
    reveal(kill_container_retire_step); reveal(queue_inv);
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let tc = kill_container_target(u, d);
    let k = u.cpu_arr[d as int].current_thrd->Some_0;
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies ctn_of(u, x) != tc && u2.ctn_mp.dom().contains(ctn_of(u, x)) by {
        let p = u.thrd_mp[x].owning_prc;
        assert(u.prc_mp.dom().contains(p) && u.prc_mp[p].owning_ctn == ctn_of(u, x));
        assert(u.ctn_mp[ctn_of(u, x)].owned_prcs.contains(p));
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        assert(x != k);
        assert(waiting(u, x));
        assert(queued(u, x));
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies index_valid(NUM_CPUS, u2.thrd_mp[x].last_cpu) by {
        assert(index_valid(NUM_CPUS, u.thrd_mp[x].last_cpu));
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].run_queues.len() == NUM_CPUS by {
        assert(u.ctn_mp[c].run_queues.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(t != k && u2.thrd_mp[t] == u.thrd_mp[t]);
        assert(queue_of(u2, t) == queue_of(u, t));
    }
}

/// A reclaim step that wakes the caller of a killed thread keeps the cpu frame, whatever the run queues hold.
pub(crate) proof fn caller_woken_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessCallerWoken,
    ensures cpu_frame(u, u2, l, d),
{
    assert(index_valid(NUM_CPUS, d) && kernel_u_killed_thread_caller_woken(u, u2, d) && u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d })) by {
        kill_reclaim_label_implies_reclaim_step(u, u2, l, d); reveal(kill_process_middle_step_pre);
    };
    reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_thread_ownership_wf);
    let woken = u.thrd_mp.dom().filter(|x: RwLockThreadPtr| u.thrd_mp[x].state is WAITING_REPLY && u2.thrd_mp[x].state is SCHEDULED);
    if woken =~= Set::<RwLockThreadPtr>::empty() { assert(woken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| woken.contains(c);
    assert(woken.contains(c));
    assert(u.ctn_mp.dom().contains(u.thrd_mp[c].owning_ctn));
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress by {
        if t == c { assert(u2.thrd_mp[c].syscall_progress == u.thrd_mp[c].syscall_progress); }
    };
}
} // verus!
