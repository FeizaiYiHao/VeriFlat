//! What every world step does to the run queues, one lemma per family. Twelve labels touch a run queue or make a thread
//! wait (`sched_special`): the switch, the two pulls, the two thread creations, the offline step that requeues the running
//! thread, the IPC rendezvous that wakes the queue head, the reply that wakes the caller, the kill's dequeue of a scheduled
//! victim, the exit's entry that wakes the caller, and the kill's and the exit's reclaim step that wakes the caller of a
//! killed thread. Every other world step has the scheduling frame. Every world step
//! has the cpu frame.
use vstd::prelude::*;
use crate::*;
use crate::run_queue::*;
use crate::frame::*;
use crate::world::*;
use crate::family_traced::*;
use crate::trace::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_schedule::*;
use crate::family_env::*;
use crate::family_split_merge::*;
use crate::family_kill::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_offline::*;
use crate::family_ipc::*;
use crate::reclaim::*;
use crate::kill_own::kill_reclaim_label_implies_reclaim_step;
use crate::exit_own::exit_reclaim_label_implies_reclaim_step;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::share_mapping_4k_spec::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_hotplug_spec::*, syscall_cpu_offline_check_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use crate::family_call_reply::*;
use crate::family_map_1g::*;
use crate::family_pci_bar::*;
use crate::family_map_2m::*;
use crate::family_iommu::*;
use crate::family_new_container::*;
use crate::family_reply_dangling::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use crate::family_unmap_caller::*;
use crate::family_ipc_endpoint::*;
use crate::family_share_caller::*;
use crate::family_ipc_pages::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*};

verus! {
/// The labels that touch a run queue or make a thread wait.
pub open spec fn sched_special(l: StepLabel) -> bool {
    ||| l is Schedule || l is RebalancePull || l is OrphanPull || l is NewThreadFinish || l is NewProcessFinish || l is CpuOfflineCheck
    ||| l is IpcRendezvous || l is IpcReplyWake || l is KillProcessDequeueScheduled || l is ThreadExitEnter
    ||| l is KillProcessCallerWoken || l is ThreadExitCallerWoken
}

/// A step that pushes `n` at the tail of shard `s` of container `c0` and makes `n` SCHEDULED there, `n` not waiting before;
/// every other thread keeps what scheduling reads.
pub open spec fn push_shape(u: KernelU, u2: KernelU, c0: RwLockContainerPtr, s: CpuId, n: RwLockThreadPtr) -> bool {
    &&& index_valid(NUM_CPUS, s) && u.container_map.dom().contains(c0)
    &&& u2.container_map.dom() =~= u.container_map.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) ==> u2.container_map[c].scheduler
        == if c == c0 { u.container_map[c0].scheduler.update(s as int, u.container_map[c0].scheduler[s as int].push(n)) } else { u.container_map[c].scheduler }
    &&& u2.thread_map.dom().contains(n) && !waiting(u, n)
    &&& u2.thread_map[n].state == (ThreadState::SCHEDULED { cpu_id: s }) && u2.thread_map[n].owning_container == c0 && index_valid(NUM_CPUS, u2.thread_map[n].last_cpu)
    &&& forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) && x != n ==> u.thread_map.dom().contains(x)
        && u2.thread_map[x].state == u.thread_map[x].state && u2.thread_map[x].killed == u.thread_map[x].killed
        && u2.thread_map[x].owning_container == u.thread_map[x].owning_container && u2.thread_map[x].last_cpu == u.thread_map[x].last_cpu
    &&& forall|x: RwLockThreadPtr| #![trigger u.thread_map[x]] u.thread_map.dom().contains(x) ==> u2.thread_map.dom().contains(x)
}

/// A push keeps the run-queue invariant and leaves every waiting thread where it was.
proof fn push_shape_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, c0: RwLockContainerPtr, s: CpuId, n: RwLockThreadPtr, t: RwLockThreadPtr)
    requires queue_inv(u), push_shape(u, u2, c0, s, n), !(l is Schedule || l is RebalancePull || l is OrphanPull),
    ensures queue_inv(u2), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    reveal(queue_inv);
    let q = u.container_map[c0].scheduler[s as int];
    assert(u.container_map[c0].scheduler.len() == NUM_CPUS);
    assert(u2.container_map[c0].scheduler[s as int] == q.push(n));
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        if x == n { assert(q.push(n)[q.len() as int] == n); } else {
            assert(u2.thread_map.dom().contains(x));
            assert(u.thread_map.dom().contains(x));
            assert(u2.thread_map[x].state == u.thread_map[x].state);
            assert(waiting(u, x));
            assert(queued(u, x));
            assert(u.container_map[ctn_of(u, x)].scheduler.len() == NUM_CPUS);
            if ctn_of(u, x) == c0 && shard_of(u, x) == s { push_implies_seq_pos_kept(q, x, n); }
        }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies index_valid(NUM_CPUS, u2.thread_map[x].last_cpu) by {
        if x != n { assert(index_valid(NUM_CPUS, u.thread_map[x].last_cpu)); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u2.container_map.dom().contains(c) implies u2.container_map[c].scheduler.len() == NUM_CPUS by {
        assert(u.container_map[c].scheduler.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(t != n && u2.thread_map.dom().contains(t) && waiting(u2, t));
        assert(queued(u, t));
        assert(u.container_map[ctn_of(u, t)].scheduler.len() == NUM_CPUS);
        if ctn_of(u, t) == c0 && shard_of(u, t) == s { push_implies_seq_pos_kept(q, t, n); } else { assert(queue_of(u2, t) == queue_of(u, t)); }
    }
}

/// A pull of cpu `d` moving the live head `x` of shard `v` of its container to the tail of shard `d`.
pub open spec fn pull_shape(u: KernelU, u2: KernelU, d: CpuId, v: CpuId, x: RwLockThreadPtr) -> bool {
    let cpu = u.cpu_array[d as int];
    let container = u.container_map[cpu.owning_container];
    let queues = container.scheduler;
    let tx = u.thread_map[x];
    &&& index_valid(NUM_CPUS, d) && index_valid(NUM_CPUS, v) && v != d && !(cpu.state is Off) && u.cpu_array.len() == NUM_CPUS
    &&& u.container_map.dom().contains(cpu.owning_container)
    &&& queues[v as int].len() > 0 && queues[v as int][0] == x
    &&& u.thread_map.dom().contains(x) && !tx.killed && tx.state == (ThreadState::SCHEDULED { cpu_id: v }) && tx.owning_container == cpu.owning_container
    &&& u2 == (KernelU {
        container_map: u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: queues.update(v as int, queues[v as int].skip(1)).update(d as int, queues[d as int].push(x)), ..container
        }),
        thread_map: u.thread_map.insert(x, ThreadU { state: ThreadState::SCHEDULED { cpu_id: d }, ..tx }),
        ..u
    })
}

/// A pull keeps the run-queue invariant and the cpu frame; a waiting thread other than the pulled head keeps its shard,
/// and the pulled head moves from the head of shard `v` to shard `d`.
proof fn pull_shape_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, v: CpuId, x: RwLockThreadPtr, t: RwLockThreadPtr)
    requires
        queue_inv(u), pull_shape(u, u2, d, v, x), l is RebalancePull || l is OrphanPull, pops_head(u, l, d, u.cpu_array[d as int].owning_container, v),
        l is RebalancePull ==> u.container_map[u.cpu_array[d as int].owning_container].scheduler[d as int].len() == 0,
        l is OrphanPull ==> !cpu_serves_container(u, u.cpu_array[d as int].owning_container, v),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    reveal(queue_inv);
    let c0 = u.cpu_array[d as int].owning_container;
    let queues = u.container_map[c0].scheduler;
    let qv = queues[v as int];
    let qd = queues[d as int];
    assert(queues.len() == NUM_CPUS);
    assert(u2.container_map[c0].scheduler[v as int] == qv.skip(1));
    assert(u2.container_map[c0].scheduler[d as int] == qd.push(x));
    assert forall|y: RwLockThreadPtr| #![trigger waiting(u2, y)] waiting(u2, y) implies queued(u2, y) by {
        if y == x { assert(qd.push(x)[qd.len() as int] == x); } else {
            assert(u2.thread_map[y] == u.thread_map[y]);
            assert(waiting(u, y));
            assert(queued(u, y));
            assert(u.container_map[ctn_of(u, y)].scheduler.len() == NUM_CPUS);
            if ctn_of(u, y) == c0 && shard_of(u, y) == v { skip_head_implies_seq_pos_lowered(qv, y); }
            else if ctn_of(u, y) == c0 && shard_of(u, y) == d { push_implies_seq_pos_kept(qd, y, x); }
        }
    };
    assert forall|y: RwLockThreadPtr| #![trigger u2.thread_map[y]] u2.thread_map.dom().contains(y) implies index_valid(NUM_CPUS, u2.thread_map[y].last_cpu) by {
        assert(index_valid(NUM_CPUS, u.thread_map[y].last_cpu));
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u2.container_map.dom().contains(c) implies u2.container_map[c].scheduler.len() == NUM_CPUS by {
        assert(u.container_map[c].scheduler.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(queued(u, t));
        assert(u.container_map[ctn_of(u, t)].scheduler.len() == NUM_CPUS);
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
proof fn schedule_implies_run_step(u: KernelU, u2: KernelU, fp: Option<Pcid>, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::Schedule { flushed_pcid: fp }, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::Schedule { flushed_pcid: fp }, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::Schedule { flushed_pcid: fp }, d, t),
{
    reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    let cpu = u.cpu_array[d as int];
    let c0 = cpu.owning_container;
    let q = u.container_map[c0].scheduler[d as int];
    let next = q[0];
    let prev = cpu.current_thread;
    let q2 = match prev { Some(p) => q.skip(1).push(p), None => q.skip(1) };
    assert(u.container_map[c0].scheduler.len() == NUM_CPUS);
    assert(u2.container_map[c0].scheduler[d as int] == q2);
    if prev is Some {
        assert(u.thread_map[prev->Some_0].state == (ThreadState::RUNNING { cpu_id: d }));
        assert(u.thread_map[prev->Some_0].owning_container == c0);
    }
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        if prev == Some(x) { assert(q2[q2.len() - 1] == x); } else {
            assert(x != next);
            assert(u2.thread_map[x] == u.thread_map[x]);
            assert(waiting(u, x));
            assert(queued(u, x));
            assert(u.container_map[ctn_of(u, x)].scheduler.len() == NUM_CPUS);
            if ctn_of(u, x) == c0 && shard_of(u, x) == d { switch_queue_implies_seq_pos_lowered(q, x, prev); }
        }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies index_valid(NUM_CPUS, u2.thread_map[x].last_cpu) by {
        if x != next { assert(index_valid(NUM_CPUS, u.thread_map[x].last_cpu)); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u2.container_map.dom().contains(c) implies u2.container_map[c].scheduler.len() == NUM_CPUS by {
        assert(u.container_map[c].scheduler.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(queued(u, t));
        assert(u.container_map[ctn_of(u, t)].scheduler.len() == NUM_CPUS);
        if ctn_of(u, t) == c0 && shard_of(u, t) == d { contains_implies_seq_pos_facts(q, t); }
        if t != next {
            assert(prev != Some(t));
            assert(u2.thread_map[t] == u.thread_map[t]);
            if ctn_of(u, t) == c0 && shard_of(u, t) == d { switch_queue_implies_seq_pos_lowered(q, t, prev); } else { assert(queue_of(u2, t) == queue_of(u, t)); }
        }
    }
}

/// A rebalance pull keeps the run-queue invariant and the cpu frame.
proof fn rebalance_pull_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::RebalancePull, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::RebalancePull, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::RebalancePull, d, t),
{
    reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    let c0 = u.cpu_array[d as int].owning_container;
    let queues = u.container_map[c0].scheduler;
    let v = first_nonempty_shard(queues, 0, d)->Some_0;
    pull_shape_implies_run_step(u, u2, StepLabel::RebalancePull, d, v, queues[v as int][0], t);
}

/// An orphan pull keeps the run-queue invariant and the cpu frame.
proof fn orphan_pull_implies_run_step(u: KernelU, u2: KernelU, cursor: CpuId, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::OrphanPull { cursor }, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::OrphanPull { cursor }, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::OrphanPull { cursor }, d, t),
{
    reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    let c0 = u.cpu_array[d as int].owning_container;
    let queues = u.container_map[c0].scheduler;
    let v = orphan_victim(u, c0, cursor, d)->Some_0;
    pull_shape_implies_run_step(u, u2, StepLabel::OrphanPull { cursor }, d, v, queues[v as int][0], t);
}

/// The kill's dequeue keeps the run-queue invariant and the cpu frame: it removes its killed victim from the victim's shard.
proof fn kill_dequeue_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::KillProcessDequeueScheduled, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::KillProcessDequeueScheduled, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::KillProcessDequeueScheduled, d, t),
{
    reveal(kill_process_kill_scheduled_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    let v = kill_process_stage(u, d)->Thread_thread;
    let vt = u.thread_map[v];
    let c0 = vt.owning_container;
    let sh = vt.state->SCHEDULED_cpu_id;
    let queues = u.container_map[c0].scheduler;
    assert(queues.len() == NUM_CPUS);
    assert(u2.container_map[c0].scheduler == queues.update(sh as int, queues[sh as int].remove_value(v)));
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        assert(u2.thread_map.dom().contains(x));
        assert(x != v);
        assert(waiting(u, x));
        assert(queued(u, x));
        assert(u.container_map[ctn_of(u, x)].scheduler.len() == NUM_CPUS);
        if ctn_of(u, x) == c0 && shard_of(u, x) == sh { remove_value_implies_seq_pos_kept_or_lowered(queues[sh as int], x, v); }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies index_valid(NUM_CPUS, u2.thread_map[x].last_cpu) by {
        assert(index_valid(NUM_CPUS, u.thread_map[x].last_cpu));
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u2.container_map.dom().contains(c) implies u2.container_map[c].scheduler.len() == NUM_CPUS by {
        assert(u.container_map[c].scheduler.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(t != v && u2.thread_map[t] == u.thread_map[t]);
        assert(queued(u, t));
        assert(u.container_map[ctn_of(u, t)].scheduler.len() == NUM_CPUS);
        if ctn_of(u, t) == c0 && shard_of(u, t) == sh && index_valid(NUM_CPUS, sh) {
            remove_value_implies_seq_pos_kept_or_lowered(queues[sh as int], t, v);
        } else { assert(queue_of(u2, t) == queue_of(u, t)); }
    }
}

/// Thread creation pushes the new thread at the tail of the creating cpu's shard.
proof fn new_thread_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::NewThreadFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::NewThreadFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::NewThreadFinish, d, t),
{
    reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_array[d as int];
    let n = u2.process_map[cpu.current_process->Some_0].owned_threads.last();
    assert(push_shape(u, u2, cpu.owning_container, d, n));
    push_shape_implies_run_step(u, u2, StepLabel::NewThreadFinish, d, cpu.owning_container, d, n, t);
}

/// Process creation pushes the child's first thread at the tail of the creating cpu's shard.
proof fn new_process_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::NewProcessFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::NewProcessFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::NewProcessFinish, d, t),
{
    reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_array[d as int];
    let th = u.thread_map[cpu.current_thread->Some_0];
    let child = th.syscall_progress->Some_0->Share4k_origin->NewProcess_0.child->Some_0;
    let n = u2.process_map[child].owned_threads.last();
    assert(push_shape(u, u2, th.owning_container, d, n));
    push_shape_implies_run_step(u, u2, StepLabel::NewProcessFinish, d, th.owning_container, d, n, t);
}

/// The offline step requeues the running thread, if any, at the tail of the cpu's own shard.
proof fn offline_implies_run_step(u: KernelU, u2: KernelU, f: bool, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, u, u2, d),
    ensures
        queue_inv(u2), cpu_frame(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d),
        waiting(u, t) ==> waiting_step(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d, t),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(cpu_offline_check_go_off_step_pre); reveal(kernel_u_cpu_went_off); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    let cpu = u.cpu_array[d as int];
    if cpu.current_thread is Some {
        assert(push_shape(u, u2, cpu.owning_container, d, cpu.current_thread->Some_0));
        push_shape_implies_run_step(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d, cpu.owning_container, d, cpu.current_thread->Some_0, t);
    } else {
        assert(sched_frame(u, u2));
        sched_frame_implies_run_step(u, u2, StepLabel::CpuOfflineCheck { flushed_default_pcid: f }, d, t);
    }
}

/// A rendezvous wakes the endpoint's head onto the caller's shard, or for a cross-container peer onto its last cpu's shard.
proof fn rendezvous_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), l is IpcRendezvous, labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(ipc_rendezvous_step_pre); reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_cpu_ownership_wf); reveal(queue_inv);
    let ep_idx = l->IpcRendezvous_channel_index;
    let caller = u.cpu_array[d as int].current_thread->Some_0;
    let ep = u.thread_map[caller].endpoint_descriptors[ep_idx as int]->Some_0;
    let peer = u.endpoint_map[ep].queue[0];
    let pt = u.thread_map[peer];
    let wake = if pt.owning_container == u.thread_map[caller].owning_container { d } else { pt.last_cpu };
    assert(index_valid(NUM_CPUS, pt.last_cpu));
    assert(push_shape(u, u2, pt.owning_container, wake, peer));
    push_shape_implies_run_step(u, u2, l, d, pt.owning_container, wake, peer, t);
}

/// The endpoint transfer's finish schedules the peer as a rendezvous does.
proof fn ipc_endpoint_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::IpcEndpointFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::IpcEndpointFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::IpcEndpointFinish, d, t),
{
    reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let thrd = u.cpu_array[d as int].current_thread->Some_0;
    let peer = u.thread_map[thrd].syscall_progress->Some_0->IpcEndpoint_peer;
    let pt = u.thread_map[peer];
    let wake = if pt.owning_container == u.thread_map[thrd].owning_container { d } else { pt.last_cpu };
    assert(index_valid(NUM_CPUS, pt.last_cpu));
    assert(push_shape(u, u2, pt.owning_container, wake, peer));
    push_shape_implies_run_step(u, u2, StepLabel::IpcEndpointFinish, d, pt.owning_container, wake, peer, t);
}

/// The pages transfer's finish schedules the peer as a rendezvous does.
proof fn ipc_pages_finish_implies_run_step(u: KernelU, u2: KernelU, ep_idx: EndpointIdx, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::IpcPagesFinish { channel_index: ep_idx }, u, u2, d),
    ensures
        queue_inv(u2), cpu_frame(u, u2, StepLabel::IpcPagesFinish { channel_index: ep_idx }, d),
        waiting(u, t) ==> waiting_step(u, u2, StepLabel::IpcPagesFinish { channel_index: ep_idx }, d, t),
{
    reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let thrd = u.cpu_array[d as int].current_thread->Some_0;
    let peer = u.thread_map[thrd].syscall_progress->Some_0->IpcPages_peer;
    let pt = u.thread_map[peer];
    let wake = if pt.owning_container == u.thread_map[thrd].owning_container { d } else { pt.last_cpu };
    assert(index_valid(NUM_CPUS, pt.last_cpu));
    assert(push_shape(u, u2, pt.owning_container, wake, peer));
    push_shape_implies_run_step(u, u2, StepLabel::IpcPagesFinish { channel_index: ep_idx }, d, pt.owning_container, wake, peer, t);
}

/// The endpoint transfer's transit takes the queue head into transit and touches no run queue.
proof fn ipc_endpoint_transit_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), ipc_endpoint_label(l), !(l is IpcEndpointFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcEndpointTransit { channel_index, waiting_state, payload_index } => {
            reveal(ipc_endpoint_transit_step_pre); reveal(ipc_endpoint_transit_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
            let thrd = u.cpu_array[d as int].current_thread->Some_0;
            let peer = u.endpoint_map[u.thread_map[thrd].endpoint_descriptors[channel_index as int]->Some_0].queue[0];
            assert(u.thread_map[thrd].state == (ThreadState::RUNNING { cpu_id: d }));
            assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
                implies waiting(u, x) && u2.thread_map[x].state == u.thread_map[x].state && u2.thread_map[x].owning_container == u.thread_map[x].owning_container by {
                assert(x != peer && x != thrd);
            };
            assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by { assert(x != peer && x != thrd); };
        },
        _ => {},
    }
}

/// A reply wakes the live caller onto the replying cpu's shard of the caller's container.
proof fn reply_wake_implies_run_step(u: KernelU, u2: KernelU, payload: IpcPayload, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::IpcReplyWake { payload }, u, u2, d),
    ensures
        queue_inv(u2), cpu_frame(u, u2, StepLabel::IpcReplyWake { payload }, d),
        waiting(u, t) ==> waiting_step(u, u2, StepLabel::IpcReplyWake { payload }, d, t),
{
    reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); reveal(queue_inv);
    let caller = u.thread_map[u.cpu_array[d as int].current_thread->Some_0].caller->Some_0;
    push_shape_implies_run_step(u, u2, StepLabel::IpcReplyWake { payload }, d, u.thread_map[caller].owning_container, d, caller, t);
}

/// The exit's entry wakes a live caller onto the exiting cpu's shard of the caller's container.
proof fn exit_enter_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::ThreadExitEnter, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::ThreadExitEnter, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::ThreadExitEnter, d, t),
{
    reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let td = u.cpu_array[d as int].current_thread->Some_0;
    let th = u.thread_map[td];
    if th.caller is Some && !(u.thread_map[th.caller->Some_0].state is DANGLING) {
        let caller = th.caller->Some_0;
        assert(caller != td);
        assert(push_shape(u, u2, u.thread_map[caller].owning_container, d, caller));
        push_shape_implies_run_step(u, u2, StepLabel::ThreadExitEnter, d, u.thread_map[caller].owning_container, d, caller, t);
    } else {
        assert(sched_frame(u, u2));
        sched_frame_implies_run_step(u, u2, StepLabel::ThreadExitEnter, d, t);
    }
}

/// The reclaim step of a kill or an exit that wakes the caller of a killed thread pushes it onto shard `d` of its container.
proof fn reclaim_caller_woken_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires
        kernel_u_ownership_wf(u), queue_inv(u), labeled_step(l, u, u2, d),
        l is KillProcessCallerWoken || l is ThreadExitCallerWoken || l is IpcReplyDanglingReclaimed && kernel_u_killed_thread_caller_woken(u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    caller_woken_implies_cpu_frame(u, u2, l, d);
    assert(index_valid(NUM_CPUS, d) && kernel_u_killed_thread_caller_woken(u, u2, d)) by {
        if l is KillProcessCallerWoken { kill_reclaim_label_implies_reclaim_step(u, u2, l, d); reveal(kill_process_middle_step_pre); }
        else if l is ThreadExitCallerWoken { exit_reclaim_label_implies_reclaim_step(u, u2, l, d); reveal(thread_exit_drop_step_pre); }
        else { reply_dangling_reclaimed_implies_reclaim_step(u, u2, d); }
    };
    reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_thread_ownership_wf); reveal(queue_inv);
    let woken = u.thread_map.dom().filter(|x: RwLockThreadPtr| u.thread_map[x].state is WAITING_REPLY && u2.thread_map[x].state is SCHEDULED);
    if woken =~= Set::<RwLockThreadPtr>::empty() { assert(woken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| woken.contains(c);
    assert(woken.contains(c));
    let caller = u.thread_map[c];
    let k = caller.callee->Some_0;
    assert(k != c);
    assert(u.container_map.dom().contains(caller.owning_container));
    assert(index_valid(NUM_CPUS, u.thread_map[c].last_cpu));
    assert(push_shape(u, u2, caller.owning_container, d, c));
    push_shape_implies_run_step(u, u2, l, d, caller.owning_container, d, c, t);
}

/// A reclaim step that wakes no caller touches no run queue: it changes killed threads, makes a dangling thread killed, or
/// removes a killed thread.
proof fn reclaim_not_woken_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessDescriptorDropped || l is KillProcessCallerTakenOver || l is KillProcessDanglingReclaimed || l is KillProcessEndpointReleased
            || l is ThreadExitDescriptorDropped || l is ThreadExitCallerTakenOver || l is ThreadExitDanglingReclaimed || l is ThreadExitEndpointReleased
            || l is IpcReplyDanglingReclaimed && !kernel_u_killed_thread_caller_woken(u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if kill_reclaim_label(l) { kill_reclaim_label_implies_reclaim_step(u, u2, l, d); }
    else if exit_reclaim_label(l) { exit_reclaim_label_implies_reclaim_step(u, u2, l, d); }
    else { reply_dangling_reclaimed_implies_reclaim_step(u, u2, d); }
    reclaim_step_not_woken_implies_frames(u, u2, d);
    reclaim_frame_implies_kill_d_frame(u, u2, d);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && u.thread_map[t].state is RUNNING
        && u.thread_map[t].state->RUNNING_cpu_id != d && u2.thread_map.dom().contains(t) implies u2.thread_map[t].syscall_progress == u.thread_map[t].syscall_progress by {
        reveal(kernel_u_cpu_ownership_wf);
        if index_valid(NUM_CPUS, d) && u.cpu_array[d as int].current_thread == Some(t) { assert(u.thread_map[t].state == (ThreadState::RUNNING { cpu_id: d })); }
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies u2.thread_map[t].syscall_progress == u.thread_map[t].syscall_progress by {
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
        implies waiting(u, x) && u2.thread_map[x].state == u.thread_map[x].state && u2.thread_map[x].owning_container == u.thread_map[x].owning_container by {
        assert(u2.thread_map[x].state is SCHEDULED);
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by {
        if u2.thread_map.dom().contains(x) { assert(reclaim_thread_kept(u, u2, d, x)); }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x)
        implies u.thread_map.dom().contains(x) && u2.thread_map[x].last_cpu == u.thread_map[x].last_cpu || index_valid(NUM_CPUS, u2.thread_map[x].last_cpu) by {
        assert(reclaim_thread_kept(u, u2, d, x));
    };
    assert(u2.container_map.dom() =~= u.container_map.dom());
}

/// The steps of `new_endpoint`, `alloc_quota_4k`, `mmap_4k`, and `unmap_4k` touch no run queue.
proof fn traced_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewEndpointEnter { .. } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { .. } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { .. } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { .. } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { .. } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// Quota allocations touch no run queue.
proof fn alloc_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), alloc_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::AllocThreadQuota4k { .. } => { reveal(alloc_thread_quota_4k_step_pre); reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { .. } => { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { .. } => { reveal(alloc_thread_quota_2m_step_pre); reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { .. } => { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { .. } => { reveal(alloc_thread_quota_1g_step_pre); reveal(kernel_u_process2thread_quota_1g_moved); },
        _ => {},
    }
}

/// Hotplug requests touch no run queue and no running thread.
proof fn cpu_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), cpu_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::CpuOfflineRequest { .. } => { reveal(cpu_offline_request_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnline { .. } => { reveal(cpu_online_step_pre); reveal(kernel_u_cpu_online_changed); },
        StepLabel::CpuOfflineRequestChild { .. } => { reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnlineChild { .. } => { reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); },
        _ => {},
    }
}

/// PCI attach and claim touch no run queue.
proof fn pci_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), pci_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::PciAttach { .. } => { reveal(pci_attach_dma_step_pre); reveal(kernel_u_pci_attach_dma_changed); },
        StepLabel::PciClaim { .. } => { reveal(pci_claim_step_pre); reveal(kernel_u_pci_claim_changed); },
        _ => {},
    }
}

/// Splits and merges touch no run queue.
proof fn split_merge_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), split_merge_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{ reveal(kernel_u_cpu_ownership_wf); }

/// Environment events touch no run queue.
proof fn env_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), env_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step_pre); reveal(kernel_u_trap_enter_step); },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step_pre); reveal(kernel_u_trap_return_step); },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step_pre); reveal(kernel_u_trap_divert_step); },
        StepLabel::RegsChanged { .. } => { reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); },
        StepLabel::TrapReturnValuesWritten { .. } => { reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step); },
        StepLabel::CpuTlbFilled { .. } => { reveal(kernel_u_cpu_tlb_filled_step); },
        StepLabel::IommuTlbFilled { .. } => { reveal(kernel_u_iommu_tlb_filled_step); },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step); },
        _ => {},
    }
}

/// The kill's steps other than the dequeue touch no run queue; the victims they change are killed.
proof fn kill_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_label(l), !(l is KillProcessDequeueScheduled), !kill_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf
        || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
        || l is KillProcessRetire || l is KillProcessFinish {
        kill_late_step_implies_sched_frame(u, u2, l, d);
        return;
    }
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_process_middle_step_pre);
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); },
        StepLabel::KillProcessMarkChild => { reveal(kill_process_mark_child_step); },
        StepLabel::KillProcessDangling => { reveal(kill_process_make_dangling_step); },
        StepLabel::KillProcessMarkThread => { reveal(kill_process_mark_thread_step); },
        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_kill_waiting_victim_step); },
        StepLabel::KillProcessCpuToIdle => {
            reveal(kill_process_kill_running_victim_step); reveal(kernel_u_running_thread_cpu_wf);
            let v = kill_process_stage(u, d)->Thread_thread;
            assert(u.cpu_array[u.thread_map[v].state->RUNNING_cpu_id as int].state is Running);
        },
        StepLabel::KillProcessZombieVictim => { reveal(kill_process_kill_zombie_victim_step); },
        StepLabel::KillProcessUnlink => { reveal(kill_process_unlink_step); },
        StepLabel::KillProcessLockTable => { reveal(kill_process_lock_table_step); },
        _ => {},
    }
}

/// The kill's steps from hiding the target's table on touch no run queue.
proof fn kill_late_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf
            || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
            || l is KillProcessRetire || l is KillProcessFinish,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_process_middle_step_pre);
    match l {
        StepLabel::KillProcessTableHidden => { reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); },
        StepLabel::KillProcessTlbCleared => { reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::KillProcessFlushed => { reveal(kill_process_record_flush_step); },
        StepLabel::KillProcessUnownFunctions => { reveal(kill_process_unown_functions_step); },
        StepLabel::KillProcessIommuLeaf => { reveal(kill_process_iommu_leaf_step); },
        StepLabel::KillProcessRefund => {
            reveal(kill_process_refund_step);
            reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
        },
        StepLabel::KillProcessQuota => { reveal(kill_process_return_quota_step); },
        StepLabel::KillProcessUnlockTable => { reveal(kill_process_unlock_table_step); },
        StepLabel::KillProcessZombify => { reveal(kill_process_zombify_step); },
        StepLabel::KillProcessZombieRetire => { reveal(kill_process_start_retire_zombie_step); },
        StepLabel::KillProcessRetire => { reveal(kill_process_retire_step); },
        StepLabel::KillProcessFinish => { reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); },
        _ => {},
    }
}

/// Taking over a dangling caller and releasing after reclaiming touch no run queue: the taken-over thread becomes killed.
proof fn reply_dangling_hold_release_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is IpcReplyDanglingCallerTakenOver || l is IpcReplyWakeDanglingCallerTakenOver || l is IpcReplyDanglingCallerReleased,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcReplyDanglingCallerReleased => { reveal(ipc_reply_dangling_caller_release_step_pre); reveal(ipc_reply_dangling_caller_release_step); },
        StepLabel::IpcReplyDanglingCallerTakenOver { .. } => {
            reveal(ipc_reply_and_receive_take_over_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_reply_dangling_caller_take_over_step);
        },
        _ => { reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_take_over_step); },
    }
}

/// Container creation pushes the root process's first thread at the tail of the creating cpu's shard of the child container.
proof fn new_container_finish_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::NewContainerFinish, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::NewContainerFinish, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::NewContainerFinish, d, t),
{
    reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_array[d as int];
    let th = u.thread_map[cpu.current_thread->Some_0];
    let child = th.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_container->Some_0;
    let root = u.container_map[child].root_process;
    let n = u2.process_map[root].owned_threads.last();
    assert(push_shape(u, u2, child, d, n));
    push_shape_implies_run_step(u, u2, StepLabel::NewContainerFinish, d, child, d, n, t);
}

/// Container creation's entry and publish steps touch no run queue; publishing adds a container with one empty shard per cpu.
proof fn new_container_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_container_label(l), !(l is NewContainerFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewContainerEnter { .. } => { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); },
        StepLabel::NewContainerPublish => { reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created); },
        _ => {},
    }
}

/// Process creation other than its last step touches no run queue.
proof fn new_process_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_process_label(l), !(l is NewProcessFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewProcessEnter { .. } => { reveal(new_process_enter_step_pre); reveal(new_process_enter_step); },
        StepLabel::NewProcessPublish => {
            reveal(new_process_publish_step_pre); reveal(new_process_publish_step);
            reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
            let th = u.cpu_array[d as int].current_thread->Some_0;
            assert(u.thread_map[th].state is RUNNING);
            assert(u.container_map[u.thread_map[th].owning_container].owned_processes.contains(u.thread_map[th].owning_proc));
        },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
}

/// Thread creation's entry touches no run queue.
proof fn new_thread_enter_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is NewThreadEnter, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{ reveal(kernel_u_cpu_ownership_wf); reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); }

/// The exit's steps after its entry touch no run queue; the last removes the exiting, running thread, and a refused exit
/// turns it into a zombie, which no queue holds.
proof fn exit_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), exit_label(l), !(l is ThreadExitEnter), !exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ThreadExitDrop => { reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); },
        StepLabel::ThreadExitRelease => { reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); },
        StepLabel::ThreadExitLockTable => { reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step); },
        StepLabel::ThreadExitTableHidden => { reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden); },
        StepLabel::ThreadExitTlbFlush => { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::ThreadExitFlushed => { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_record_flush_step); },
        StepLabel::ThreadExitUnown => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_unown_functions_step); },
        StepLabel::ThreadExitIommuLeaf => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); },
        StepLabel::ThreadExitRefund => {
            reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_refund_step);
            reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
        },
        StepLabel::ThreadExitQuota => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_return_quota_step); },
        StepLabel::ThreadExitUnlockTable => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_unlock_table_step); },
        StepLabel::ThreadExitLockPcidAllocator => {
            reveal(thread_exit_lock_pcid_allocator_step_pre); reveal(thread_exit_exit_step_pre); reveal(thread_exit_lock_pcid_allocator_step);
        },
        StepLabel::ThreadExitFinish => { reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); },
        StepLabel::ThreadExitZombie => { reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step); },
        _ => {},
    }
}

/// The offline check's hold and release touch no run queue.
proof fn offline_hold_release_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is CpuOfflineCheckHold || l is CpuOfflineCheckRelease, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step_pre); reveal(cpu_offline_check_hold_step); },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step_pre); reveal(cpu_offline_check_release_step); },
        _ => {},
    }
}

/// A blocking IPC takes the running thread off its cpu and touches no run queue.
proof fn ipc_block_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is IpcBlock, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry); reveal(ipc_block_step_pre); reveal(kernel_u_ipc_block_changed);
}

/// A handoff touches no run queue and changes only the acting cpu's running thread and process; accepting a call and
/// naming a pager touch no run queue and no cpu.
proof fn call_reply_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), call_reply_label(l), !(l is IpcReplyWake), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcCallHandoff { .. } => { reveal(ipc_call_handoff_step_pre); reveal(kernel_u_ipc_call_handoff_changed); },
        StepLabel::IpcReplyHandoff { .. } => { reveal(ipc_reply_handoff_step_pre); reveal(kernel_u_ipc_reply_handoff_changed); },
        StepLabel::IpcAcceptCall { .. } => { reveal(ipc_accept_call_step_pre); reveal(kernel_u_ipc_accept_call_changed); },
        StepLabel::SetPager { .. } => { reveal(set_pager_step_pre); reveal(set_pager_step); },
        _ => {},
    }
}

/// Every world step keeps the run-queue invariant and the cpu frame, and does to a waiting thread what `waiting_step` says.
/// The steps of `kill_container` other than retiring a container touch no run queue; moving a cpu changes only its
/// container, and only an Off cpu of the target, whose cpu set the killer write-holds.
proof fn kc_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kc_label(l), !(l is KillContainerRetire), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_container_middle_step_pre);
    match l {
        StepLabel::KillContainerEnter { .. } => { reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step); },
        StepLabel::KillContainerMarkChild => { reveal(kill_container_mark_child_step); },
        StepLabel::KillContainerMarkRoot => { reveal(kill_container_mark_root_step); },
        StepLabel::KillContainerRetireRoot => { reveal(kill_container_retire_root_step); },
        StepLabel::KillContainerCpus => { reveal(kill_container_mark_cpu_set_step); },
        StepLabel::KillContainerMoveCpu => {
            reveal(kill_container_move_cpu_step);
            let tc = kill_container_target(u, d);
            let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| u.cpu_array[i as int] != u2.cpu_array[i as int]);
            assert(in_kill(u, d) && kill_ctn(u, d) && kc_stage(u, d) is Cpus && kc_target(u, d) == tc);
            assert forall|x: CpuId| #![trigger u2.cpu_array[x as int]] index_valid(NUM_CPUS, x) implies
                u2.cpu_array[x as int] == u.cpu_array[x as int] || moved.contains(x) && u.cpu_array[x as int].owning_container == tc
                    && u2.cpu_array[x as int] == (CpuU { owning_container: u.cpu_array[d as int].owning_container, ..u.cpu_array[x as int] }) by {
                assert(Set::range(0usize, NUM_CPUS).contains(x));
                if moved.contains(x) {}
            };
            assert(cpu_frame(u, u2, l, d));
        },
        StepLabel::KillContainerPages => { reveal(kill_container_start_pages_step); },
        StepLabel::KillContainerMovePage { .. } => { reveal(kill_container_move_page_step); },
        StepLabel::KillContainerRetireStage => { reveal(kill_container_start_retire_step); },
        StepLabel::KillContainerFinish => { reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step); },
        _ => {},
    }
}

/// Retiring a container keeps the cpu frame: the container disappears, and no other changes but the killer's thread.
proof fn kc_retire_implies_cpu_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(StepLabel::KillContainerRetire, u, u2, d),
    ensures cpu_frame(u, u2, StepLabel::KillContainerRetire, d),
        forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u2.container_map.dom().contains(c)
            ==> u.container_map.dom().contains(c) && u2.container_map[c].scheduler == u.container_map[c].scheduler,
        u2.thread_map.dom() == u.thread_map.dom(),
        forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u.thread_map.dom().contains(x) && x != u.cpu_array[d as int].current_thread->Some_0
            ==> u2.thread_map[x] == u.thread_map[x],
        u.thread_map[u.cpu_array[d as int].current_thread->Some_0].state is RUNNING,
        u2.thread_map[u.cpu_array[d as int].current_thread->Some_0].state == u.thread_map[u.cpu_array[d as int].current_thread->Some_0].state,
        u2.thread_map[u.cpu_array[d as int].current_thread->Some_0].last_cpu == u.thread_map[u.cpu_array[d as int].current_thread->Some_0].last_cpu,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_container_middle_step_pre); reveal(kill_container_retire_step);
    assert(u2.thread_map.dom() =~= u.thread_map.dom());
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
}

/// Retiring a container keeps the run-queue invariant: no waiting thread lives in the retired container, which has no
/// process.
proof fn kc_retire_implies_run_step(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), labeled_step(StepLabel::KillContainerRetire, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, StepLabel::KillContainerRetire, d), waiting(u, t) ==> waiting_step(u, u2, StepLabel::KillContainerRetire, d, t),
{
    kc_retire_implies_cpu_frame(u, u2, d);
    reveal(kill_container_retire_step); reveal(queue_inv);
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let tc = kill_container_target(u, d);
    let k = u.cpu_array[d as int].current_thread->Some_0;
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies ctn_of(u, x) != tc && u2.container_map.dom().contains(ctn_of(u, x)) by {
        let p = u.thread_map[x].owning_proc;
        assert(u.process_map.dom().contains(p) && u.process_map[p].owning_container == ctn_of(u, x));
        assert(u.container_map[ctn_of(u, x)].owned_processes.contains(p));
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x) implies queued(u2, x) by {
        assert(x != k);
        assert(waiting(u, x));
        assert(queued(u, x));
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies index_valid(NUM_CPUS, u2.thread_map[x].last_cpu) by {
        assert(index_valid(NUM_CPUS, u.thread_map[x].last_cpu));
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u2.container_map.dom().contains(c) implies u2.container_map[c].scheduler.len() == NUM_CPUS by {
        assert(u.container_map[c].scheduler.len() == NUM_CPUS);
    };
    if waiting(u, t) {
        assert(t != k && u2.thread_map[t] == u.thread_map[t]);
        assert(queue_of(u2, t) == queue_of(u, t));
    }
}

pub proof fn world_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), world_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    match l {
        StepLabel::Schedule { flushed_pcid } => { schedule_implies_run_step(u, u2, flushed_pcid, d, t); return; },
        StepLabel::RebalancePull => { rebalance_pull_implies_run_step(u, u2, d, t); return; },
        StepLabel::OrphanPull { cursor } => { orphan_pull_implies_run_step(u, u2, cursor, d, t); return; },
        StepLabel::NewThreadFinish => { new_thread_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::NewProcessFinish => { new_process_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::NewContainerFinish => { new_container_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::CpuOfflineCheck { flushed_default_pcid } => { offline_implies_run_step(u, u2, flushed_default_pcid, d, t); return; },
        StepLabel::IpcRendezvous { .. } => { rendezvous_implies_run_step(u, u2, l, d, t); return; },
        StepLabel::IpcReplyWake { payload } => { reply_wake_implies_run_step(u, u2, payload, d, t); return; },
        StepLabel::IpcEndpointFinish => { ipc_endpoint_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::IpcPagesFinish { channel_index } => { ipc_pages_finish_implies_run_step(u, u2, channel_index, d, t); return; },
        StepLabel::KillProcessDequeueScheduled => { kill_dequeue_implies_run_step(u, u2, d, t); return; },
        StepLabel::KillContainerRetire => { kc_retire_implies_run_step(u, u2, d, t); return; },
        StepLabel::ThreadExitEnter => { exit_enter_implies_run_step(u, u2, d, t); return; },
        StepLabel::KillProcessCallerWoken => { reclaim_caller_woken_implies_run_step(u, u2, l, d, t); return; },
        StepLabel::ThreadExitCallerWoken => { reclaim_caller_woken_implies_run_step(u, u2, l, d, t); return; },
        StepLabel::IpcReplyDanglingReclaimed => {
            if kernel_u_killed_thread_caller_woken(u, u2, d) { reclaim_caller_woken_implies_run_step(u, u2, l, d, t); }
            else { reclaim_not_woken_implies_sched_frame(u, u2, l, d); sched_frame_implies_run_step(u, u2, l, d, t); }
            return;
        },
        _ => {},
    }
    if kill_reclaim_label(l) || exit_reclaim_label(l) {
        reclaim_not_woken_implies_sched_frame(u, u2, l, d);
        sched_frame_implies_run_step(u, u2, l, d, t);
        return;
    }
    if traced_label(l) { traced_step_implies_sched_frame(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_sched_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_enter_implies_sched_frame(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_sched_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_sched_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_sched_frame(u, u2, l, d); }
    else if env_label(l) { env_step_implies_sched_frame(u, u2, l, d); }
    else if kill_label(l) { kill_step_implies_sched_frame(u, u2, l, d); }
    else if kc_label(l) { kc_step_implies_sched_frame(u, u2, l, d); }
    else if new_container_label(l) { new_container_step_implies_sched_frame(u, u2, l, d); }
    else if reply_dangling_label(l) { reply_dangling_hold_release_implies_sched_frame(u, u2, l, d); }
    else if new_process_label(l) { new_process_step_implies_sched_frame(u, u2, l, d); }
    else if exit_label(l) { exit_step_implies_sched_frame(u, u2, l, d); }
    else if offline_label(l) { offline_hold_release_implies_sched_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_sched_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_sched_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_sched_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_sched_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_sched_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_transit_implies_sched_frame(u, u2, l, d); }
    else if share_caller_label(l) { share_caller_label_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_pages_label(l) { ipc_pages_label_step_implies_sched_frame(u, u2, l, d); }
    else { ipc_block_implies_sched_frame(u, u2, l, d); }
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// The switch, the pulls, the offline step, and the rendezvous keep the cpu frame, whatever the run queues hold.
proof fn cpu_queue_steps_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is Schedule || l is RebalancePull || l is OrphanPull || l is CpuOfflineCheck || l is IpcRendezvous,
    ensures cpu_frame(u, u2, l, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step); reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::Schedule { .. } => { reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::RebalancePull => {
            reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed);
            let queues = u.container_map[u.cpu_array[d as int].owning_container].scheduler;
            let v = first_nonempty_shard(queues, 0, d)->Some_0;
            assert(pull_shape(u, u2, d, v, queues[v as int][0]));
        },
        StepLabel::OrphanPull { cursor } => {
            reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed);
            let c0 = u.cpu_array[d as int].owning_container;
            let v = orphan_victim(u, c0, cursor, d)->Some_0;
            assert(pull_shape(u, u2, d, v, u.container_map[c0].scheduler[v as int][0]));
        },
        StepLabel::CpuOfflineCheck { .. } => { reveal(cpu_offline_check_go_off_step_pre); reveal(kernel_u_cpu_went_off); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::IpcRendezvous { .. } => { reveal(ipc_rendezvous_step_pre); reveal(kernel_u_ipc_rendezvous_changed); assert(cpu_frame(u, u2, l, d)); },
        _ => {},
    }
}

/// The creations' finishes, the transfers' finishes, the reply that wakes, the kill's dequeue, and the exit's entry keep the
/// cpu frame, whatever the run queues hold.
proof fn wake_steps_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake || l is IpcEndpointFinish || l is IpcPagesFinish
            || l is KillProcessDequeueScheduled || l is ThreadExitEnter,
    ensures cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    match l {
        StepLabel::NewThreadFinish => { reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::NewProcessFinish => { reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::NewContainerFinish => {
            reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); assert(cpu_frame(u, u2, l, d));
        },
        StepLabel::IpcReplyWake { .. } => { reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::IpcPagesFinish { .. } => { reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::KillProcessDequeueScheduled => { reveal(kill_process_kill_scheduled_victim_step); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::ThreadExitEnter => { reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); assert(cpu_frame(u, u2, l, d)); },
        _ => {},
    }
}

/// A reclaim step that wakes the caller of a killed thread keeps the cpu frame, whatever the run queues hold.
proof fn caller_woken_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessCallerWoken || l is ThreadExitCallerWoken || l is IpcReplyDanglingReclaimed && kernel_u_killed_thread_caller_woken(u, u2, d),
    ensures cpu_frame(u, u2, l, d),
{
    assert(index_valid(NUM_CPUS, d) && kernel_u_killed_thread_caller_woken(u, u2, d)) by {
        if l is KillProcessCallerWoken { kill_reclaim_label_implies_reclaim_step(u, u2, l, d); reveal(kill_process_middle_step_pre); }
        else if l is ThreadExitCallerWoken { exit_reclaim_label_implies_reclaim_step(u, u2, l, d); reveal(thread_exit_drop_step_pre); }
        else { reply_dangling_reclaimed_implies_reclaim_step(u, u2, d); }
    };
    reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_thread_ownership_wf);
    let woken = u.thread_map.dom().filter(|x: RwLockThreadPtr| u.thread_map[x].state is WAITING_REPLY && u2.thread_map[x].state is SCHEDULED);
    if woken =~= Set::<RwLockThreadPtr>::empty() { assert(woken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| woken.contains(c);
    assert(woken.contains(c));
    assert(u.container_map.dom().contains(u.thread_map[c].owning_container));
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies u2.thread_map[t].syscall_progress == u.thread_map[t].syscall_progress by {
        if t == c { assert(u2.thread_map[c].syscall_progress == u.thread_map[c].syscall_progress); }
    };
}

/// Every world step keeps the cpu frame.
pub proof fn world_step_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), world_label(l), labeled_step(l, u, u2, d),
    ensures cpu_frame(u, u2, l, d),
{
    if l is IpcReplyDanglingReclaimed {
        if kernel_u_killed_thread_caller_woken(u, u2, d) { caller_woken_implies_cpu_frame(u, u2, l, d); } else { reclaim_not_woken_implies_sched_frame(u, u2, l, d); }
        return;
    }
    if l is Schedule || l is RebalancePull || l is OrphanPull || l is CpuOfflineCheck || l is IpcRendezvous { cpu_queue_steps_implies_cpu_frame(u, u2, l, d); return; }
    if l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake || l is IpcEndpointFinish || l is IpcPagesFinish
        || l is KillProcessDequeueScheduled || l is ThreadExitEnter { wake_steps_implies_cpu_frame(u, u2, l, d); return; }
    if l is KillProcessCallerWoken || l is ThreadExitCallerWoken { caller_woken_implies_cpu_frame(u, u2, l, d); return; }
    if l is KillContainerRetire { kc_retire_implies_cpu_frame(u, u2, d); return; }
    if kill_reclaim_label(l) || exit_reclaim_label(l) { reclaim_not_woken_implies_sched_frame(u, u2, l, d); }
    else if traced_label(l) { traced_step_implies_sched_frame(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_sched_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_enter_implies_sched_frame(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_sched_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_sched_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_sched_frame(u, u2, l, d); }
    else if env_label(l) { env_step_implies_sched_frame(u, u2, l, d); }
    else if kill_label(l) { kill_step_implies_sched_frame(u, u2, l, d); }
    else if kc_label(l) { kc_step_implies_sched_frame(u, u2, l, d); }
    else if new_container_label(l) { new_container_step_implies_sched_frame(u, u2, l, d); }
    else if reply_dangling_label(l) { reply_dangling_hold_release_implies_sched_frame(u, u2, l, d); }
    else if new_process_label(l) { new_process_step_implies_sched_frame(u, u2, l, d); }
    else if exit_label(l) { exit_step_implies_sched_frame(u, u2, l, d); }
    else if offline_label(l) { offline_hold_release_implies_sched_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_sched_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_sched_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_sched_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_sched_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_sched_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_transit_implies_sched_frame(u, u2, l, d); }
    else if share_caller_label(l) { share_caller_label_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_pages_label(l) { ipc_pages_label_step_implies_sched_frame(u, u2, l, d); }
    else { ipc_block_implies_sched_frame(u, u2, l, d); }
}
} // verus!
