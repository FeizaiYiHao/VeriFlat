//! Part B, under explicit fairness hypotheses: a thread that is not blocked eventually runs, or is killed or gone
//! (`fair_world_implies_unblocked_thread_eventually_runs`).
//!
//! The hypotheses, each a property of the behaviour:
//! (1) `timer_ticks_infinitely_often`: timer interrupts arrive infinitely often on every online cpu and each runs the
//!     cpu's tick-driven scheduling entries, the scheduler and the orphan pull with a cursor that takes every value; a lock
//!     the entry waits for is always obtained, so an entry whose call would act (its `*_syscall_result` would switch or pull
//!     on an online cpu) takes its step. In U: from every index on, each cpu eventually takes a Schedule step or reaches a
//!     state in which the scheduler would not switch, and for every cursor eventually takes that orphan pull or reaches a
//!     state in which it would pull nothing while it carries no kill mark. The last part is a fairness assumption about when
//!     the ticks come, not a gap in the model: while a killer holds a cpu marked (from the kill's mark step to its
//!     cpu-to-idle step) the cpu's entries return at once and pull nothing, and a cpu can be marked again and again, each
//!     time it runs a thread that some killer kills. Without the last part, ticks that always land on marked moments would
//!     meet (1) while the cpu never pulls: let `a` be the only cpu serving `t`'s container and `t` wait on an orphan shard;
//!     if every tick of `a` comes while `a` is marked, `a` never takes the orphan pull and `t` waits forever although (1) to
//!     (5) hold. That each marked stretch is short (the killer's next own step ends it) does not help, since nothing bounds
//!     how many there are. So (1) asks for ticks that meet the cpu unmarked; the scheduler clause needs no such part, since
//!     the cpu of the shard `t` waits on is unmarked by (3b) (`kc_marks_ok`: a marked cpu runs a marked thread).
//! (2) `pull_ping_pong_ends`: the head-of-queue thread is not pulled back and forth between idle cpus forever: from some
//!     index on, no rebalance pull moves `t`.
//! (3) `killed_threads_leave_queues` and `shard_cpu_runs_killed_finitely`: kills complete; a killed thread does not stay
//!     in a run queue forever, and once `t` waits forever, the cpu of the shard it waits on runs a killed thread or
//!     process only finitely often. The kernel neither preempts a running thread of a kill-marked process nor refuses it a
//!     call or reply handoff, so a cpu can hand off between such a thread and a live one forever; its scheduler would then
//!     switch only while the live one runs, and a cpu that merely loses each killed thread it runs is not enough.
//! (4) `container_eventually_served_forever`: `t`'s container eventually has an online cpu it owns that stays online and
//!     owned from then on. One fixed cpu is needed: if the container always has some online cpu but each goes Off again
//!     before its next orphan-pull tick from the cursor of `t`'s orphan shard, (1) holds and no orphan pull reaches `t`.
//! (5) `shard_service_lost_finitely`: the cpu of the shard `t` waits on goes Off or leaves `t`'s container only finitely
//!     often while `t` waits on that shard. Without it the statement is false in U: let `t` head shard B of its container
//!     C, whose cpu A stays online. Repeat forever: B is online and idle, so B's scheduler would switch to `t`, but before
//!     B takes that step A requests B offline and B takes its offline check and goes Off; now A's orphan pull from cursor
//!     B would take `t`, but before A takes it A brings B online again. Every scheduling entry of A and B reaches a state
//!     in which it would do nothing infinitely often, so (1) holds with no step on `t`, and (2) to (4) hold.
//! The start state satisfies the run-queue invariant and carries no kill mark (no cpu and no cpu set marked). Only
//! `kill_process` marks a cpu: its mark step marks the cpu running its victim, which it write-holds, and its cpu-to-idle step
//! clears the mark; every other step of a cpu write-held by another cpu is an environment event, since every other step
//! precondition names its cpu unlocked or as its own writer. So a marked cpu runs a marked thread (`kc_marks_ok`), and by
//! (3b) the cpu of the shard `t` waits on is unmarked from some index on.
//! `kill_container` marks the cpu set only of a container without processes, which no world step gives processes again
//! (`cpu_frame`), so a waiting thread's container stays unmarked (`kc_marks_ok`).
use vstd::prelude::*;
use crate::*;
use crate::temporal::*;
use crate::run_queue::*;
use crate::run_steps::*;
use crate::run_measure::*;
use crate::world::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};

verus! {
/// The scheduler on cpu `c` would switch now: the cpu is online and its `schedule` call would return `Switched` (it is not
/// marked, its running process and thread, if any, are live, and its shard has a live head).
pub open spec fn schedule_wanted(u: KernelU, c: CpuId) -> bool {
    index_valid(NUM_CPUS, c) && !(u.cpu_arr[c as int].state is Off) && schedule_syscall_result(u, c) is Switched
}

/// The orphan pull of cpu `c` from cursor `x` would pull now: its `rebalance_orphan_pull` call would return `Pulled`.
pub open spec fn orphan_pull_wanted(u: KernelU, c: CpuId, x: CpuId) -> bool { index_valid(NUM_CPUS, c) && rebalance_orphan_pull_syscall_result(u, c, x) is Pulled }

/// At `k` cpu `c` takes a Schedule step, or its scheduler would not switch.
pub open spec fn schedule_tick_at(b: Execution<Snap>, c: CpuId, k: nat) -> bool { b(k).cpu == c && b(k).label is Schedule || !schedule_wanted(b(k).u, c) }

/// At `k` cpu `c` takes the orphan pull from cursor `x`, or that orphan pull would pull nothing while `c` carries no kill
/// mark.
pub open spec fn orphan_tick_at(b: Execution<Snap>, c: CpuId, x: CpuId, k: nat) -> bool {
    b(k).cpu == c && b(k).label == (StepLabel::OrphanPull { cursor: x }) || !orphan_pull_wanted(b(k).u, c, x) && !b(k).u.cpu_arr[c as int].being_killed
}

pub open spec fn schedule_tick_after(b: Execution<Snap>, c: CpuId, i: nat) -> bool { exists|k: nat| i <= k && #[trigger] schedule_tick_at(b, c, k) }

pub open spec fn orphan_tick_after(b: Execution<Snap>, c: CpuId, x: CpuId, i: nat) -> bool { exists|k: nat| i <= k && #[trigger] orphan_tick_at(b, c, x, k) }

/// Hypothesis (1), TIMER: on every cpu, from every index on, the scheduler eventually switches or would not switch, and
/// for every cursor the orphan pull eventually pulls or would pull nothing.
pub open spec fn timer_ticks_infinitely_often(b: Execution<Snap>) -> bool {
    &&& forall|c: CpuId, i: nat| #![trigger schedule_tick_after(b, c, i)] index_valid(NUM_CPUS, c) ==> schedule_tick_after(b, c, i)
    &&& forall|c: CpuId, x: CpuId, i: nat| #![trigger orphan_tick_after(b, c, x, i)] index_valid(NUM_CPUS, c) && index_valid(NUM_CPUS, x) ==> orphan_tick_after(b, c, x, i)
}

/// The step `s` is a rebalance pull that moves `t`: `t` heads the shard the pulling cpu takes from.
pub open spec fn rebalance_pulls(s: Snap, t: RwLockThreadPtr) -> bool {
    let queues = s.u.ctn_mp[s.u.cpu_arr[s.cpu as int].owning_ctn].run_queues;
    s.label is RebalancePull && queues[first_nonempty_shard(queues, 0, s.cpu)->Some_0 as int][0] == t
}

/// No rebalance pull moves `t` from `i0` on.
pub open spec fn no_rebalance_pull_from(b: Execution<Snap>, t: RwLockThreadPtr, i0: nat) -> bool { forall|k: nat| #![trigger b(k)] i0 <= k ==> !rebalance_pulls(b(k), t) }

/// Hypothesis (2): from some index on, no rebalance pull moves `t`.
pub open spec fn pull_ping_pong_ends(b: Execution<Snap>, t: RwLockThreadPtr) -> bool { exists|i0: nat| #[trigger] no_rebalance_pull_from(b, t, i0) }

/// At some index from `i` on, `x` is not in shard `s` of `c`.
pub open spec fn leaves_shard_after(b: Execution<Snap>, c: RwLockContainerPtr, s: CpuId, x: RwLockThreadPtr, i: nat) -> bool {
    exists|k: nat| i <= k && !(#[trigger] b(k).u.ctn_mp[c].run_queues[s as int].contains(x))
}

/// Hypothesis (3a): a killed thread in a run queue eventually leaves it.
pub open spec fn killed_threads_leave_queues(b: Execution<Snap>) -> bool {
    forall|c: RwLockContainerPtr, s: CpuId, x: RwLockThreadPtr, i: nat| #![trigger leaves_shard_after(b, c, s, x, i)]
        index_valid(NUM_CPUS, s) && b(i).u.ctn_mp.dom().contains(c) && b(i).u.ctn_mp[c].run_queues[s as int].contains(x) && b(i).u.thrd_mp[x].being_killed
        ==> leaves_shard_after(b, c, s, x, i)
}

/// The running process of cpu `c`, or its running thread, is killed (the case in which `schedule` does not switch).
pub open spec fn running_killed(u: KernelU, c: CpuId) -> bool {
    let cpu = u.cpu_arr[c as int];
    cpu.current_prc is Some && (u.prc_mp[cpu.current_prc->Some_0].being_killed || u.thrd_mp[cpu.current_thrd->Some_0].being_killed)
}

/// From `i0` on, at every index from which `t` waits forever, the cpu of the shard `t` waits on runs no killed thread or
/// process.
pub open spec fn shard_cpu_runs_no_killed_from(b: Execution<Snap>, t: RwLockThreadPtr, i0: nat) -> bool {
    forall|k: nat| #![trigger b(k)] i0 <= k && (forall|j: nat| #![trigger b(j)] k <= j ==> waiting(b(j).u, t)) ==> !running_killed(b(k).u, shard_of(b(k).u, t))
}

/// Hypothesis (3b): once `t` waits forever, the cpu of its shard runs a killed thread or process only finitely often.
pub open spec fn shard_cpu_runs_killed_finitely(b: Execution<Snap>, t: RwLockThreadPtr) -> bool { exists|i0: nat| #[trigger] shard_cpu_runs_no_killed_from(b, t, i0) }

/// Cpu `a` serves `ctn` (is owned by it and not Off) at every index from `i0` on.
pub open spec fn serves_from(b: Execution<Snap>, ctn: RwLockContainerPtr, a: CpuId, i0: nat) -> bool {
    index_valid(NUM_CPUS, a) && forall|k: nat| #![trigger b(k)] i0 <= k ==> cpu_serves_container(b(k).u, ctn, a)
}

/// Hypothesis (4): container `ctn` eventually has a cpu that serves it from then on.
pub open spec fn container_eventually_served_forever(b: Execution<Snap>, ctn: RwLockContainerPtr) -> bool { exists|a: CpuId, i0: nat| #[trigger] serves_from(b, ctn, a, i0) }

/// From `i0` on, while `t` waits on one shard, a cpu that serves `t`'s container on that shard keeps serving it.
pub open spec fn shard_service_kept_from(b: Execution<Snap>, t: RwLockThreadPtr, i0: nat) -> bool {
    forall|k: nat| #![trigger b(k)]
        i0 <= k && waiting(b(k).u, t) && waiting(b(k + 1).u, t) && shard_of(b(k + 1).u, t) == shard_of(b(k).u, t)
            && cpu_serves_container(b(k).u, ctn_of(b(k).u, t), shard_of(b(k).u, t))
        ==> cpu_serves_container(b(k + 1).u, ctn_of(b(k).u, t), shard_of(b(k).u, t))
}

/// Hypothesis (5): the cpu of the shard `t` waits on stops serving `t`'s container only finitely often while `t` waits on
/// that shard.
pub open spec fn shard_service_lost_finitely(b: Execution<Snap>, t: RwLockThreadPtr) -> bool { exists|i0: nat| #[trigger] shard_service_kept_from(b, t, i0) }

/// No cpu carries a kill mark and no cpu set a `kill_container` mark.
pub open spec fn no_kill_container_marks(u: KernelU) -> bool {
    &&& forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) ==> !u.cpu_arr[c as int].being_killed
    &&& forall|ctn: RwLockContainerPtr| #![trigger u.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) ==> !u.ctn_mp[ctn].cpu_set_killed
}

/// A marked cpu is write-held by another cpu and runs a marked thread, and a container whose cpu set is marked owns no
/// process; a world step keeps this, and a waiting thread's container is then unmarked.
pub open spec fn kc_marks_ok(u: KernelU) -> bool {
    &&& forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].being_killed ==> {
        &&& u.cpu_arr[c as int].lock_state is WriteLocked && u.cpu_arr[c as int].lock_state->WriteLocked_writer != c
        &&& u.cpu_arr[c as int].current_thrd is Some
        &&& u.thrd_mp[u.cpu_arr[c as int].current_thrd->Some_0].being_killed
    }
    &&& forall|ctn: RwLockContainerPtr| #![trigger u.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) && u.ctn_mp[ctn].cpu_set_killed
        ==> u.ctn_mp[ctn].owned_prcs.is_empty()
}

/// The container of a waiting thread owns the thread's process, so its cpu set is unmarked.
proof fn waiting_implies_cpu_set_unmarked(u: KernelU, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), kc_marks_ok(u), waiting(u, t), u.ctn_mp.dom().contains(ctn_of(u, t)),
    ensures !u.ctn_mp[ctn_of(u, t)].cpu_set_killed,
{
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let p = u.thrd_mp[t].owning_prc;
    assert(u.prc_mp.dom().contains(p) && u.prc_mp[p].owning_ctn == ctn_of(u, t));
    assert(u.ctn_mp[ctn_of(u, t)].owned_prcs.contains(p));
}

/// `t` runs, or is killed or gone.
pub open spec fn runs_or_gone(t: RwLockThreadPtr) -> StatePred<Snap> { |s: Snap| running(s.u, t) || gone(s.u, t) }

/// Both the run-queue invariant and the absence of marks at the start hold at every index.
proof fn world_behavior_implies_start_facts_kept(b: Execution<Snap>, k: nat)
    requires world_behavior(b), queue_inv(b(0).u), no_kill_container_marks(b(0).u),
    ensures queue_inv(b(k).u), kc_marks_ok(b(k).u),
    decreases k,
{
    if k == 0 {
        assert forall|ctn: RwLockContainerPtr| #![trigger b(0).u.ctn_mp[ctn]] b(0).u.ctn_mp.dom().contains(ctn) && b(0).u.ctn_mp[ctn].cpu_set_killed
            implies b(0).u.ctn_mp[ctn].owned_prcs.is_empty() by {};
    }
    if k > 0 {
        let j = (k - 1) as nat;
        world_behavior_implies_start_facts_kept(b, j);
        assert(world_step(b(j), b(j + 1)));
        world_step_implies_run_step(b(j).u, b(k).u, b(j).label, b(j).cpu, arbitrary());
        let u = b(j).u;
        let u2 = b(k).u;
        let d = b(j).cpu;
        assert(world_step(b(k), b(k + 1)));
        assert forall|ctn: RwLockContainerPtr| #![trigger u2.ctn_mp[ctn]] u2.ctn_mp.dom().contains(ctn) && u2.ctn_mp[ctn].cpu_set_killed
            implies u2.ctn_mp[ctn].owned_prcs.is_empty() by {
            if u.ctn_mp.dom().contains(ctn) { assert(u.ctn_mp[ctn] == u.ctn_mp[ctn]); }
        };
        // A marked cpu stays write-held by another cpu running its marked thread: a held cpu takes only environment events,
        // only the cpu-to-idle step releases it (unmarked), and the mark step marks a cpu that then runs a marked thread.
        assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && u2.cpu_arr[c as int].being_killed implies {
            &&& u2.cpu_arr[c as int].lock_state is WriteLocked && u2.cpu_arr[c as int].lock_state->WriteLocked_writer != c
            &&& u2.cpu_arr[c as int].current_thrd is Some
            &&& u2.thrd_mp[u2.cpu_arr[c as int].current_thrd->Some_0].being_killed
        } by {
            reveal(kernel_u_cpu_ownership_wf);
            assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
            if u.cpu_arr[c as int].being_killed {
                let t = u.cpu_arr[c as int].current_thrd->Some_0;
                assert(u.thrd_mp.dom().contains(t));
                assert(u2.cpu_arr[c as int].current_thrd == Some(t));
                assert(u2.thrd_mp.dom().contains(t));
            }
        };
    }
}

/// The standing facts of the proof by contradiction: from `m` on, `t` waits in container `c` with the run-queue invariant and
/// without marks, no rebalance pull moves `t`, the cpu of its shard runs no killed thread or process, a shard of `t` that
/// is served stays served while `t` stays on it, and cpu `a` serves `c`.
pub open spec fn stuck_ctx(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat) -> bool {
    &&& world_behavior(b) && index_valid(NUM_CPUS, a)
    &&& timer_ticks_infinitely_often(b) && killed_threads_leave_queues(b)
    &&& forall|k: nat| #![trigger b(k)] m <= k ==> waiting(b(k).u, t) && ctn_of(b(k).u, t) == c && queue_inv(b(k).u) && kc_marks_ok(b(k).u)
        && !rebalance_pulls(b(k), t) && cpu_serves_container(b(k).u, c, a) && !running_killed(b(k).u, shard_of(b(k).u, t))
    &&& forall|k: nat| #![trigger b(k)] m <= k && shard_of(b(k + 1).u, t) == shard_of(b(k).u, t) && cpu_serves_container(b(k).u, c, shard_of(b(k).u, t))
        ==> cpu_serves_container(b(k + 1).u, c, shard_of(b(k).u, t))
}

/// From `m` on, the container of `t` carries no `kill_container` mark.
proof fn stuck_ctx_implies_unmarked(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k,
    ensures !b(k).u.ctn_mp[c].cpu_set_killed,
{
    let u = b(k).u;
    assert(b(k) == b(k));
    assert(world_step(b(k), b(k + 1)));
    queue_inv_implies_queued(u, t);
    waiting_implies_cpu_set_unmarked(u, t);
}

/// From `m` on, the cpu of the shard `t` waits on carries no kill mark: a marked cpu runs a marked thread (`kc_marks_ok`),
/// which (3b) excludes for that cpu.
proof fn stuck_ctx_implies_shard_cpu_unmarked(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k,
    ensures !b(k).u.cpu_arr[shard_of(b(k).u, t) as int].being_killed,
{
    let u = b(k).u;
    let s0 = shard_of(u, t);
    assert(b(k) == b(k));
    assert(world_step(b(k), b(k + 1)));
    queue_inv_implies_queued(u, t);
    if index_valid(NUM_CPUS, s0) && u.cpu_arr[s0 as int].being_killed {
        reveal(kernel_u_cpu_ownership_wf);
        assert(u.cpu_arr[s0 as int] == u.cpu_arr[s0 as int]);
        assert(u.cpu_arr[s0 as int].current_prc is Some);
        assert(running_killed(u, s0));
    }
}

/// `t` stays on shard `s` at every index of `k0..=k`.
pub open spec fn on_shard(b: Execution<Snap>, t: RwLockThreadPtr, s: CpuId, k0: nat, k: nat) -> bool { forall|j: nat| #![trigger b(j)] k0 <= j <= k ==> shard_of(b(j).u, t) == s }

/// Two queues in which `t` first occurs at the same position with the same threads in front have the same head.
proof fn same_front_implies_same_head(q1: Seq<RwLockThreadPtr>, q2: Seq<RwLockThreadPtr>, t: RwLockThreadPtr)
    requires q1.contains(t), q2.contains(t), seq_pos(q2, t) == seq_pos(q1, t), q2.take(seq_pos(q1, t) as int) == q1.take(seq_pos(q1, t) as int),
    ensures q2.len() > 0, q2[0] == q1[0],
{
    contains_implies_seq_pos_facts(q1, t);
    contains_implies_seq_pos_facts(q2, t);
    let p = seq_pos(q1, t) as int;
    if p > 0 { assert(q2.take(p)[0] == q1.take(p)[0]); }
}

/// While `t` stays on its shard, its position does not grow, and does not move unless a thread in front leaves.
proof fn stuck_on_shard_implies_pos_kept(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat, k: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k0 <= k, on_shard(b, t, shard_of(b(k0).u, t), k0, k),
    ensures
        pos(b(k).u, t) <= pos(b(k0).u, t),
        pos(b(k).u, t) == pos(b(k0).u, t) ==> queue_of(b(k).u, t).len() > 0 && queue_of(b(k).u, t)[0] == queue_of(b(k0).u, t)[0],
{
    let u0 = b(k0).u;
    let u = b(k).u;
    assert(waits_on_one_shard(b, t, k0, k)) by {
        assert forall|j: nat| #![trigger b(j)] k0 <= j <= k implies waiting(b(j).u, t) && shard_of(b(j).u, t) == shard_of(b(k0).u, t) by { assert(m <= j); };
    };
    assert(queue_inv(u0) && queue_inv(u) && waiting(u0, t) && waiting(u, t));
    waiting_stretch_implies_head_pops_bounded(b, t, k0, k);
    queue_inv_implies_queued(u, t);
    queue_inv_implies_queued(u0, t);
    if pos(u, t) == pos(u0, t) { same_front_implies_same_head(queue_of(u0, t), queue_of(u, t), t); }
}

/// While `t` stays on its shard, a cpu serving that shard keeps serving it.
proof fn stuck_on_shard_implies_served_kept(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat, k: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k0 <= k, on_shard(b, t, shard_of(b(k0).u, t), k0, k), cpu_serves_container(b(k0).u, c, shard_of(b(k0).u, t)),
    ensures cpu_serves_container(b(k).u, c, shard_of(b(k0).u, t)),
    decreases k - k0,
{
    hide(stuck_ctx);
    if k > k0 {
        let j = (k - 1) as nat;
        assert(on_shard(b, t, shard_of(b(k0).u, t), k0, j)) by { assert forall|i: nat| #![trigger b(i)] k0 <= i <= j implies shard_of(b(i).u, t) == shard_of(b(k0).u, t) by { assert(b(i) == b(i)); }; };
        stuck_on_shard_implies_served_kept(b, t, c, a, m, k0, j);
        assert(b(j) == b(j) && b(j + 1) == b(k));
        stuck_ctx_same_shard_implies_served_next(b, t, c, a, m, j);
    }
}

/// The served-shard clause of `stuck_ctx` at `j`. Its trigger `b(k)` meets `b(k + 1)` in its body, so it stays out of the
/// induction above, which would instantiate it along `b(k + 1)`, `b(k + 2)`, ...
proof fn stuck_ctx_same_shard_implies_served_next(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, j: nat)
    requires stuck_ctx(b, t, c, a, m), m <= j, shard_of(b(j + 1).u, t) == shard_of(b(j).u, t), cpu_serves_container(b(j).u, c, shard_of(b(j).u, t)),
    ensures cpu_serves_container(b(j + 1).u, c, shard_of(b(j).u, t)),
{ hide(kc_marks_ok); hide(cpu_frame); hide(world_behavior); }

/// An orphan shard other than the cpu's own is the victim of an orphan pull whose cursor names it.
proof fn orphan_shard_implies_victim(u: KernelU, c: RwLockContainerPtr, s: CpuId, own: CpuId)
    requires index_valid(NUM_CPUS, s), s != own, !cpu_serves_container(u, c, s),
    ensures orphan_victim(u, c, s, own) == Some(s),
{ reveal_with_fuel(first_orphan_shard, 2); }

/// While `t` waits on one shard and its position never drops below that at `k0`, every later index keeps `t` on that shard
/// at that position behind the same head, no step pops that head, and the head is never killed.
proof fn stuck_on_shard_without_pos_drop_implies_head_kept(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat)
    requires
        stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| k0 <= k ==> !(#[trigger] pos(b(k).u, t) < pos(b(k0).u, t)),
    ensures
        forall|k: nat| #![trigger b(k)] k0 <= k ==> pos(b(k).u, t) == pos(b(k0).u, t) && queue_of(b(k).u, t).len() > 0
            && queue_of(b(k).u, t)[0] == queue_of(b(k0).u, t)[0] && queued(b(k).u, t) && shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| #![trigger b(k)] k0 <= k ==> !pops_at(b, k, c, shard_of(b(k0).u, t)),
        forall|k: nat| #![trigger b(k)] k0 <= k ==> !b(k).u.thrd_mp[queue_of(b(k0).u, t)[0]].being_killed,
{
    hide(stuck_ctx);
    stuck_on_shard_without_pos_drop_implies_pos_kept(b, t, c, a, m, k0);
    stuck_on_shard_without_pos_drop_implies_no_pop(b, t, c, a, m, k0);
    stuck_on_shard_without_pos_drop_implies_head_unkilled(b, t, c, a, m, k0);
}

/// The first part of `stuck_on_shard_without_pos_drop_implies_head_kept`: `t` stays at its position behind the same head.
proof fn stuck_on_shard_without_pos_drop_implies_pos_kept(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat)
    requires
        stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| k0 <= k ==> !(#[trigger] pos(b(k).u, t) < pos(b(k0).u, t)),
    ensures
        forall|k: nat| #![trigger b(k)] k0 <= k ==> pos(b(k).u, t) == pos(b(k0).u, t) && queue_of(b(k).u, t).len() > 0
            && queue_of(b(k).u, t)[0] == queue_of(b(k0).u, t)[0] && queued(b(k).u, t) && shard_of(b(k).u, t) == shard_of(b(k0).u, t),
{
    hide(kc_marks_ok);
    let s0 = shard_of(b(k0).u, t);
    let p = pos(b(k0).u, t);
    assert(b(k0) == b(k0));
    let h0 = queue_of(b(k0).u, t)[0];
    assert forall|k: nat| #![trigger b(k)] k0 <= k implies pos(b(k).u, t) == p && queue_of(b(k).u, t).len() > 0 && queue_of(b(k).u, t)[0] == h0
        && queued(b(k).u, t) && shard_of(b(k).u, t) == s0 by {
        assert(on_shard(b, t, s0, k0, k)) by { assert forall|j: nat| #![trigger b(j)] k0 <= j <= k implies shard_of(b(j).u, t) == s0 by { assert(b(j) == b(j)); }; };
        stuck_on_shard_implies_pos_kept(b, t, c, a, m, k0, k);
        assert(!(pos(b(k).u, t) < p));
        queue_inv_implies_queued(b(k).u, t);
    };
}

/// The second part of `stuck_on_shard_without_pos_drop_implies_head_kept`: no step pops the head of `t`'s shard.
proof fn stuck_on_shard_without_pos_drop_implies_no_pop(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat)
    requires
        stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| k0 <= k ==> !(#[trigger] pos(b(k).u, t) < pos(b(k0).u, t)),
    ensures forall|k: nat| #![trigger b(k)] k0 <= k ==> !pops_at(b, k, c, shard_of(b(k0).u, t)),
{
    hide(kc_marks_ok); hide(cpu_frame);
    let s0 = shard_of(b(k0).u, t);
    let p = pos(b(k0).u, t);
    stuck_on_shard_without_pos_drop_implies_pos_kept(b, t, c, a, m, k0);
    assert forall|k: nat| #![trigger b(k)] k0 <= k implies !pops_at(b, k, c, s0) by {
        if pops_at(b, k, c, s0) {
            world_behavior_implies_waiting_step(b, t, k);
            assert(b(k + 1) == b(k + 1));
            assert(pos(b(k + 1).u, t) == p);
        }
    };
}

/// The third part of `stuck_on_shard_without_pos_drop_implies_head_kept`: the head of `t`'s shard is never killed, since a
/// killed thread leaves its queue.
proof fn stuck_on_shard_without_pos_drop_implies_head_unkilled(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat,
    k0: nat)
    requires
        stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| k0 <= k ==> !(#[trigger] pos(b(k).u, t) < pos(b(k0).u, t)),
    ensures forall|k: nat| #![trigger b(k)] k0 <= k ==> !b(k).u.thrd_mp[queue_of(b(k0).u, t)[0]].being_killed,
{
    hide(kc_marks_ok);
    let s0 = shard_of(b(k0).u, t);
    assert(b(k0) == b(k0));
    let h0 = queue_of(b(k0).u, t)[0];
    stuck_on_shard_without_pos_drop_implies_pos_kept(b, t, c, a, m, k0);
    assert forall|k: nat| #![trigger b(k)] k0 <= k implies !b(k).u.thrd_mp[h0].being_killed by {
        if b(k).u.thrd_mp[h0].being_killed {
            assert(queue_of(b(k).u, t)[0] == h0 && queue_of(b(k).u, t).contains(h0));
            assert(leaves_shard_after(b, c, s0, h0, k));
            let k2 = choose|k2: nat| k <= k2 && !(#[trigger] b(k2).u.ctn_mp[c].run_queues[s0 as int].contains(h0));
            assert(b(k2) == b(k2));
            assert(queue_of(b(k2).u, t)[0] == h0 && queue_of(b(k2).u, t).len() > 0);
            assert(queue_of(b(k2).u, t).contains(h0));
        }
    };
}

/// `t` cannot keep its position on its shard from `k0` on while a cpu serves that shard from `ks` on: the scheduler of the shard
/// would pop the head.
proof fn stuck_on_served_shard_without_pos_drop_impossible(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat,
    ks: nat)
    requires
        stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| k0 <= k ==> !(#[trigger] pos(b(k).u, t) < pos(b(k0).u, t)),
        k0 <= ks, cpu_serves_container(b(ks).u, c, shard_of(b(k0).u, t)),
    ensures false,
{
    hide(kc_marks_ok);
    let s0 = shard_of(b(k0).u, t);
    assert(b(k0) == b(k0));
    stuck_on_shard_without_pos_drop_implies_head_kept(b, t, c, a, m, k0);
    // Served: the scheduler of `s0` would switch at every index, but it never pops the head.
    assert(b(ks) == b(ks));
    assert forall|k: nat| #![trigger b(k)] ks <= k implies cpu_serves_container(b(k).u, c, s0) && !(b(k).label is Schedule && b(k).cpu == s0) by {
        assert(on_shard(b, t, s0, ks, k)) by { assert forall|j: nat| #![trigger b(j)] ks <= j <= k implies shard_of(b(j).u, t) == s0 by { assert(b(j) == b(j)); }; };
        stuck_on_shard_implies_served_kept(b, t, c, a, m, ks, k);
        if b(k).label is Schedule && b(k).cpu == s0 { assert(pops_at(b, k, c, s0)); }
    };
    assert forall|k: nat| #![trigger b(k)] ks <= k implies schedule_wanted(b(k).u, s0) by {
        assert(shard_of(b(k).u, t) == s0);
        stuck_ctx_implies_shard_cpu_unmarked(b, t, c, a, m, k);
        assert(shard_queue(b(k).u, c, s0) == queue_of(b(k).u, t));
    };
    assert(index_valid(NUM_CPUS, s0));
    assert(schedule_tick_after(b, s0, ks));
    let k1 = choose|k1: nat| ks <= k1 && #[trigger] schedule_tick_at(b, s0, k1);
    assert(b(k1) == b(k1));
    assert(false);
}

/// `t` cannot keep its position on its shard from `k0` on while no cpu ever serves that shard: the orphan pull of cpu `a` would
/// pop the head.
proof fn stuck_on_orphan_shard_without_pos_drop_impossible(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat)
    requires
        stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
        forall|k: nat| k0 <= k ==> !(#[trigger] pos(b(k).u, t) < pos(b(k0).u, t)),
        forall|k: nat| k0 <= k ==> !(#[trigger] cpu_serves_container(b(k).u, c, shard_of(b(k0).u, t))),
    ensures false,
{
    hide(kc_marks_ok);
    let s0 = shard_of(b(k0).u, t);
    assert(b(k0) == b(k0));
    stuck_on_shard_without_pos_drop_implies_head_kept(b, t, c, a, m, k0);
    // Orphan forever: cpu `a` would pull the head of `s0` with cursor `s0`, but it never pops the head.
    assert(cpu_serves_container(b(k0).u, c, a) && !cpu_serves_container(b(k0).u, c, s0));
    assert(index_valid(NUM_CPUS, s0) && s0 != a);
    assert(orphan_tick_after(b, a, s0, k0));
    let k1 = choose|k1: nat| k0 <= k1 && #[trigger] orphan_tick_at(b, a, s0, k1);
    assert(b(k1) == b(k1));
    let u = b(k1).u;
    assert(!cpu_serves_container(u, c, s0));
    orphan_shard_implies_victim(u, c, s0, a);
    assert(shard_queue(u, c, s0) == queue_of(u, t));
    stuck_ctx_implies_unmarked(b, t, c, a, m, k1);
    if b(k1).cpu == a && b(k1).label == (StepLabel::OrphanPull { cursor: s0 }) { assert(pops_at(b, k1, c, s0)); }
    else {
        // The tick is a state in which `a` carries no kill mark and would pull nothing; but unmarked, it would pull.
        assert(!u.cpu_arr[a as int].being_killed);
        assert(orphan_pull_wanted(u, a, s0));
    }
    assert(false);
}

/// While `t` waits forever on one shard, its position drops: the shard's head pops, by a Schedule of a serving cpu or by
/// an orphan pull of cpu `a`.
proof fn stuck_on_shard_implies_pos_drops(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat) -> (k1: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
    ensures k0 < k1, pos(b(k1).u, t) < pos(b(k0).u, t),
{
    hide(stuck_ctx);
    let s0 = shard_of(b(k0).u, t);
    let p = pos(b(k0).u, t);
    if exists|k: nat| k0 <= k && #[trigger] pos(b(k).u, t) < p {
        let k = choose|k: nat| k0 <= k && #[trigger] pos(b(k).u, t) < p;
        return k;
    }
    if exists|k: nat| k0 <= k && #[trigger] cpu_serves_container(b(k).u, c, s0) {
        let ks = choose|k: nat| k0 <= k && #[trigger] cpu_serves_container(b(k).u, c, s0);
        stuck_on_served_shard_without_pos_drop_impossible(b, t, c, a, m, k0, ks);
    } else {
        stuck_on_orphan_shard_without_pos_drop_impossible(b, t, c, a, m, k0);
    }
    arbitrary()
}

/// `t` cannot wait forever on one shard: its position would drop forever.
proof fn stuck_on_shard_forever_impossible(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k0: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k0, forall|k: nat| #![trigger b(k)] k0 <= k ==> shard_of(b(k).u, t) == shard_of(b(k0).u, t),
    ensures false,
    decreases pos(b(k0).u, t),
{
    let k1 = stuck_on_shard_implies_pos_drops(b, t, c, a, m, k0);
    assert(b(k1) == b(k1));
    stuck_on_shard_forever_impossible(b, t, c, a, m, k1);
}

/// The first index after `k0` at which `t` is off shard `s`, given one.
proof fn first_shard_change(b: Execution<Snap>, t: RwLockThreadPtr, s: CpuId, k0: nat, k: nat) -> (j: nat)
    requires k0 <= k, shard_of(b(k0).u, t) == s, shard_of(b(k).u, t) != s,
    ensures k0 < j <= k, shard_of(b(j).u, t) != s, on_shard(b, t, s, k0, (j - 1) as nat),
    decreases k - k0,
{
    if shard_of(b(k0 + 1).u, t) != s {
        assert(on_shard(b, t, s, k0, k0)) by { assert forall|i: nat| #![trigger b(i)] k0 <= i <= k0 implies shard_of(b(i).u, t) == s by { assert(i == k0); }; };
        k0 + 1
    } else {
        let j = first_shard_change(b, t, s, k0 + 1, k);
        assert(on_shard(b, t, s, k0, (j - 1) as nat)) by {
            assert forall|i: nat| #![trigger b(i)] k0 <= i <= (j - 1) as nat implies shard_of(b(i).u, t) == s by { if i > k0 { assert(b(i) == b(i)); } };
        };
        j
    }
}

/// A step that moves the stuck `t` off its shard is an orphan pull from a shard its cpu does not serve, onto a shard whose
/// cpu serves `t`'s container after the step.
proof fn stuck_move_is_orphan_pull(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat, k: nat)
    requires stuck_ctx(b, t, c, a, m), m <= k, shard_of(b(k + 1).u, t) != shard_of(b(k).u, t),
    ensures !cpu_serves_container(b(k).u, c, shard_of(b(k).u, t)), cpu_serves_container(b(k + 1).u, c, shard_of(b(k + 1).u, t)),
{
    assert(b(k) == b(k) && b(k + 1) == b(k + 1));
    world_behavior_implies_waiting_step(b, t, k);
    if b(k).label is RebalancePull {
        queue_inv_implies_queued(b(k).u, t);
        contains_implies_seq_pos_facts(queue_of(b(k).u, t), t);
        assert(rebalance_pulls(b(k), t));
    }
}

/// `t` cannot wait forever from `m`: it would stay on some shard forever, or leave a served shard by an orphan pull.
proof fn stuck_forever_impossible(b: Execution<Snap>, t: RwLockThreadPtr, c: RwLockContainerPtr, a: CpuId, m: nat)
    requires stuck_ctx(b, t, c, a, m),
    ensures false,
{
    hide(running_killed); hide(kc_marks_ok); hide(world_post_allowed); hide(cpu_frame);
    let s0 = shard_of(b(m).u, t);
    if !exists|k: nat| m <= k && #[trigger] shard_of(b(k).u, t) != s0 { stuck_on_shard_forever_impossible(b, t, c, a, m, m); }
    let k = choose|k: nat| m <= k && #[trigger] shard_of(b(k).u, t) != s0;
    let j1 = first_shard_change(b, t, s0, m, k);
    stuck_move_is_orphan_pull(b, t, c, a, m, (j1 - 1) as nat);
    let s1 = shard_of(b(j1).u, t);
    assert(cpu_serves_container(b(j1).u, c, s1));
    if !exists|k: nat| j1 <= k && #[trigger] shard_of(b(k).u, t) != s1 { stuck_on_shard_forever_impossible(b, t, c, a, m, j1); }
    let k2 = choose|k2: nat| j1 <= k2 && #[trigger] shard_of(b(k2).u, t) != s1;
    let j2 = first_shard_change(b, t, s1, j1, k2);
    stuck_on_shard_implies_served_kept(b, t, c, a, m, j1, (j2 - 1) as nat);
    stuck_move_is_orphan_pull(b, t, c, a, m, (j2 - 1) as nat);
    assert(b((j2 - 1) as nat) == b((j2 - 1) as nat));
}

/// While `t` waits from `i` to `k`, it stays in its container.
proof fn waiting_implies_ctn_kept(b: Execution<Snap>, t: RwLockThreadPtr, i: nat, k: nat)
    requires world_behavior(b), queue_inv(b(0).u), no_kill_container_marks(b(0).u), i <= k, forall|j: nat| #![trigger b(j)] i <= j <= k ==> waiting(b(j).u, t),
    ensures ctn_of(b(k).u, t) == ctn_of(b(i).u, t),
    decreases k - i,
{
    if k > i {
        let j = (k - 1) as nat;
        waiting_implies_ctn_kept(b, t, i, j);
        world_behavior_implies_start_facts_kept(b, j);
        assert(b(j) == b(j) && b(j + 1) == b(k));
        world_behavior_implies_waiting_step(b, t, j);
    }
}

/// The first index after `i` at which `t` does not wait, given one.
proof fn first_not_waiting(b: Execution<Snap>, t: RwLockThreadPtr, i: nat, k: nat) -> (j: nat)
    requires i <= k, waiting(b(i).u, t), !waiting(b(k).u, t),
    ensures i < j <= k, waiting(b((j - 1) as nat).u, t), !waiting(b(j).u, t),
    decreases k - i,
{ if !waiting(b(i + 1).u, t) { i + 1 } else { first_not_waiting(b, t, i + 1, k) } }

/// Part B: in a world behaviour from a state with the run-queue invariant and no `kill_container` mark, under hypotheses
/// (1) to (5), a thread that is not blocked at `i` eventually runs, or is killed or gone.
pub proof fn fair_world_implies_unblocked_thread_eventually_runs(b: Execution<Snap>, t: RwLockThreadPtr, i: nat)
    requires
        world_behavior(b), queue_inv(b(0).u), no_kill_container_marks(b(0).u), unblocked(b(i).u, t),
        timer_ticks_infinitely_often(b), pull_ping_pong_ends(b, t), killed_threads_leave_queues(b), shard_cpu_runs_killed_finitely(b, t),
        container_eventually_served_forever(b, b(i).u.thrd_mp[t].owning_ctn), shard_service_lost_finitely(b, t),
    ensures eventually(lift_state(runs_or_gone(t)))(b, i),
{
    if runs_or_gone(t)(b(i)) { assert(lift_state(runs_or_gone(t))(b, i)); return; }
    assert(waiting(b(i).u, t));
    if exists|k: nat| i <= k && !(#[trigger] waiting(b(k).u, t)) {
        let k = choose|k: nat| i <= k && !(#[trigger] waiting(b(k).u, t));
        let j = first_not_waiting(b, t, i, k);
        world_behavior_implies_start_facts_kept(b, (j - 1) as nat);
        world_behavior_implies_waiting_step(b, t, (j - 1) as nat);
        assert(b(j) == b(((j - 1) as nat) + 1));
        assert(lift_state(runs_or_gone(t))(b, j));
        return;
    }
    let c = ctn_of(b(i).u, t);
    let i1 = choose|i0: nat| #[trigger] no_rebalance_pull_from(b, t, i0);
    let i2 = choose|i0: nat| #[trigger] shard_service_kept_from(b, t, i0);
    let (a, i3) = choose|a: CpuId, i0: nat| #[trigger] serves_from(b, c, a, i0);
    let i4 = choose|i0: nat| #[trigger] shard_cpu_runs_no_killed_from(b, t, i0);
    let m = i + i1 + i2 + i3 + i4;
    assert forall|k: nat| #![trigger b(k)] m <= k implies waiting(b(k).u, t) && ctn_of(b(k).u, t) == c && queue_inv(b(k).u) && kc_marks_ok(b(k).u)
        && !rebalance_pulls(b(k), t) && cpu_serves_container(b(k).u, c, a) && !running_killed(b(k).u, shard_of(b(k).u, t)) by {
        assert forall|j: nat| #![trigger b(j)] i <= j <= k implies waiting(b(j).u, t) by { assert(!!waiting(b(j).u, t)); };
        waiting_implies_ctn_kept(b, t, i, k);
        world_behavior_implies_start_facts_kept(b, k);
    };
    assert forall|k: nat| #![trigger b(k)] m <= k && shard_of(b(k + 1).u, t) == shard_of(b(k).u, t) && cpu_serves_container(b(k).u, c, shard_of(b(k).u, t))
        implies cpu_serves_container(b(k + 1).u, c, shard_of(b(k).u, t)) by {
        assert(b(k + 1) == b(k + 1));
        assert(waiting(b(k).u, t) && waiting(b(k + 1).u, t) && ctn_of(b(k).u, t) == c);
    };
    assert(stuck_ctx(b, t, c, a, m));
    stuck_forever_impossible(b, t, c, a, m);
}
} // verus!
