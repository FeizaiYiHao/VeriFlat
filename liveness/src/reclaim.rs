//! Round 24 (killed-thread reclaim): what one killed-thread reclaim step of `d` changes, shared by the five reclaim labels
//! of `kill_process` and of `thread_exit`. A reclaim step changes no cpu, and no process but the 4K quota of the killer's
//! process `d` write-holds (round 35: the two crediting reclaim steps of a process kill). It changes killed threads `d`
//! write-holds (a descriptor or the caller link), the unlocked caller of such a thread (woken onto shard `d`, or, dangling,
//! taken over as a killed thread `d` write-holds), unlocked endpoints (one reference fewer, or released), and the
//! containers' run queues, thread and endpoint sets, and 4K quotas; it removes at most one killed thread `d` write-holds
//! (`reclaim_frame`), which no process lists (`kernel_u_dangling_thread_reclaimed`, since 234433b9), so the process tree and
//! a killer's victim stay (`reclaim_frame_implies_processes_wf`, `reclaim_frame_implies_kill_holds_kept`).
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::family_kill::*;
use crate::kill_steps::*;
use crate::run_queue::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_noninterference::ni_kill_empty::*;

verus! {
/// What a reclaim step of `d` does to a thread `t` that stays: nothing; or `t`, killed and write-held by `d`, changes only its
/// descriptors and caller; or `t`, unlocked and waiting for its reply, is scheduled on shard `d` without a callee; or `t`,
/// unlocked and dangling, becomes write-held by `d`.
pub open spec fn reclaim_thread_kept(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr) -> bool {
    let a = u.thrd_mp[t];
    let b = u2.thrd_mp[t];
    ||| b == a
    ||| (a.state is KILLED || a.state is WAITING_REPLY) && a.lock_state == (LockStateU::WriteLocked { writer: d })
        && b == (ThreadU { edp_descriptors: b.edp_descriptors, caller: b.caller, ..a })
        && (a.edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS ==> b.edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS)
    ||| a.state is WAITING_REPLY && a.lock_state is Unlocked && b == (ThreadU { state: ThreadState::SCHEDULED { cpu_id: d }, callee: None, pending_ret: b.pending_ret, ..a })
    ||| a.state is DANGLING && a.lock_state is Unlocked && b == (ThreadU { lock_state: LockStateU::WriteLocked { writer: d }, ..a })
    ||| a.state is WAITING_REPLY && a.lock_state is Unlocked
        && b == (ThreadU { lock_state: LockStateU::WriteLocked { writer: d }, edp_descriptors: b.edp_descriptors, caller: b.caller, ..a })
        && (a.edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS ==> b.edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS)
}

/// The frame of a reclaim step of `d`: only threads, endpoints, containers, and the 4K quota of processes `d` write-holds (the
/// killer's process, credited during a process kill) change; no thread or endpoint appears; a removed thread is killed,
/// write-held by `d`, and listed by no process, a remaining one changes as `reclaim_thread_kept` says; a container changes only
/// its run queues, thread and endpoint sets, and 4K quota; an endpoint changes only its holders, or, unlocked, is removed.
pub open spec fn reclaim_frame(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& u2 == (KernelU { thrd_mp: u2.thrd_mp, edp_mp: u2.edp_mp, ctn_mp: u2.ctn_mp, prc_mp: u2.prc_mp, ..u })
    &&& u2.prc_mp == u.prc_mp || {
        let kp = u.cpu_arr[d as int].current_prc->Some_0;
        &&& u.prc_mp.dom().contains(kp)
        &&& u.prc_mp[kp].lock_state is WriteLocked
        &&& u2.prc_mp == u.prc_mp.insert(kp, ProcessU { quota_4k: u2.prc_mp[kp].quota_4k, ..u.prc_mp[kp] })
    }
    &&& u2.thrd_mp.dom().subset_of(u.thrd_mp.dom())
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) ==> reclaim_thread_kept(u, u2, d, t)
    &&& forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t]] u.thrd_mp.dom().contains(t) && !u2.thrd_mp.dom().contains(t)
        ==> u.thrd_mp[t].state is KILLED && u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d })
            && (forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].owned_thrds.contains(t)] u.prc_mp.dom().contains(p) ==> !u.prc_mp[p].owned_thrds.contains(t))
            || u.thrd_mp[t].state is DANGLING
    &&& u2.ctn_mp.dom() == u.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c] == (ContainerU {
        run_queues: u2.ctn_mp[c].run_queues, owned_thrds: u2.ctn_mp[c].owned_thrds, owned_edps: u2.ctn_mp[c].owned_edps,
        quota_4k: u2.ctn_mp[c].quota_4k, ..u.ctn_mp[c]
    })
    &&& u2.edp_mp.dom().subset_of(u.edp_mp.dom())
    &&& forall|e: RwLockEndpointPtr| #![trigger u2.edp_mp[e]] u.edp_mp.dom().contains(e)
        ==> u2.edp_mp.dom().contains(e) && u2.edp_mp[e] == (EndpointU { owning_thrds: u2.edp_mp[e].owning_thrds, ..u.edp_mp[e] })
            || !u2.edp_mp.dom().contains(e) && u.edp_mp[e].lock_state is Unlocked
}

/// No thread becomes scheduled and no run queue changes.
pub open spec fn reclaim_wakes_none(u: KernelU, u2: KernelU) -> bool {
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].state is SCHEDULED ==> u2.thrd_mp[t] == u.thrd_mp[t]
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues
}

proof fn descriptor_dropped_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_killed_thread_descriptor_dropped(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u2.prc_mp == u.prc_mp, u2.thrd_mp.dom() == u.thrd_mp.dom(),
{
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
    if changed =~= Set::<RwLockThreadPtr>::empty() { assert(changed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| changed.contains(t);
    assert(changed.contains(t));
    let thread = u.thrd_mp[t];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
    if dropped =~= Set::<int>::empty() { assert(dropped.len() == 0); }
    let i = choose|i: int| dropped.contains(i);
    assert(dropped.contains(i));
    let ep = thread.edp_descriptors[i]->Some_0;
    assert(u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS);
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom() && u2.edp_mp.dom() =~= u.edp_mp.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == t { assert(u2.thrd_mp[t] == (ThreadU { edp_descriptors: u2.thrd_mp[t].edp_descriptors, caller: u2.thrd_mp[t].caller, ..thread })); }
    };
}

proof fn endpoint_released_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_killed_thread_last_descriptor_released(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u2.prc_mp == u.prc_mp, u2.thrd_mp.dom() == u.thrd_mp.dom(),
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
    if changed =~= Set::<RwLockThreadPtr>::empty() { assert(changed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| changed.contains(t);
    assert(changed.contains(t));
    let thread = u.thrd_mp[t];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
    if dropped =~= Set::<int>::empty() { assert(dropped.len() == 0); }
    let i = choose|i: int| dropped.contains(i);
    assert(dropped.contains(i));
    let ep = thread.edp_descriptors[i]->Some_0;
    assert(u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS);
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == t { assert(u2.thrd_mp[t] == (ThreadU { edp_descriptors: u2.thrd_mp[t].edp_descriptors, caller: u2.thrd_mp[t].caller, ..thread })); }
    };
    assert forall|e: RwLockEndpointPtr| #![trigger u2.edp_mp[e]] u.edp_mp.dom().contains(e)
        implies u2.edp_mp.dom().contains(e) && u2.edp_mp[e] == (EndpointU { owning_thrds: u2.edp_mp[e].owning_thrds, ..u.edp_mp[e] })
            || !u2.edp_mp.dom().contains(e) && u.edp_mp[e].lock_state is Unlocked by {};
}

proof fn caller_woken_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_caller_woken(u, u2, d),
    ensures reclaim_frame(u, u2, d), u2.prc_mp == u.prc_mp, removed_threads_held(u, u2, d),
{
    reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_thread_ownership_wf);
    let woken = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].state is WAITING_REPLY && u2.thrd_mp[t].state is SCHEDULED);
    if woken =~= Set::<RwLockThreadPtr>::empty() { assert(woken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| woken.contains(c);
    assert(woken.contains(c));
    let caller = u.thrd_mp[c];
    let k = caller.callee->Some_0;
    assert(k != c);
    assert(u.ctn_mp.dom().contains(caller.owning_ctn));
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom() && u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == k { assert(u2.thrd_mp[k] == (ThreadU { edp_descriptors: u2.thrd_mp[k].edp_descriptors, caller: u2.thrd_mp[k].caller, ..u.thrd_mp[k] })); }
    };
}

proof fn dead_caller_locked_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_dead_caller_locked(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u2.prc_mp == u.prc_mp, removed_threads_held(u, u2, d),
{
    reveal(kernel_u_killed_thread_dead_caller_locked);
    let locked = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].lock_state is Unlocked && u2.thrd_mp.dom().contains(t)
        && u2.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d }));
    if locked =~= Set::<RwLockThreadPtr>::empty() { assert(locked.len() == 0); }
    let c = choose|c: RwLockThreadPtr| locked.contains(c);
    assert(locked.contains(c));
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {};
}

/// The process a killed-thread reclaim step of `d` may credit, the killer's process during a process kill, is write-held by `d`.
pub open spec fn reclaim_refund_process_held(u: KernelU, d: CpuId) -> bool {
    let cpu = u.cpu_arr[d as int];
    cpu.current_prc is Some && u.prc_mp.dom().contains(cpu.current_prc->Some_0) && u.prc_mp[cpu.current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: d })
}


proof fn dead_caller_freed_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_dead_caller_freed(u, u2, d), kill_process_middle_step_pre(u, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), removed_threads_held(u, u2, d),
{
    reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kill_process_middle_step_pre);
    let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
    if removed =~= Set::<RwLockThreadPtr>::empty() { assert(removed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| removed.contains(t);
    assert(removed.contains(t));
    let k = u.thrd_mp[t].callee->Some_0;
    assert(k != t);
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(t));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom() && u2.prc_mp.dom() =~= u.prc_mp.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == k { assert(u2.thrd_mp[k] == (ThreadU { edp_descriptors: u2.thrd_mp[k].edp_descriptors, caller: u2.thrd_mp[k].caller, ..u.thrd_mp[k] })); }
    };
    assert(u2 == (KernelU { thrd_mp: u2.thrd_mp, edp_mp: u2.edp_mp, ctn_mp: u2.ctn_mp, prc_mp: u2.prc_mp, ..u }));
    let kp = u.cpu_arr[d as int].current_prc->Some_0;
    assert(u2.prc_mp == u.prc_mp || {
        &&& u.prc_mp.dom().contains(kp)
        &&& u.prc_mp[kp].lock_state is WriteLocked
        &&& u2.prc_mp == u.prc_mp.insert(kp, ProcessU { quota_4k: u2.prc_mp[kp].quota_4k, ..u.prc_mp[kp] })
    });
    assert(u2.thrd_mp.dom().subset_of(u.thrd_mp.dom()));
    assert forall|x: RwLockThreadPtr| #![trigger u.thrd_mp[x]] u.thrd_mp.dom().contains(x) && !u2.thrd_mp.dom().contains(x)
        implies u.thrd_mp[x].state is DANGLING && (u.thrd_mp[x].lock_state is Unlocked || u.thrd_mp[x].lock_state == (LockStateU::WriteLocked { writer: d })) by {
        assert(x == t);
    };
    assert(u2.edp_mp.dom().subset_of(u.edp_mp.dom()));
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) && u2.thrd_mp[x].state is SCHEDULED implies u2.thrd_mp[x] == u.thrd_mp[x] by {
        if x == k { assert(u.thrd_mp[k].state is KILLED); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c] == (ContainerU {
        run_queues: u2.ctn_mp[c].run_queues, owned_thrds: u2.ctn_mp[c].owned_thrds, owned_edps: u2.ctn_mp[c].owned_edps, quota_4k: u2.ctn_mp[c].quota_4k, ..u.ctn_mp[c]
    }) by {};
}

proof fn dangling_reclaimed_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_dangling_thread_reclaimed(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u2.prc_mp == u.prc_mp, removed_threads_held(u, u2, d),
{
    reveal(kernel_u_dangling_thread_reclaimed);
    let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
    if removed =~= Set::<RwLockThreadPtr>::empty() { assert(removed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| removed.contains(t);
    assert(removed.contains(t));
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(t));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
}

proof fn endpoint_released_to_killer_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u2.thrd_mp.dom() == u.thrd_mp.dom(),
{
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
    if changed =~= Set::<RwLockThreadPtr>::empty() { assert(changed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| changed.contains(t);
    assert(changed.contains(t));
    let thread = u.thrd_mp[t];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
    if dropped =~= Set::<int>::empty() { assert(dropped.len() == 0); }
    let i = choose|i: int| dropped.contains(i);
    assert(dropped.contains(i));
    assert(u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS);
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom() && u2.prc_mp.dom() =~= u.prc_mp.dom());
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == t { assert(u2.thrd_mp[t] == (ThreadU { edp_descriptors: u2.thrd_mp[t].edp_descriptors, caller: u2.thrd_mp[t].caller, ..thread })); }
    };
    assert forall|e: RwLockEndpointPtr| #![trigger u2.edp_mp[e]] u.edp_mp.dom().contains(e)
        implies u2.edp_mp.dom().contains(e) && u2.edp_mp[e] == (EndpointU { owning_thrds: u2.edp_mp[e].owning_thrds, ..u.edp_mp[e] })
            || !u2.edp_mp.dom().contains(e) && u.edp_mp[e].lock_state is Unlocked by {};
}

proof fn dangling_reclaimed_to_killer_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), removed_threads_held(u, u2, d),
{
    reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process);
    let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
    if removed =~= Set::<RwLockThreadPtr>::empty() { assert(removed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| removed.contains(t);
    assert(removed.contains(t));
    assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(t));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom() && u2.prc_mp.dom() =~= u.prc_mp.dom());
}

/// A reclaim step of `d` has the reclaim frame; one that credits no killer's process changes no process.
pub proof fn reclaim_step_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_reclaim_step(u, u2, d), kill_process_middle_step_pre(u, d),
    ensures
        reclaim_frame(u, u2, d),
        removed_threads_held(u, u2, d),
        !kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d) && !kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d)
            && !kernel_u_killed_thread_dead_caller_freed(u, u2, d) ==> u2.prc_mp == u.prc_mp,
{
    reveal(kernel_u_killed_thread_reclaim_step);
    if kernel_u_killed_thread_descriptor_dropped(u, u2, d) { descriptor_dropped_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_caller_woken(u, u2, d) { caller_woken_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_dead_caller_locked(u, u2, d) { dead_caller_locked_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_dangling_thread_reclaimed(u, u2, d) { dangling_reclaimed_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d) { dangling_reclaimed_to_killer_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_last_descriptor_released(u, u2, d) { endpoint_released_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d) { endpoint_released_to_killer_implies_reclaim_frame(u, u2, d); }
    else { dead_caller_freed_implies_reclaim_frame(u, u2, d); }
}

/// A reclaim step of `d` that wakes no caller has the reclaim frame and changes no run queue.
pub proof fn reclaim_step_not_woken_implies_frames(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u),
        kill_process_middle_step_pre(u, d),
        kernel_u_killed_thread_descriptor_dropped(u, u2, d) || kernel_u_killed_thread_dead_caller_locked(u, u2, d) || kernel_u_killed_thread_dead_caller_freed(u, u2, d)
            || kernel_u_dangling_thread_reclaimed(u, u2, d)
            || kernel_u_killed_thread_last_descriptor_released(u, u2, d) || kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d)
            || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2),
{
    if kernel_u_killed_thread_descriptor_dropped(u, u2, d) { descriptor_dropped_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_dead_caller_locked(u, u2, d) { dead_caller_locked_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_dead_caller_freed(u, u2, d) { dead_caller_freed_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_dangling_thread_reclaimed(u, u2, d) { dangling_reclaimed_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d) { dangling_reclaimed_to_killer_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_last_descriptor_released(u, u2, d) { endpoint_released_implies_reclaim_frame(u, u2, d); }
    else { endpoint_released_to_killer_implies_reclaim_frame(u, u2, d); }
}

/// A descriptor step of a kill's waiting first thread, or the step that write-locks it with its dead caller, has the reclaim
/// frame, wakes no thread, removes none, and starts from a middle kill step.
pub proof fn kill_waiting_step_implies_reclaim_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        labeled_step(l, u, u2, d),
        l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller
            || l is KillProcessLockDeadCaller,
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u2.thrd_mp.dom() == u.thrd_mp.dom(), removed_threads_held(u, u2, d), kill_process_middle_step_pre(u, d),
{
    let v = kill_process_victim(u, d);
    if l is KillProcessLockDeadCaller {
        reveal(kill_process_lock_dead_caller_step);
        let c = kill_process_victim_caller(u, d);
        assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
        assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
            if x == v && u.thrd_mp[v].lock_state is Unlocked {
                assert(u2.thrd_mp[v] == (ThreadU { lock_state: LockStateU::WriteLocked { writer: d }, edp_descriptors: u2.thrd_mp[v].edp_descriptors, caller: u2.thrd_mp[v].caller, ..u.thrd_mp[v] }));
            }
        };
    } else {
        let h = kill_process_waiting_victim_held(u, d);
        if l is KillProcessWaitingDescriptorDropped { descriptor_dropped_implies_reclaim_frame(h, u2, d); }
        else if l is KillProcessWaitingEndpointReleased { endpoint_released_implies_reclaim_frame(h, u2, d); }
        else { endpoint_released_to_killer_implies_reclaim_frame(h, u2, d); }
        assert(h.thrd_mp.dom() =~= u.thrd_mp.dom());
        if u.thrd_mp[v].lock_state == (LockStateU::WriteLocked { writer: d }) { assert(h.thrd_mp =~= u.thrd_mp); }
        assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
            assert(reclaim_thread_kept(h, u2, d, x));
            if x == v && u.thrd_mp[v].lock_state is Unlocked {
                assert(u2.thrd_mp[v] == (ThreadU { lock_state: LockStateU::WriteLocked { writer: d }, edp_descriptors: u2.thrd_mp[v].edp_descriptors, caller: u2.thrd_mp[v].caller, ..u.thrd_mp[v] }));
            }
        };
        assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].state is SCHEDULED implies u2.thrd_mp[t] == u.thrd_mp[t] by {
            assert(reclaim_thread_kept(h, u2, d, t));
        };
    }
}

/// The reclaim frame is a kill frame of `d`, keeps the tables, every running thread, and every container's locks.
pub proof fn reclaim_frame_implies_kill_d_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires reclaim_frame(u, u2, d), reclaim_refund_process_held(u, d) || u2.prc_mp == u.prc_mp, removed_threads_held(u, u2, d),
    ensures
        kill_d_frame(u, u2, d), tables_kept(u, u2),
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING
            ==> u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t] == u.thrd_mp[t],
        forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
            && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids
            && u2.ctn_mp[c].cpu_set_lock == u.ctn_mp[c].cpu_set_lock && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed,
{
    let kp = u.cpu_arr[d as int].current_prc->Some_0;
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        implies u2.prc_mp.dom().contains(p) && proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) by {
        if u2.prc_mp != u.prc_mp && p == kp { assert(u.prc_mp[kp].lock_state == (LockStateU::WriteLocked { writer: d })); }
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && held_by_other(u.thrd_mp[t].lock_state, d)
        implies u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t] == u.thrd_mp[t] by {
        assert(u.thrd_mp[t].lock_state is WriteLocked);
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING
        implies u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t] == u.thrd_mp[t] by {
        if !u2.thrd_mp.dom().contains(t) { assert(u.thrd_mp[t].state is KILLED || u.thrd_mp[t].state is DANGLING); }
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && (u.thrd_mp[t].state is ZOMBIE || u.thrd_mp[t].state is KILLED)
        implies u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc && u2.thrd_mp[t].state is KILLED
            || u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc && u.thrd_mp[t].state is ZOMBIE && u2.thrd_mp[t].state is ZOMBIE
            || !u2.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is KILLED && u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        if u2.thrd_mp.dom().contains(t) { assert(reclaim_thread_kept(u, u2, d, t)); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
        && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids
        && u2.ctn_mp[c].cpu_set_lock == u.ctn_mp[c].cpu_set_lock && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {};
    assert forall|e: RwLockEndpointPtr| #![trigger u2.edp_mp[e]] u.edp_mp.dom().contains(e) && held_by_other(u.edp_mp[e].lock_state, d)
        implies u2.edp_mp.dom().contains(e) && u2.edp_mp[e].lock_state == u.edp_mp[e].lock_state by {};
}

/// The reclaim frame keeps every thread's syscall progress, and every running thread.
pub proof fn reclaim_frame_implies_progress_and_running_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires reclaim_frame(u, u2, d),
    ensures
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) ==> u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress,
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING ==> u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t] == u.thrd_mp[t],
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress by {
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING implies u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t] == u.thrd_mp[t] by {
        if !u2.thrd_mp.dom().contains(t) { assert(u.thrd_mp[t].state is KILLED || u.thrd_mp[t].state is DANGLING); }
        assert(reclaim_thread_kept(u, u2, d, t));
    };
}

/// The reclaim frame keeps every thread well formed.
pub proof fn reclaim_frame_implies_threads_wf(u: KernelU, u2: KernelU, d: CpuId)
    requires threads_wf(u), reclaim_frame(u, u2, d),
    ensures threads_wf(u2),
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
        assert(thread_wf_at(u.thrd_mp[t]));
        assert(reclaim_thread_kept(u, u2, d, t));
    };
}

/// The reclaim frame keeps the process tree: a thread a process lists is not the removed one, so it stays.
pub proof fn reclaim_frame_implies_processes_wf(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), processes_wf(u), reclaim_frame(u, u2, d),
    ensures processes_wf(u2),
{
    reveal(kernel_u_process_threads_wf);
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let b = u2.prc_mp[p];
        assert forall|t: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t)] b.owned_thrds.contains(t)
            implies !(u2.thrd_mp[t].state is DANGLING) && u2.thrd_mp[t].owning_prc == p by {
            assert(u.thrd_mp.dom().contains(t) && u.prc_mp[p].owned_thrds.contains(t));
            assert(!(u.thrd_mp[t].state is DANGLING));
            assert(u2.thrd_mp.dom().contains(t));
            assert(reclaim_thread_kept(u, u2, d, t));
        };
    };
}

/// The reclaim frame of killer `d` keeps its running thread and its holds; a victim it records stays, since its target
/// lists it.
pub proof fn reclaim_frame_implies_kill_holds_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, d), kill_walking(u, d), reclaim_frame(u, u2, d), removed_threads_held(u, u2, d),
    ensures in_kill(u2, d), kill_holds(u2, d), cur_thread(u2, d) == cur_thread(u, d), ctns_shape_same(u, u2),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf);
    kill_holds_at(u, d);
    assert(reclaim_refund_process_held(u, d));
    reclaim_frame_implies_kill_d_frame(u, u2, d);
    let k = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(u.thrd_mp.dom().contains(k) && u.thrd_mp[k].state is RUNNING);
    assert(cur_thread(u2, d) == cur_thread(u, d));
    assert(kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d) && kill_own(u2, d) == kill_own(u, d));
    if kill_process_stage(u, d) is Thread {
        let v = kill_process_stage(u, d)->Thread_thrd_ptr;
        let tp = kill_process_target(u, d);
        assert(u.prc_mp.dom().contains(tp) && u.prc_mp[tp].owned_thrds.contains(v));
        assert(u2.thrd_mp.dom().contains(v));
        proc_wf_at_of(u, tp);
        assert(reclaim_thread_kept(u, u2, d, v));
        assert(kill_victim_ok(u2, d));
    }
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    if kill_ctn(u, d) { ctns_shape_same_implies_kc_holds_kept(u, u2, d); }
    assert(kill_walk_holds(u2, d));
}
} // verus!
