//! Round 24 (killed-thread reclaim): what one killed-thread reclaim step of `d` changes, shared by the five reclaim labels
//! of `kill_process` and of `thread_exit`. A reclaim step changes no cpu and no process. It changes killed threads `d`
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

verus! {
/// What a reclaim step of `d` does to a thread `t` that stays: nothing; or `t`, killed and write-held by `d`, changes only its
/// descriptors and caller; or `t`, unlocked and waiting for its reply, is scheduled on shard `d` without a callee; or `t`,
/// unlocked and dangling, becomes a killed thread `d` write-holds, without a callee.
pub open spec fn reclaim_thread_kept(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr) -> bool {
    let a = u.thread_map[t];
    let b = u2.thread_map[t];
    ||| b == a
    ||| a.state is KILLED && a.lock_state == (LockStateU::WriteLocked { writer: d }) && b == (ThreadU { endpoint_descriptors: b.endpoint_descriptors, caller: b.caller, ..a })
        && (a.endpoint_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS ==> b.endpoint_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS)
    ||| a.state is WAITING_REPLY && a.lock_state is Unlocked && b == (ThreadU { state: ThreadState::SCHEDULED { cpu_id: d }, callee: None, error_code: b.error_code, ..a })
    ||| a.state is DANGLING && a.lock_state is Unlocked
        && b == (ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: d }, ..a })
}

/// The frame of a reclaim step of `d`: only threads, endpoints, and containers change; no thread or endpoint appears; a
/// removed thread is killed, write-held by `d`, and listed by no process, a remaining one changes as `reclaim_thread_kept` says; a container
/// changes only its run queues, thread and endpoint sets, and 4K quota; an endpoint changes only its holders, or, unlocked,
/// is removed.
pub open spec fn reclaim_frame(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& u2 == (KernelU { thread_map: u2.thread_map, endpoint_map: u2.endpoint_map, container_map: u2.container_map, ..u })
    &&& u2.thread_map.dom().subset_of(u.thread_map.dom())
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) ==> reclaim_thread_kept(u, u2, d, t)
    &&& forall|t: RwLockThreadPtr| #![trigger u.thread_map[t]] u.thread_map.dom().contains(t) && !u2.thread_map.dom().contains(t)
        ==> u.thread_map[t].state is KILLED && u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: d })
            && forall|p: RwLockProcessPtr| #![trigger u.process_map[p].owned_threads.contains(t)] u.process_map.dom().contains(p) ==> !u.process_map[p].owned_threads.contains(t)
    &&& u2.container_map.dom() == u.container_map.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) ==> u2.container_map[c] == (ContainerU {
        scheduler: u2.container_map[c].scheduler, owned_threads: u2.container_map[c].owned_threads, owned_endpoints: u2.container_map[c].owned_endpoints,
        quota_4k: u2.container_map[c].quota_4k, ..u.container_map[c]
    })
    &&& u2.endpoint_map.dom().subset_of(u.endpoint_map.dom())
    &&& forall|e: RwLockEndpointPtr| #![trigger u2.endpoint_map[e]] u.endpoint_map.dom().contains(e)
        ==> u2.endpoint_map.dom().contains(e) && u2.endpoint_map[e] == (EndpointU { owning_threads: u2.endpoint_map[e].owning_threads, ..u.endpoint_map[e] })
            || !u2.endpoint_map.dom().contains(e) && u.endpoint_map[e].lock_state is Unlocked
}

/// No thread becomes scheduled and no run queue changes.
pub open spec fn reclaim_wakes_none(u: KernelU, u2: KernelU) -> bool {
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) && u2.thread_map[t].state is SCHEDULED ==> u2.thread_map[t] == u.thread_map[t]
    &&& forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) ==> u2.container_map[c].scheduler == u.container_map[c].scheduler
}

proof fn descriptor_dropped_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_descriptor_dropped(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2),
{
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let changed = u.thread_map.dom().filter(|t: RwLockThreadPtr| u2.thread_map[t] != u.thread_map[t]);
    if changed =~= Set::<RwLockThreadPtr>::empty() { assert(changed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| changed.contains(t);
    assert(changed.contains(t));
    let thread = u.thread_map[t];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thread_map[t].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
    if dropped =~= Set::<int>::empty() { assert(dropped.len() == 0); }
    let i = choose|i: int| dropped.contains(i);
    assert(dropped.contains(i));
    let ep = thread.endpoint_descriptors[i]->Some_0;
    assert(u.thread_map.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS);
    assert(u2.thread_map.dom() =~= u.thread_map.dom() && u2.endpoint_map.dom() =~= u.endpoint_map.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == t { assert(u2.thread_map[t] == (ThreadU { endpoint_descriptors: u2.thread_map[t].endpoint_descriptors, caller: u2.thread_map[t].caller, ..thread })); }
    };
}

proof fn endpoint_released_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_last_descriptor_released(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2),
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    let changed = u.thread_map.dom().filter(|t: RwLockThreadPtr| u2.thread_map[t] != u.thread_map[t]);
    if changed =~= Set::<RwLockThreadPtr>::empty() { assert(changed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| changed.contains(t);
    assert(changed.contains(t));
    let thread = u.thread_map[t];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thread_map[t].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
    if dropped =~= Set::<int>::empty() { assert(dropped.len() == 0); }
    let i = choose|i: int| dropped.contains(i);
    assert(dropped.contains(i));
    let ep = thread.endpoint_descriptors[i]->Some_0;
    assert(u.thread_map.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS);
    assert(u2.thread_map.dom() =~= u.thread_map.dom());
    assert(u2.container_map.dom() =~= u.container_map.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == t { assert(u2.thread_map[t] == (ThreadU { endpoint_descriptors: u2.thread_map[t].endpoint_descriptors, caller: u2.thread_map[t].caller, ..thread })); }
    };
    assert forall|e: RwLockEndpointPtr| #![trigger u2.endpoint_map[e]] u.endpoint_map.dom().contains(e)
        implies u2.endpoint_map.dom().contains(e) && u2.endpoint_map[e] == (EndpointU { owning_threads: u2.endpoint_map[e].owning_threads, ..u.endpoint_map[e] })
            || !u2.endpoint_map.dom().contains(e) && u.endpoint_map[e].lock_state is Unlocked by {};
}

proof fn caller_woken_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_caller_woken(u, u2, d),
    ensures reclaim_frame(u, u2, d),
{
    reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_thread_ownership_wf);
    let woken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is WAITING_REPLY && u2.thread_map[t].state is SCHEDULED);
    if woken =~= Set::<RwLockThreadPtr>::empty() { assert(woken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| woken.contains(c);
    assert(woken.contains(c));
    let caller = u.thread_map[c];
    let k = caller.callee->Some_0;
    assert(k != c);
    assert(u.container_map.dom().contains(caller.owning_container));
    assert(u2.thread_map.dom() =~= u.thread_map.dom() && u2.container_map.dom() =~= u.container_map.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == k { assert(u2.thread_map[k] == (ThreadU { endpoint_descriptors: u2.thread_map[k].endpoint_descriptors, caller: u2.thread_map[k].caller, ..u.thread_map[k] })); }
    };
}

proof fn caller_taken_over_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_dangling_caller_taken_over(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2),
{
    reveal(kernel_u_killed_thread_dangling_caller_taken_over);
    let taken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is DANGLING && u2.thread_map[t].state is KILLED);
    if taken =~= Set::<RwLockThreadPtr>::empty() { assert(taken.len() == 0); }
    let c = choose|c: RwLockThreadPtr| taken.contains(c);
    assert(taken.contains(c));
    let caller = u.thread_map[c];
    let k = caller.callee->Some_0;
    assert(k != c);
    assert(u2.thread_map.dom() =~= u.thread_map.dom());
    assert forall|x: RwLockThreadPtr| #![trigger u2.thread_map[x]] u2.thread_map.dom().contains(x) implies reclaim_thread_kept(u, u2, d, x) by {
        if x == k { assert(u2.thread_map[k] == (ThreadU { endpoint_descriptors: u2.thread_map[k].endpoint_descriptors, caller: u2.thread_map[k].caller, ..u.thread_map[k] })); }
    };
}

proof fn dangling_reclaimed_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_dangling_thread_reclaimed(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2),
{
    reveal(kernel_u_dangling_thread_reclaimed);
    let removed = u.thread_map.dom().difference(u2.thread_map.dom());
    if removed =~= Set::<RwLockThreadPtr>::empty() { assert(removed.len() == 0); }
    let t = choose|t: RwLockThreadPtr| removed.contains(t);
    assert(removed.contains(t));
    assert(u2.thread_map.dom() =~= u.thread_map.dom().remove(t));
    assert(u2.container_map.dom() =~= u.container_map.dom());
}

/// A reclaim step of `d` has the reclaim frame; one that wakes no caller changes no run queue.
pub proof fn reclaim_step_implies_reclaim_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_killed_thread_reclaim_step(u, u2, d),
    ensures reclaim_frame(u, u2, d),
{
    if kernel_u_killed_thread_descriptor_dropped(u, u2, d) { descriptor_dropped_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_caller_woken(u, u2, d) { caller_woken_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_dangling_caller_taken_over(u, u2, d) { caller_taken_over_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_dangling_thread_reclaimed(u, u2, d) { dangling_reclaimed_implies_reclaim_frame(u, u2, d); }
    else { endpoint_released_implies_reclaim_frame(u, u2, d); }
}

/// A reclaim step of `d` that wakes no caller has the reclaim frame and changes no run queue.
pub proof fn reclaim_step_not_woken_implies_frames(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u),
        kernel_u_killed_thread_descriptor_dropped(u, u2, d) || kernel_u_killed_thread_dangling_caller_taken_over(u, u2, d) || kernel_u_dangling_thread_reclaimed(u, u2, d)
            || kernel_u_killed_thread_last_descriptor_released(u, u2, d),
    ensures reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2),
{
    if kernel_u_killed_thread_descriptor_dropped(u, u2, d) { descriptor_dropped_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_killed_thread_dangling_caller_taken_over(u, u2, d) { caller_taken_over_implies_reclaim_frame(u, u2, d); }
    else if kernel_u_dangling_thread_reclaimed(u, u2, d) { dangling_reclaimed_implies_reclaim_frame(u, u2, d); }
    else { endpoint_released_implies_reclaim_frame(u, u2, d); }
}

/// The reclaim frame is a kill frame of `d`, keeps the tables, every running thread, and every container's locks.
pub proof fn reclaim_frame_implies_kill_d_frame(u: KernelU, u2: KernelU, d: CpuId)
    requires reclaim_frame(u, u2, d),
    ensures
        kill_d_frame(u, u2, d), tables_kept(u, u2),
        forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && u.thread_map[t].state is RUNNING
            ==> u2.thread_map.dom().contains(t) && u2.thread_map[t] == u.thread_map[t],
        forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) ==> u2.container_map[c].lock_state == u.container_map[c].lock_state
            && u2.container_map[c].pcid_allocator_lock == u.container_map[c].pcid_allocator_lock && u2.container_map[c].free_pcids == u.container_map[c].free_pcids
            && u2.container_map[c].cpu_set_lock == u.container_map[c].cpu_set_lock && u2.container_map[c].cpu_set_killed == u.container_map[c].cpu_set_killed,
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && held_by_other(u.thread_map[t].lock_state, d)
        implies u2.thread_map.dom().contains(t) && u2.thread_map[t] == u.thread_map[t] by {
        if !u2.thread_map.dom().contains(t) { assert(u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: d })); }
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && u.thread_map[t].state is RUNNING
        implies u2.thread_map.dom().contains(t) && u2.thread_map[t] == u.thread_map[t] by {
        if !u2.thread_map.dom().contains(t) { assert(u.thread_map[t].state is KILLED); }
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u.thread_map.dom().contains(t) && (u.thread_map[t].state is ZOMBIE || u.thread_map[t].state is KILLED)
        implies u2.thread_map.dom().contains(t) && u2.thread_map[t].owning_proc == u.thread_map[t].owning_proc && u2.thread_map[t].state is KILLED
            || u2.thread_map.dom().contains(t) && u2.thread_map[t].owning_proc == u.thread_map[t].owning_proc && u.thread_map[t].state is ZOMBIE && u2.thread_map[t].state is ZOMBIE
            || !u2.thread_map.dom().contains(t) && u.thread_map[t].state is KILLED && u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        if u2.thread_map.dom().contains(t) { assert(reclaim_thread_kept(u, u2, d, t)); }
    };
    assert forall|c: RwLockContainerPtr| #![trigger u2.container_map[c]] u.container_map.dom().contains(c) implies u2.container_map[c].lock_state == u.container_map[c].lock_state
        && u2.container_map[c].pcid_allocator_lock == u.container_map[c].pcid_allocator_lock && u2.container_map[c].free_pcids == u.container_map[c].free_pcids
        && u2.container_map[c].cpu_set_lock == u.container_map[c].cpu_set_lock && u2.container_map[c].cpu_set_killed == u.container_map[c].cpu_set_killed by {};
    assert forall|e: RwLockEndpointPtr| #![trigger u2.endpoint_map[e]] u.endpoint_map.dom().contains(e) && held_by_other(u.endpoint_map[e].lock_state, d)
        implies u2.endpoint_map.dom().contains(e) && u2.endpoint_map[e].lock_state == u.endpoint_map[e].lock_state by {};
}

/// The reclaim frame keeps every thread well formed.
pub proof fn reclaim_frame_implies_threads_wf(u: KernelU, u2: KernelU, d: CpuId)
    requires threads_wf(u), reclaim_frame(u, u2, d),
    ensures threads_wf(u2),
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies thread_wf_at(u2.thread_map[t]) by {
        assert(thread_wf_at(u.thread_map[t]));
        assert(reclaim_thread_kept(u, u2, d, t));
    };
}

/// The reclaim frame keeps the process tree: a thread a process lists is not the removed one, so it stays.
pub proof fn reclaim_frame_implies_processes_wf(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), processes_wf(u), reclaim_frame(u, u2, d),
    ensures processes_wf(u2),
{
    reveal(kernel_u_process_threads_wf);
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.process_map.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let b = u2.process_map[p];
        assert forall|t: RwLockThreadPtr| #![trigger b.owned_threads.contains(t)] b.owned_threads.contains(t)
            implies !(u2.thread_map[t].state is DANGLING) && u2.thread_map[t].owning_proc == p by {
            assert(u.thread_map.dom().contains(t) && u.process_map[p].owned_threads.contains(t));
            assert(u2.thread_map.dom().contains(t));
            assert(reclaim_thread_kept(u, u2, d, t));
        };
    };
}

/// The reclaim frame of killer `d` keeps its running thread and its holds; a victim it records stays, since its target
/// lists it.
pub proof fn reclaim_frame_implies_kill_holds_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, d), kill_walking(u, d), reclaim_frame(u, u2, d),
    ensures in_kill(u2, d), kill_holds(u2, d), cur_thread(u2, d) == cur_thread(u, d), ctns_shape_same(u, u2),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf);
    reclaim_frame_implies_kill_d_frame(u, u2, d);
    kill_holds_at(u, d);
    let k = u.cpu_array[d as int].current_thread->Some_0;
    assert(u.cpu_array[d as int] == u.cpu_array[d as int]);
    assert(u.thread_map.dom().contains(k) && u.thread_map[k].state is RUNNING);
    assert(cur_thread(u2, d) == cur_thread(u, d));
    assert(kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d) && kill_own(u2, d) == kill_own(u, d));
    if kill_process_stage(u, d) is Thread {
        let v = kill_process_stage(u, d)->Thread_thread;
        let tp = kill_process_target(u, d);
        assert(u.process_map.dom().contains(tp) && u.process_map[tp].owned_threads.contains(v));
        assert(u2.thread_map.dom().contains(v));
        proc_wf_at_of(u, tp);
        assert(reclaim_thread_kept(u, u2, d, v));
        assert(kill_victim_ok(u2, d));
    }
    assert(u2.container_map.dom() =~= u.container_map.dom());
    assert(ctns_shape_same(u, u2));
    if kill_ctn(u, d) { ctns_shape_same_implies_kc_holds_kept(u, u2, d); }
    assert(kill_walk_holds(u2, d));
}
} // verus!
