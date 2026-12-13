//! Round 24 (killed-thread reclaim): a cpu inside `kill_process` (away from its own process) or inside `thread_exit` (at its
//! descriptor stage) that write-holds a killed thread of the container it reclaims in has an enabled reclaim step for that
//! thread once the objects the step needs are free (`reclaim_wanted_free`). The shape some reclaim step accepts (a last
//! reference has no waiters, a caller waits on the thread, a thread without a caller has no callee) follows from
//! `kernel_u_endpoint_waiter_holds_wf` and `kernel_u_thread_caller_wf` (G32 to G34, closed). The step is the kernel's order
//! for one thread: its lowest descriptor first (dropped while another descriptor holds the endpoint, released with the
//! endpoint otherwise), then its caller (woken, or taken over when dangling), then the thread itself.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::family_kill::*;
use crate::family_exit::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;

verus! {
/// The ten killed-thread reclaim labels.
pub open spec fn reclaim_label(l: StepLabel) -> bool { kill_reclaim_label(l) || exit_reclaim_label(l) }

/// `c` may take reclaim steps: it is inside a kill away from its own process, or inside an exit at its descriptor stage.
pub open spec fn reclaimer(u: KernelU, c: CpuId) -> bool {
    ||| in_kill(u, c) && kill_walking(u, c) && kill_process_target(u, c) != kill_own(u, c)
    ||| in_exit(u, c) && cur_thread(u, c).syscall_progress->Some_0 is ThreadExit
}

/// The container whose threads reclaimer `c` may change: its target's for a kill, its own for an exit.
pub open spec fn reclaim_container(u: KernelU, c: CpuId) -> RwLockContainerPtr {
    if in_kill(u, c) { u.process_map[kill_process_target(u, c)].owning_container } else { cur_thread(u, c).owning_container }
}

/// `t` is a killed thread of the reclaimed container that `c` write-holds and that no process lists any more (the kernel
/// reclaims a kill's victim only after unlinking it; U's dangling reclaim requires it since 234433b9).
pub open spec fn reclaim_held(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> bool {
    &&& u.thread_map.dom().contains(t)
    &&& forall|p: RwLockProcessPtr| #![trigger u.process_map[p].owned_threads.contains(t)] u.process_map.dom().contains(p) ==> !u.process_map[p].owned_threads.contains(t)
    &&& u.thread_map[t].state is KILLED
    &&& u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thread_map[t].owning_container == reclaim_container(u, c)
}

/// The lowest descriptor of `t` holding an endpoint, or `MAX_NUM_ENDPOINT_DESCRIPTORS`.
pub open spec fn reclaim_next_desc(u: KernelU, t: RwLockThreadPtr) -> int { exit_first_desc(u.thread_map[t], 0) }

/// The objects the next reclaim step of `t` locks or needs unlocked: the endpoint of its lowest descriptor, else its caller.
pub open spec fn reclaim_wanted_free(u: KernelU, t: RwLockThreadPtr) -> bool {
    let th = u.thread_map[t];
    let i = reclaim_next_desc(u, t);
    &&& i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.endpoint_map[th.endpoint_descriptors[i]->Some_0].lock_state is Unlocked
    &&& i >= MAX_NUM_ENDPOINT_DESCRIPTORS && th.caller is Some ==> u.thread_map[th.caller->Some_0].lock_state is Unlocked
}

/// Some reclaim step of `c` is enabled.
pub open spec fn reclaim_enabled(u: KernelU, c: CpuId) -> bool { exists|l: StepLabel, u2: KernelU| #[trigger] labeled_step(l, u, u2, c) && reclaim_label(l) }

/// The step changes or removes no thread but `t` and `x`.
pub open spec fn reclaim_changes_only(u: KernelU, u2: KernelU, t: RwLockThreadPtr, x: RwLockThreadPtr) -> bool {
    forall|y: RwLockThreadPtr| #![trigger u.thread_map[y]] u.thread_map.dom().contains(y) && (!u2.thread_map.dom().contains(y) || u2.thread_map[y] != u.thread_map[y])
        ==> y == t || y == x
}

proof fn descriptor_dropped_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr, i: int) -> (u2: KernelU)
    requires
        u.thread_map.dom().contains(t), u.thread_map[t].state is KILLED, u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thread_map[t].endpoint_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS, 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS,
        u.thread_map[t].endpoint_descriptors[i] is Some,
        forall|j: int| #![trigger u.thread_map[t].endpoint_descriptors[j]] 0 <= j < i ==> u.thread_map[t].endpoint_descriptors[j] is None,
        u.endpoint_map.dom().contains(u.thread_map[t].endpoint_descriptors[i]->Some_0),
        u.endpoint_map[u.thread_map[t].endpoint_descriptors[i]->Some_0].lock_state is Unlocked,
        u.endpoint_map[u.thread_map[t].endpoint_descriptors[i]->Some_0].owning_threads.len() > 1,
    ensures kernel_u_killed_thread_descriptor_dropped(u, u2, c), reclaim_changes_only(u, u2, t, t),
{
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let th = u.thread_map[t];
    let e = th.endpoint_descriptors[i]->Some_0;
    let ep = u.endpoint_map[e];
    let u2 = KernelU {
        thread_map: u.thread_map.insert(t, ThreadU { endpoint_descriptors: th.endpoint_descriptors.update(i, None), ..th }),
        endpoint_map: u.endpoint_map.insert(e, EndpointU { owning_threads: ep.owning_threads.remove((t, i as EndpointIdx)), ..ep }),
        ..u
    };
    assert(u2.thread_map[t] != th) by { assert(u2.thread_map[t].endpoint_descriptors[i] != th.endpoint_descriptors[i]); };
    let changed = u.thread_map.dom().filter(|x: RwLockThreadPtr| u2.thread_map[x] != u.thread_map[x]);
    assert(changed =~= set![t]);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thread_map[t].endpoint_descriptors[j] != th.endpoint_descriptors[j]);
    assert(dropped =~= set![i]);
    assert(changed.len() == 1 && dropped.len() == 1);
    u2
}

proof fn endpoint_released_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr, i: int) -> (u2: KernelU)
    requires
        u.thread_map.dom().contains(t), u.thread_map[t].state is KILLED, u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thread_map[t].endpoint_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS, 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS,
        u.thread_map[t].endpoint_descriptors[i] is Some,
        forall|j: int| #![trigger u.thread_map[t].endpoint_descriptors[j]] 0 <= j < i ==> u.thread_map[t].endpoint_descriptors[j] is None,
        u.endpoint_map.dom().contains(u.thread_map[t].endpoint_descriptors[i]->Some_0),
        u.endpoint_map[u.thread_map[t].endpoint_descriptors[i]->Some_0].lock_state is Unlocked,
        u.endpoint_map[u.thread_map[t].endpoint_descriptors[i]->Some_0].owning_threads == set![(t, i as EndpointIdx)],
        u.endpoint_map[u.thread_map[t].endpoint_descriptors[i]->Some_0].queue == Seq::<RwLockThreadPtr>::empty(),
    ensures kernel_u_killed_thread_last_descriptor_released(u, u2, c), reclaim_changes_only(u, u2, t, t),
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    let th = u.thread_map[t];
    let e = th.endpoint_descriptors[i]->Some_0;
    let ep = u.endpoint_map[e];
    let cm = Map::new(u.container_map.dom(), |cc: RwLockContainerPtr| {
        let container = u.container_map[cc];
        ContainerU {
            owned_endpoints: if cc == ep.owning_container { container.owned_endpoints.remove(e) } else { container.owned_endpoints },
            quota_4k: if container.owned_pages.contains(e) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    });
    let u2 = KernelU { container_map: cm, thread_map: u.thread_map.insert(t, ThreadU { endpoint_descriptors: th.endpoint_descriptors.update(i, None), ..th }), endpoint_map: u.endpoint_map.remove(e), ..u };
    assert(u2.thread_map[t] != th) by { assert(u2.thread_map[t].endpoint_descriptors[i] != th.endpoint_descriptors[i]); };
    let changed = u.thread_map.dom().filter(|x: RwLockThreadPtr| u2.thread_map[x] != u.thread_map[x]);
    assert(changed =~= set![t]);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thread_map[t].endpoint_descriptors[j] != th.endpoint_descriptors[j]);
    assert(dropped =~= set![i]);
    assert(changed.len() == 1 && dropped.len() == 1);
    assert(kernel_u_endpoint_released(u, u2, t, i));
    u2
}

proof fn caller_woken_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        u.thread_map.dom().contains(t), u.thread_map[t].state is KILLED, u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thread_map[t].caller is Some, u.thread_map.dom().contains(u.thread_map[t].caller->Some_0),
        u.thread_map[u.thread_map[t].caller->Some_0].state is WAITING_REPLY, u.thread_map[u.thread_map[t].caller->Some_0].lock_state is Unlocked,
        u.thread_map[u.thread_map[t].caller->Some_0].callee == Some(t),
    ensures kernel_u_killed_thread_caller_woken(u, u2, c), reclaim_changes_only(u, u2, t, u.thread_map[t].caller->Some_0),
{
    reveal(kernel_u_killed_thread_caller_woken);
    let th = u.thread_map[t];
    let cl = th.caller->Some_0;
    let caller = u.thread_map[cl];
    let ctn = u.container_map[caller.owning_container];
    assert(cl != t);
    let u2 = KernelU {
        container_map: u.container_map.insert(caller.owning_container, ContainerU {
            scheduler: ctn.scheduler.update(c as int, ctn.scheduler[c as int].push(cl)), ..ctn
        }),
        thread_map: u.thread_map.insert(t, ThreadU { caller: None, ..th }).insert(cl, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id: c }, callee: None, error_code: Some(callee_exited_result(caller.state)), ..caller
        }),
        ..u
    };
    let woken = u.thread_map.dom().filter(|x: RwLockThreadPtr| u.thread_map[x].state is WAITING_REPLY && u2.thread_map[x].state is SCHEDULED);
    assert(woken =~= set![cl]);
    assert(woken.len() == 1);
    u2
}

proof fn caller_taken_over_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        u.thread_map.dom().contains(t), u.thread_map[t].state is KILLED, u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thread_map[t].caller is Some, u.thread_map.dom().contains(u.thread_map[t].caller->Some_0),
        u.thread_map[u.thread_map[t].caller->Some_0].state is DANGLING, u.thread_map[u.thread_map[t].caller->Some_0].lock_state is Unlocked,
        u.thread_map[u.thread_map[t].caller->Some_0].callee == Some(t),
    ensures kernel_u_killed_thread_dangling_caller_taken_over(u, u2, c), reclaim_changes_only(u, u2, t, u.thread_map[t].caller->Some_0),
{
    reveal(kernel_u_killed_thread_dangling_caller_taken_over);
    let th = u.thread_map[t];
    let cl = th.caller->Some_0;
    let caller = u.thread_map[cl];
    assert(cl != t);
    let u2 = KernelU {
        thread_map: u.thread_map.insert(t, ThreadU { caller: None, ..th }).insert(cl, ThreadU {
            state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: c }, ..caller
        }),
        ..u
    };
    let taken = u.thread_map.dom().filter(|x: RwLockThreadPtr| u.thread_map[x].state is DANGLING && u2.thread_map[x].state is KILLED);
    assert(taken =~= set![cl]);
    assert(taken.len() == 1);
    u2
}

proof fn dangling_reclaimed_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        u.thread_map.dom().contains(t), u.thread_map[t].state is KILLED, u.thread_map[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thread_map[t].caller is None, u.thread_map[t].callee is None,
        forall|p: RwLockProcessPtr| #![trigger u.process_map[p].owned_threads.contains(t)] u.process_map.dom().contains(p) ==> !u.process_map[p].owned_threads.contains(t),
        forall|j: int| #![trigger u.thread_map[t].endpoint_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.thread_map[t].endpoint_descriptors[j] is None,
    ensures kernel_u_dangling_thread_reclaimed(u, u2, c), reclaim_changes_only(u, u2, t, t),
{
    reveal(kernel_u_dangling_thread_reclaimed);
    let th = u.thread_map[t];
    let cm = Map::new(u.container_map.dom(), |cc: RwLockContainerPtr| {
        let container = u.container_map[cc];
        ContainerU {
            owned_threads: if cc == th.owning_container { container.owned_threads.remove(t) } else { container.owned_threads },
            quota_4k: if container.owned_pages.contains(t) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    });
    let u2 = KernelU { container_map: cm, thread_map: u.thread_map.remove(t), ..u };
    let removed = u.thread_map.dom().difference(u2.thread_map.dom());
    assert(removed =~= set![t]);
    assert(removed.len() == 1);
    u2
}

/// A step that changes or removes only `t` and `x`, both threads of the reclaimed container, changes only threads of it.
proof fn changes_only_implies_in_container(u: KernelU, u2: KernelU, c: CpuId, t: RwLockThreadPtr, x: RwLockThreadPtr)
    requires
        reclaim_held(u, c, t), reclaim_changes_only(u, u2, t, x),
        x == t || u.thread_map.dom().contains(x) && u.thread_map[x].owning_container == u.thread_map[t].owning_container,
    ensures
        forall|y: RwLockThreadPtr| #![trigger u.thread_map[y]] u.thread_map.dom().contains(y) && (!u2.thread_map.dom().contains(y) || u2.thread_map[y] != u.thread_map[y])
            ==> u.thread_map[y].owning_container == reclaim_container(u, c),
{}

/// Reclaimer `c` starts its reclaim steps from where it stands: the kill's middle pre, or the exit's descriptor-stage pre.
proof fn reclaimer_implies_step_pre(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), reclaimer(u, c),
    ensures in_kill(u, c) ==> kill_process_middle_step_pre(u, c), !in_kill(u, c) ==> in_exit(u, c) && thread_exit_drop_step_pre(u, c), index_valid(NUM_CPUS, c),
{
    if in_kill(u, c) {
        kill_holds_at(u, c);
        kill_holds_implies_step_pre(u, c);
    } else {
        exit_holds_at(u, c);
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
        assert(u.cpu_array[c as int] == u.cpu_array[c as int]);
    }
}

/// Property (a) for the reclaim chain, never blocked on free objects: a reclaimer that write-holds a killed thread of the
/// container it reclaims in, whose wanted objects are free and which is in a shape a reclaim step accepts, has an enabled
/// reclaim step.
pub proof fn reclaim_wanted_free_implies_reclaim_enabled(u: KernelU, c: CpuId, t: RwLockThreadPtr)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), reclaimer(u, c), reclaim_held(u, c, t), reclaim_wanted_free(u, t),
    ensures reclaim_enabled(u, c),
{
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reclaimer_implies_step_pre(u, c);
    let th = u.thread_map[t];
    assert(thread_wf_at(th));
    exit_first_desc_bounds(th, 0);
    let i = reclaim_next_desc(u, t);
    let k = in_kill(u, c);
    if i < MAX_NUM_ENDPOINT_DESCRIPTORS {
        let ix = i as EndpointIdx;
        assert(u.thread_map[t].endpoint_descriptors[ix as int] is Some);
        let e = th.endpoint_descriptors[i]->Some_0;
        assert(u.endpoint_map.dom().contains(e) && u.endpoint_map[e].owning_threads.contains((t, ix)));
        if u.endpoint_map[e].owning_threads.len() > 1 {
            let u2 = descriptor_dropped_witness(u, c, t, i);
            changes_only_implies_in_container(u, u2, c, t, t);
            if k { assert(labeled_step(StepLabel::KillProcessDescriptorDropped, u, u2, c)); }
            else { assert(labeled_step(StepLabel::ThreadExitDescriptorDropped, u, u2, c)); }
        } else {
            small_set_contains_implies_singleton(u.endpoint_map[e].owning_threads, (t, ix));
            sole_reference_not_waiting_implies_queue_empty(u, e, t, ix);
            assert(u.endpoint_map[e].queue =~= Seq::<RwLockThreadPtr>::empty());
            let u2 = endpoint_released_witness(u, c, t, i);
            changes_only_implies_in_container(u, u2, c, t, t);
            if k { assert(labeled_step(StepLabel::KillProcessEndpointReleased, u, u2, c)); }
            else { assert(labeled_step(StepLabel::ThreadExitEndpointReleased, u, u2, c)); }
        }
    } else if th.caller is Some {
        let cl = th.caller->Some_0;
        assert(u.thread_map.dom().contains(cl) && u.thread_map[cl].owning_container == th.owning_container);
        if u.thread_map[cl].state is WAITING_REPLY {
            let u2 = caller_woken_witness(u, c, t);
            changes_only_implies_in_container(u, u2, c, t, cl);
            if k { assert(labeled_step(StepLabel::KillProcessCallerWoken, u, u2, c)); }
            else { assert(labeled_step(StepLabel::ThreadExitCallerWoken, u, u2, c)); }
        } else {
            let u2 = caller_taken_over_witness(u, c, t);
            changes_only_implies_in_container(u, u2, c, t, cl);
            if k { assert(labeled_step(StepLabel::KillProcessCallerTakenOver, u, u2, c)); }
            else { assert(labeled_step(StepLabel::ThreadExitCallerTakenOver, u, u2, c)); }
        }
    } else {
        assert(th.callee is None);
        assert forall|j: int| #![trigger th.endpoint_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS implies th.endpoint_descriptors[j] is None by {};
        let u2 = dangling_reclaimed_witness(u, c, t);
        changes_only_implies_in_container(u, u2, c, t, t);
        if k { assert(labeled_step(StepLabel::KillProcessDanglingReclaimed, u, u2, c)); }
        else { assert(labeled_step(StepLabel::ThreadExitDanglingReclaimed, u, u2, c)); }
    }
}
} // verus!
