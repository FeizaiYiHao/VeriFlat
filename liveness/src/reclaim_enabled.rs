//! Round 24 (killed-thread reclaim): a cpu inside a kill that walks processes (away from its own process) that write-holds a
//! killed thread of the container it reclaims in has an enabled reclaim step for that thread once the objects the step needs
//! are free (`reclaim_wanted_free`). Until round 36 an exiting cpu at its descriptor stage reclaimed too. The shape some reclaim step accepts (a last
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
/// The killed-thread reclaim labels: the eight of the kill (`exit_reclaim_label` holds none).
pub open spec fn reclaim_label(l: StepLabel) -> bool { kill_reclaim_label(l) || exit_reclaim_label(l) }

/// `c` may take reclaim steps: it is inside a kill away from its own process.
pub open spec fn reclaimer(u: KernelU, c: CpuId) -> bool { in_kill(u, c) && kill_walking(u, c) && kill_process_target(u, c) != kill_own(u, c) }

/// The container whose threads reclaimer `c` may change: its target's for a kill, its own for an exit.
pub open spec fn reclaim_container(u: KernelU, c: CpuId) -> RwLockContainerPtr {
    if in_kill(u, c) { u.prc_mp[kill_process_target(u, c)].owning_ctn } else { cur_thread(u, c).owning_ctn }
}

/// `t` is a killed thread of the reclaimed container that `c` write-holds and that no process lists any more (the kernel
/// reclaims a kill's victim only after unlinking it; U's dangling reclaim requires it since 234433b9).
pub open spec fn reclaim_held(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> bool {
    &&& u.thrd_mp.dom().contains(t)
    &&& forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].owned_thrds.contains(t)] u.prc_mp.dom().contains(p) ==> !u.prc_mp[p].owned_thrds.contains(t)
    &&& u.thrd_mp[t].state is KILLED
    &&& u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thrd_mp[t].owning_ctn == reclaim_container(u, c)
}

/// The lowest descriptor of `t` holding an endpoint, or `MAX_NUM_ENDPOINT_DESCRIPTORS`.
pub open spec fn reclaim_next_desc(u: KernelU, t: RwLockThreadPtr) -> int { exit_first_desc(u.thrd_mp[t], 0) }

/// The objects the next reclaim step of `t` locks or needs unlocked: the endpoint of its lowest descriptor, else its caller.
pub open spec fn reclaim_wanted_free(u: KernelU, t: RwLockThreadPtr) -> bool {
    let th = u.thrd_mp[t];
    let i = reclaim_next_desc(u, t);
    &&& i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.edp_mp[th.edp_descriptors[i]->Some_0].lock_state is Unlocked
    &&& i >= MAX_NUM_ENDPOINT_DESCRIPTORS && th.caller is Some ==> u.thrd_mp[th.caller->Some_0].lock_state is Unlocked
}

/// Some reclaim step of `c` is enabled.
pub open spec fn reclaim_enabled(u: KernelU, c: CpuId) -> bool { exists|l: StepLabel, u2: KernelU| #[trigger] labeled_step(l, u, u2, c) && reclaim_label(l) }

/// The step changes or removes no thread but `t` and `x`.
pub open spec fn reclaim_changes_only(u: KernelU, u2: KernelU, t: RwLockThreadPtr, x: RwLockThreadPtr) -> bool {
    forall|y: RwLockThreadPtr| #![trigger u.thrd_mp[y]] u.thrd_mp.dom().contains(y) && (!u2.thrd_mp.dom().contains(y) || u2.thrd_mp[y] != u.thrd_mp[y])
        ==> y == t || y == x
}

pub proof fn descriptor_dropped_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr, i: int) -> (u2: KernelU)
    requires
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED || u.thrd_mp[t].state is WAITING_REPLY,
        u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }), u.thrd_mp[t].edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS, 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS,
        u.thrd_mp[t].edp_descriptors[i] is Some,
        forall|j: int| #![trigger u.thrd_mp[t].edp_descriptors[j]] 0 <= j < i ==> u.thrd_mp[t].edp_descriptors[j] is None,
        u.edp_mp.dom().contains(u.thrd_mp[t].edp_descriptors[i]->Some_0),
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].lock_state is Unlocked,
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].owning_thrds.len() > 1,
    ensures u2.thrd_mp.dom().contains(t), u2.thrd_mp[t].edp_descriptors[i] is None, kernel_u_killed_thread_descriptor_dropped(u, u2, c), reclaim_changes_only(u, u2, t, t), u2.ctn_mp == u.ctn_mp,
{
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let th = u.thrd_mp[t];
    let e = th.edp_descriptors[i]->Some_0;
    let ep = u.edp_mp[e];
    let u2 = KernelU {
        thrd_mp: u.thrd_mp.insert(t, ThreadU { edp_descriptors: th.edp_descriptors.update(i, None), ..th }),
        edp_mp: u.edp_mp.insert(e, EndpointU { owning_thrds: ep.owning_thrds.remove((t, i as EndpointIdx)), ..ep }),
        ..u
    };
    assert(u2.thrd_mp[t] != th) by { assert(u2.thrd_mp[t].edp_descriptors[i] != th.edp_descriptors[i]); };
    let changed = u.thrd_mp.dom().filter(|x: RwLockThreadPtr| u2.thrd_mp[x] != u.thrd_mp[x]);
    assert(changed =~= set![t]);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != th.edp_descriptors[j]);
    assert(dropped =~= set![i]);
    assert(changed.len() == 1 && dropped.len() == 1);
    u2
}

pub proof fn endpoint_released_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr, i: int) -> (u2: KernelU)
    requires
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED || u.thrd_mp[t].state is WAITING_REPLY,
        u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }), u.thrd_mp[t].edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS, 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS,
        u.thrd_mp[t].edp_descriptors[i] is Some,
        forall|j: int| #![trigger u.thrd_mp[t].edp_descriptors[j]] 0 <= j < i ==> u.thrd_mp[t].edp_descriptors[j] is None,
        u.edp_mp.dom().contains(u.thrd_mp[t].edp_descriptors[i]->Some_0),
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].lock_state is Unlocked,
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].owning_thrds == set![(t, i as EndpointIdx)],
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].queue == Seq::<RwLockThreadPtr>::empty(),
    ensures
        u2.thrd_mp.dom().contains(t), u2.thrd_mp[t].edp_descriptors[i] is None,
        kernel_u_killed_thread_last_descriptor_released(u, u2, c), reclaim_changes_only(u, u2, t, t),
        forall|cc: RwLockContainerPtr| #![trigger u2.ctn_mp[cc]] u.ctn_mp.dom().contains(cc) && !u.ctn_mp[cc].owned_pgs.contains(u.thrd_mp[t].edp_descriptors[i]->Some_0)
            ==> u2.ctn_mp[cc].quota_4k == u.ctn_mp[cc].quota_4k,
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    let th = u.thrd_mp[t];
    let e = th.edp_descriptors[i]->Some_0;
    let ep = u.edp_mp[e];
    let cm = Map::new(u.ctn_mp.dom(), |cc: RwLockContainerPtr| {
        let container = u.ctn_mp[cc];
        ContainerU {
            owned_edps: if cc == ep.owning_ctn { container.owned_edps.remove(e) } else { container.owned_edps },
            quota_4k: if container.owned_pgs.contains(e) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    });
    let u2 = KernelU { ctn_mp: cm, thrd_mp: u.thrd_mp.insert(t, ThreadU { edp_descriptors: th.edp_descriptors.update(i, None), ..th }), edp_mp: u.edp_mp.remove(e), ..u };
    assert(u2.thrd_mp[t] != th) by { assert(u2.thrd_mp[t].edp_descriptors[i] != th.edp_descriptors[i]); };
    let changed = u.thrd_mp.dom().filter(|x: RwLockThreadPtr| u2.thrd_mp[x] != u.thrd_mp[x]);
    assert(changed =~= set![t]);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != th.edp_descriptors[j]);
    assert(dropped =~= set![i]);
    assert(changed.len() == 1 && dropped.len() == 1);
    assert(kernel_u_endpoint_released(u, u2, t, i));
    u2
}

proof fn caller_woken_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED, u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thrd_mp[t].caller is Some, u.thrd_mp.dom().contains(u.thrd_mp[t].caller->Some_0),
        u.thrd_mp[u.thrd_mp[t].caller->Some_0].state is WAITING_REPLY, u.thrd_mp[u.thrd_mp[t].caller->Some_0].lock_state is Unlocked,
        u.thrd_mp[u.thrd_mp[t].caller->Some_0].callee == Some(t),
    ensures
        kernel_u_killed_thread_caller_woken(u, u2, c), reclaim_changes_only(u, u2, t, u.thrd_mp[t].caller->Some_0),
        forall|cc: RwLockContainerPtr| #![trigger u2.ctn_mp[cc]] u.ctn_mp.dom().contains(cc) ==> u2.ctn_mp[cc].quota_4k == u.ctn_mp[cc].quota_4k,
{
    reveal(kernel_u_killed_thread_caller_woken);
    let th = u.thrd_mp[t];
    let cl = th.caller->Some_0;
    let caller = u.thrd_mp[cl];
    let ctn = u.ctn_mp[caller.owning_ctn];
    assert(cl != t);
    let u2 = KernelU {
        ctn_mp: u.ctn_mp.insert(caller.owning_ctn, ContainerU {
            run_queues: ctn.run_queues.update(c as int, ctn.run_queues[c as int].push(cl)), ..ctn
        }),
        thrd_mp: u.thrd_mp.insert(t, ThreadU { caller: None, ..th }).insert(cl, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id: c }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
        }),
        ..u
    };
    let woken = u.thrd_mp.dom().filter(|x: RwLockThreadPtr| u.thrd_mp[x].state is WAITING_REPLY && u2.thrd_mp[x].state is SCHEDULED);
    assert(woken =~= set![cl]);
    assert(woken.len() == 1);
    u2
}

proof fn dangling_reclaimed_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED, u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thrd_mp[t].caller is None, u.thrd_mp[t].callee is None,
        forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].owned_thrds.contains(t)] u.prc_mp.dom().contains(p) ==> !u.prc_mp[p].owned_thrds.contains(t),
        forall|j: int| #![trigger u.thrd_mp[t].edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.thrd_mp[t].edp_descriptors[j] is None,
    ensures
        kernel_u_dangling_thread_reclaimed(u, u2, c), reclaim_changes_only(u, u2, t, t),
        forall|cc: RwLockContainerPtr| #![trigger u2.ctn_mp[cc]] u.ctn_mp.dom().contains(cc) && !u.ctn_mp[cc].owned_pgs.contains(t) ==> u2.ctn_mp[cc].quota_4k == u.ctn_mp[cc].quota_4k,
{
    reveal(kernel_u_dangling_thread_reclaimed);
    let th = u.thrd_mp[t];
    let cm = Map::new(u.ctn_mp.dom(), |cc: RwLockContainerPtr| {
        let container = u.ctn_mp[cc];
        ContainerU {
            owned_thrds: if cc == th.owning_ctn { container.owned_thrds.remove(t) } else { container.owned_thrds },
            quota_4k: if container.owned_pgs.contains(t) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
        }
    });
    let u2 = KernelU { ctn_mp: cm, thrd_mp: u.thrd_mp.remove(t), ..u };
    let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
    assert(removed =~= set![t]);
    assert(removed.len() == 1);
    u2
}

/// Cpu `c` runs a process kill whose own process `c` write-holds, has 4K quota room, and lies in a container: the reclaim steps
/// of that kill credit the killer's process for pages of its container.
pub open spec fn reclaim_crediting_killer(u: KernelU, c: CpuId) -> bool {
    let cpu = u.cpu_arr[c as int];
    let kp = u.prc_mp[cpu.current_prc->Some_0];
    &&& index_valid(NUM_CPUS, c)
    &&& cpu.current_prc is Some && cpu.current_thrd is Some
    &&& u.prc_mp.dom().contains(cpu.current_prc->Some_0) && u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& u.thrd_mp[cpu.current_thrd->Some_0].syscall_progress is Some && u.thrd_mp[cpu.current_thrd->Some_0].syscall_progress->Some_0 is KillProcess
    &&& kp.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& kp.quota_4k < usize::MAX
    &&& u.ctn_mp.dom().contains(kp.owning_ctn)
}

pub proof fn endpoint_released_to_killer_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr, i: int) -> (u2: KernelU)
    requires
        reclaim_crediting_killer(u, c),
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED || u.thrd_mp[t].state is WAITING_REPLY,
        u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }), u.thrd_mp[t].edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS, 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS,
        u.thrd_mp[t].edp_descriptors[i] is Some,
        forall|j: int| #![trigger u.thrd_mp[t].edp_descriptors[j]] 0 <= j < i ==> u.thrd_mp[t].edp_descriptors[j] is None,
        u.edp_mp.dom().contains(u.thrd_mp[t].edp_descriptors[i]->Some_0),
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].lock_state is Unlocked,
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].owning_thrds == set![(t, i as EndpointIdx)],
        u.edp_mp[u.thrd_mp[t].edp_descriptors[i]->Some_0].queue == Seq::<RwLockThreadPtr>::empty(),
        u.ctn_mp[u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].owning_ctn].owned_pgs.contains(u.thrd_mp[t].edp_descriptors[i]->Some_0),
    ensures u2.thrd_mp.dom().contains(t), u2.thrd_mp[t].edp_descriptors[i] is None, kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, c), reclaim_changes_only(u, u2, t, t),
        forall|cc: RwLockContainerPtr| #![trigger u2.ctn_mp[cc]] u.ctn_mp.dom().contains(cc) ==> u2.ctn_mp[cc].quota_4k == u.ctn_mp[cc].quota_4k,
{
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    let th = u.thrd_mp[t];
    let e = th.edp_descriptors[i]->Some_0;
    let ep = u.edp_mp[e];
    let kp_ptr = u.cpu_arr[c as int].current_prc->Some_0;
    let kp = u.prc_mp[kp_ptr];
    let cm = Map::new(u.ctn_mp.dom(), |cc: RwLockContainerPtr| {
        let container = u.ctn_mp[cc];
        ContainerU { owned_edps: if cc == ep.owning_ctn { container.owned_edps.remove(e) } else { container.owned_edps }, ..container }
    });
    let u2 = KernelU {
        ctn_mp: cm, prc_mp: u.prc_mp.insert(kp_ptr, ProcessU { quota_4k: (kp.quota_4k + 1) as usize, ..kp }),
        thrd_mp: u.thrd_mp.insert(t, ThreadU { edp_descriptors: th.edp_descriptors.update(i, None), ..th }), edp_mp: u.edp_mp.remove(e), ..u
    };
    assert(u2.thrd_mp[t] != th) by { assert(u2.thrd_mp[t].edp_descriptors[i] != th.edp_descriptors[i]); };
    let changed = u.thrd_mp.dom().filter(|x: RwLockThreadPtr| u2.thrd_mp[x] != u.thrd_mp[x]);
    assert(changed =~= set![t]);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != th.edp_descriptors[j]);
    assert(dropped =~= set![i]);
    assert(changed.len() == 1 && dropped.len() == 1);
    assert(kernel_u_endpoint_released_refunding_killer_process(u, u2, t, i, c));
    u2
}

proof fn dangling_reclaimed_to_killer_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        reclaim_crediting_killer(u, c),
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED, u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thrd_mp[t].caller is None, u.thrd_mp[t].callee is None,
        forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].owned_thrds.contains(t)] u.prc_mp.dom().contains(p) ==> !u.prc_mp[p].owned_thrds.contains(t),
        forall|j: int| #![trigger u.thrd_mp[t].edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.thrd_mp[t].edp_descriptors[j] is None,
        u.ctn_mp[u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].owning_ctn].owned_pgs.contains(t),
    ensures kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, c), reclaim_changes_only(u, u2, t, t),
        forall|cc: RwLockContainerPtr| #![trigger u2.ctn_mp[cc]] u.ctn_mp.dom().contains(cc) ==> u2.ctn_mp[cc].quota_4k == u.ctn_mp[cc].quota_4k,
{
    reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process);
    let th = u.thrd_mp[t];
    let kp_ptr = u.cpu_arr[c as int].current_prc->Some_0;
    let kp = u.prc_mp[kp_ptr];
    let cm = Map::new(u.ctn_mp.dom(), |cc: RwLockContainerPtr| {
        let container = u.ctn_mp[cc];
        ContainerU { owned_thrds: if cc == th.owning_ctn { container.owned_thrds.remove(t) } else { container.owned_thrds }, ..container }
    });
    let u2 = KernelU { ctn_mp: cm, prc_mp: u.prc_mp.insert(kp_ptr, ProcessU { quota_4k: (kp.quota_4k + 1) as usize, ..kp }), thrd_mp: u.thrd_mp.remove(t), ..u };
    let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
    assert(removed =~= set![t]);
    assert(removed.len() == 1);
    u2
}

/// A step that changes or removes only `t` and `x`, both threads of the reclaimed container, changes only threads of it.
proof fn changes_only_implies_in_container(u: KernelU, u2: KernelU, c: CpuId, t: RwLockThreadPtr, x: RwLockThreadPtr)
    requires
        reclaim_held(u, c, t), reclaim_changes_only(u, u2, t, x),
        x == t || u.thrd_mp.dom().contains(x) && u.thrd_mp[x].owning_ctn == u.thrd_mp[t].owning_ctn,
    ensures
        forall|y: RwLockThreadPtr| #![trigger u.thrd_mp[y]] u.thrd_mp.dom().contains(y) && (!u2.thrd_mp.dom().contains(y) || u2.thrd_mp[y] != u.thrd_mp[y])
            ==> u.thrd_mp[y].owning_ctn == reclaim_container(u, c),
{}

/// Reclaimer `c` starts its reclaim steps from where it stands: the kill's middle pre, or the exit's descriptor-stage pre.
proof fn reclaimer_implies_step_pre(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), reclaimer(u, c),
    ensures in_kill(u, c) ==> kill_process_middle_step_pre(u, c), !in_kill(u, c) ==> in_exit(u, c) && thread_exit_drop_step_pre(u, c), index_valid(NUM_CPUS, c),
{
    if in_kill(u, c) {
        kill_holds_at(u, c);
        kill_holds_implies_step_pre(u, c);
    } else {
        exit_holds_at(u, c);
        reveal(thread_exit_drop_step_pre); reveal(kernel_u_cpu_ownership_wf);
        assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    }
}

/// A dead-caller free of the killed thread `t` that `c` write-holds, crediting the killer's process when its container owns the page.
proof fn dead_caller_freed_witness(u: KernelU, c: CpuId, t: RwLockThreadPtr) -> (u2: KernelU)
    requires
        u.thrd_mp.dom().contains(t), u.thrd_mp[t].state is KILLED, u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: c }),
        u.thrd_mp[t].caller is Some, u.thrd_mp.dom().contains(u.thrd_mp[t].caller->Some_0),
        u.thrd_mp[u.thrd_mp[t].caller->Some_0].state is DANGLING, u.thrd_mp[u.thrd_mp[t].caller->Some_0].lock_state is Unlocked,
        u.thrd_mp[u.thrd_mp[t].caller->Some_0].callee == Some(t),
    ensures
        kernel_u_killed_thread_dead_caller_freed(u, u2, c), kernel_u_killed_thread_reclaim_step(u, u2, c),
        reclaim_changes_only(u, u2, t, u.thrd_mp[t].caller->Some_0),
{
    reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kernel_u_killed_thread_reclaim_step);
    let th = u.thrd_mp[t];
    let cl = th.caller->Some_0;
    assert(cl != t);
    let cpu = u.cpu_arr[c as int];
    let k = cpu.current_thrd;
    let process_kill = k is Some && u.thrd_mp.dom().contains(k->Some_0) && u.thrd_mp[k->Some_0].syscall_progress is Some
        && u.thrd_mp[k->Some_0].syscall_progress->Some_0 is KillProcess && cpu.current_prc is Some;
    let refund = if process_kill { cpu.current_prc } else { None };
    let u2 = kernel_u_dead_thread_freed(KernelU { thrd_mp: u.thrd_mp.insert(t, ThreadU { caller: None, ..th }), ..u }, cl, refund);
    let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
    assert(removed =~= set![cl]);
    assert(removed.len() == 1);
    u2
}

/// Property (a) for the reclaim chain, never blocked on free objects: a reclaimer that write-holds a killed thread of the
/// container it reclaims in, whose wanted objects are free and which is in a shape a reclaim step accepts, has an enabled
/// reclaim step.
pub proof fn reclaim_wanted_free_implies_reclaim_enabled(u: KernelU, c: CpuId, t: RwLockThreadPtr)
    requires
        victim_cpus_held(u), kernel_u_ownership_wf(u), kill_world_inv(u), exit_locks_held(u), reclaimer(u, c), reclaim_held(u, c, t), reclaim_wanted_free(u, t),
    ensures reclaim_enabled(u, c),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reclaimer_implies_step_pre(u, c);
    let th = u.thrd_mp[t];
    assert(thread_wf_at(th));
    exit_first_desc_bounds(th, 0);
    let i = reclaim_next_desc(u, t);
    let k = in_kill(u, c);
    if k {
        kill_holds_at(u, c);
        assert(u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].quota_4k < usize::MAX) by { reveal(kernel_u_process_quota_room_wf); };
    }
    if i < MAX_NUM_ENDPOINT_DESCRIPTORS {
        let ix = i as EndpointIdx;
        assert(u.thrd_mp[t].edp_descriptors[ix as int] is Some);
        let e = th.edp_descriptors[i]->Some_0;
        assert(u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_thrds.contains((t, ix)));
        if u.edp_mp[e].owning_thrds.len() > 1 {
            let u2 = descriptor_dropped_witness(u, c, t, i);
            changes_only_implies_in_container(u, u2, c, t, t);
            if k { assert(labeled_step(StepLabel::KillProcessDescriptorDropped, u, u2, c)); }
        } else {
            small_set_contains_implies_singleton(u.edp_mp[e].owning_thrds, (t, ix));
            sole_reference_not_waiting_implies_queue_empty(u, e, t, ix);
            assert(u.edp_mp[e].queue =~= Seq::<RwLockThreadPtr>::empty());
            if k && reclaim_crediting_killer(u, c) && u.ctn_mp[u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].owning_ctn].owned_pgs.contains(e) {
                let u2 = endpoint_released_to_killer_witness(u, c, t, i);
                changes_only_implies_in_container(u, u2, c, t, t);
                assert(labeled_step(StepLabel::KillProcessEndpointReleasedToKiller, u, u2, c));
            } else {
                let u2 = endpoint_released_witness(u, c, t, i);
                changes_only_implies_in_container(u, u2, c, t, t);
                if k { assert(labeled_step(StepLabel::KillProcessEndpointReleased, u, u2, c)); }
            }
        }
    } else if th.caller is Some {
        let cl = th.caller->Some_0;
        assert(u.thrd_mp.dom().contains(cl) && u.thrd_mp[cl].owning_ctn == th.owning_ctn);
        if u.thrd_mp[cl].state is WAITING_REPLY {
            let u2 = caller_woken_witness(u, c, t);
            changes_only_implies_in_container(u, u2, c, t, cl);
            if k { assert(labeled_step(StepLabel::KillProcessCallerWoken, u, u2, c)); }
        } else {
            let u2 = dead_caller_freed_witness(u, c, t);
            changes_only_implies_in_container(u, u2, c, t, cl);
            if k { assert(labeled_step(StepLabel::KillProcessDeadCallerFreed, u, u2, c)); }
        }
    } else {
        assert(th.callee is None);
        assert forall|j: int| #![trigger th.edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS implies th.edp_descriptors[j] is None by {};
        if k && reclaim_crediting_killer(u, c) && u.ctn_mp[u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].owning_ctn].owned_pgs.contains(t) {
            let u2 = dangling_reclaimed_to_killer_witness(u, c, t);
            changes_only_implies_in_container(u, u2, c, t, t);
            assert(labeled_step(StepLabel::KillProcessDanglingReclaimedToKiller, u, u2, c));
        } else {
            let u2 = dangling_reclaimed_witness(u, c, t);
            changes_only_implies_in_container(u, u2, c, t, t);
            if k { assert(labeled_step(StepLabel::KillProcessDanglingReclaimed, u, u2, c)); }
        }
    }
}
} // verus!
