//! Round 8: `kill_process`. A killer walks down from the child it enters on, marking and write-locking each process it
//! descends into, marks and removes every thread of the process it stands on, reclaims an empty process under its page
//! table write lock (after the flush it releases the process's PCI functions and write-locks its IOMMU table), retires it, and walks back up to the parent; it finishes when the walk is back on
//! its own process. The steps that lock an object another cpu may hold name that object in a wanted-lock spec
//! (`kill_*_wanted`), and a cpu inside a kill whose wanted locks are free always has an enabled step
//! (`kill_world_inv_wanted_free_implies_kill_enabled`). The five killed-thread reclaim steps (`kill_reclaim_label`) joined
//! in round 24 (`reclaim`).
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_env::*;
use crate::kill_frame::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;

verus! {
/// The labels of `kill_process` in the world, also taken by a container kill that walks processes, its eight killed-thread
/// reclaim steps (`kill_reclaim_label`) included.
pub open spec fn kill_label(l: StepLabel) -> bool {
    ||| l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDangling || l is KillProcessMarkThread
    ||| l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessMarkCpu || l is KillProcessCpuToIdle || l is KillProcessZombieVictim
    ||| l is KillProcessUnlink || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared
    ||| l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable
    ||| l is KillProcessZombify || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish
    ||| l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller
    ||| l is KillProcessLockDeadCaller || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed
    ||| kill_reclaim_label(l)
}

/// Every thread a step of `d` removes was unlocked or write-held by `d`.
pub open spec fn removed_threads_held(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t]] u.thrd_mp.dom().contains(t) && !u2.thrd_mp.dom().contains(t)
        ==> u.thrd_mp[t].lock_state is Unlocked || u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d })
}

/// The eight killed-thread reclaim labels of `kill_process`; the two crediting variants and the dead-caller free may credit the killer's process.
pub open spec fn kill_reclaim_label(l: StepLabel) -> bool {
    ||| l is KillProcessDescriptorDropped || l is KillProcessCallerWoken || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessDanglingReclaimed
    ||| l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller
}

/// `c` is inside `kill_process` or `kill_container`: its cpu is write-locked and its running thread records `KillProcess`
/// or `KillContainer` progress.
pub open spec fn in_kill(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is KillProcess || cur_thread(u, c).syscall_progress->Some_0 is KillContainer
}

/// The killer `c` runs `kill_container`.
pub open spec fn kill_ctn(u: KernelU, c: CpuId) -> bool { cur_thread(u, c).syscall_progress->Some_0 is KillContainer }

/// The killer `c` walks processes: a process kill, or a container kill at the processes of its target container.
pub open spec fn kill_walking(u: KernelU, c: CpuId) -> bool { !kill_ctn(u, c) || kill_container_stage(u, c) is Process }

/// The container a container killer works on, and where it stands.
pub open spec fn kc_target(u: KernelU, c: CpuId) -> RwLockContainerPtr { kill_container_target(u, c) }

pub open spec fn kc_stage(u: KernelU, c: CpuId) -> ContainerKillStage { kill_container_stage(u, c) }

/// The container of killer `c`'s cpu.
pub open spec fn kill_own_ctn(u: KernelU, c: CpuId) -> RwLockContainerPtr { u.cpu_arr[c as int].owning_ctn }

/// From container `x` up by parents to the container of `c`'s cpu within `n` steps, every container but that one is marked,
/// write-held by `c`, and below it.
pub open spec fn kc_chain(u: KernelU, c: CpuId, x: RwLockContainerPtr, n: nat) -> bool
    decreases n,
{
    if x == kill_own_ctn(u, c) { true }
    else if n == 0 { false }
    else {
        &&& u.ctn_mp.dom().contains(x)
        &&& u.ctn_mp[x].being_killed
        &&& u.ctn_mp[x].lock_state == (LockStateU::WriteLocked { writer: c })
        &&& u.ctn_mp[x].uppertree_seq.contains(kill_own_ctn(u, c))
        &&& u.ctn_mp[x].parent is Some
        &&& kc_chain(u, c, u.ctn_mp[x].parent->Some_0, (n - 1) as nat)
    }
}

/// Container `y` lies on the parent chain from `x` to the container of `c`'s cpu, within `n` steps.
pub open spec fn kc_chain_has(u: KernelU, c: CpuId, x: RwLockContainerPtr, y: RwLockContainerPtr, n: nat) -> bool
    decreases n,
{
    if x == y { true }
    else if x == kill_own_ctn(u, c) || n == 0 { false }
    else { kc_chain_has(u, c, u.ctn_mp[x].parent->Some_0, y, (n - 1) as nat) }
}

/// The chain from the container killer's target up to its own container is held.
pub open spec fn kc_chain_ok(u: KernelU, c: CpuId) -> bool { exists|n: nat| #[trigger] kc_chain(u, c, kc_target(u, c), n) }

/// Container `y` lies on the chain of container killer `c`.
pub open spec fn kc_on_chain(u: KernelU, c: CpuId, y: RwLockContainerPtr) -> bool { exists|n: nat| #[trigger] kc_chain_has(u, c, kc_target(u, c), y, n) }

/// The facts of the container stage of container killer `c`: from its cpus on, the target has neither children nor
/// processes and its cpu set is write-held; from its pages on, no cpu belongs to it.
pub open spec fn kc_stage_ok(u: KernelU, c: CpuId) -> bool {
    let st = kc_stage(u, c);
    let t = u.ctn_mp[kc_target(u, c)];
    &&& (st is Cpus || st is Pages || st is Retire) ==> t.cpu_set_lock == (LockStateU::WriteLocked { writer: c }) && t.children.len() == 0 && t.owned_prcs.is_empty()
    &&& (st is Pages || st is Retire) ==> forall|i: int| #![trigger u.cpu_arr[i]] 0 <= i < NUM_CPUS ==> u.cpu_arr[i].owning_ctn != kc_target(u, c)
}

/// What container killer `c` holds: its cpu, its cpu's container, unmarked, and the target container, marked unless it is
/// the own container, which it is only while walking; the chain between them; and the facts of its stage.
pub open spec fn kc_holds(u: KernelU, c: CpuId) -> bool {
    let cpu = u.cpu_arr[c as int];
    let oc = kill_own_ctn(u, c);
    let tc = kc_target(u, c);
    let t = u.ctn_mp[tc];
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.ctn_mp.dom().contains(oc)
    &&& u.ctn_mp[oc].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& !u.ctn_mp[oc].being_killed
    &&& u.ctn_mp.dom().contains(tc)
    &&& t.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& tc == oc ==> kc_stage(u, c) is Walk
    &&& tc != oc ==> t.being_killed && t.uppertree_seq.contains(oc)
    &&& kc_chain_ok(u, c)
    &&& kc_stage_ok(u, c)
}

/// The killer's own process.
pub open spec fn kill_own(u: KernelU, c: CpuId) -> RwLockProcessPtr { u.cpu_arr[c as int].current_prc->Some_0 }

/// Process `p` lies on the walk of killer `x`: it is the target or lies between the target and the killer's own process; for
/// a container kill, every ancestor of the target, all in the target container below its parentless root process.
pub open spec fn kill_on_path(u: KernelU, x: CpuId, p: RwLockProcessPtr) -> bool {
    &&& kill_walking(u, x)
    &&& {
        ||| p == kill_process_target(u, x)
        ||| u.prc_mp[kill_process_target(u, x)].uppertree_seq.contains(p) && (kill_ctn(u, x) || u.prc_mp[p].uppertree_seq.contains(kill_own(u, x)))
    }
}

/// The stages at which the target has neither children nor threads.
pub open spec fn kill_stage_emptied(st: KillStage) -> bool { st is Reclaim || st is Quota || st is TablesEmptied || st is Retire }

/// The stages at which the killer write-holds the target's page table.
pub open spec fn kill_stage_reclaiming(st: KillStage) -> bool { st is Reclaim || st is Quota }

/// The stages after the flush is recorded and before the tables are unlocked.
pub open spec fn kill_stage_flushed(st: KillStage) -> bool { st == (KillStage::Reclaim { flushed: true }) || st is Quota }

/// The marked victim of killer `c`: write-held by `c`, killed, a thread of the target other than the killer, and in a
/// state the kill can take it from.
pub open spec fn kill_victim_ok(u: KernelU, c: CpuId) -> bool {
    let v = kill_process_stage(u, c)->Thread_thrd_ptr;
    let vt = u.thrd_mp[v];
    &&& u.thrd_mp.dom().contains(v)
    &&& vt.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& vt.being_killed
    &&& u.prc_mp[kill_process_target(u, c)].owned_thrds.contains(v)
    &&& v != u.cpu_arr[c as int].current_thrd->Some_0
    &&& !vt.state.is_reply_waiting()
    &&& !(vt.state is IPC_TRANSIT)
}

/// The target's page table is write-held by `c`, and the target is no zombie.
pub open spec fn kill_tables_held(u: KernelU, c: CpuId) -> bool {
    let t = u.prc_mp[kill_process_target(u, c)];
    &&& !t.zombie
    &&& t.pt is Some
    &&& t.pt->Some_0.lock_state == (LockStateU::WriteLocked { writer: c })
}

/// The target's page table keeps no 4K, 2M or 1G mapping and no window lock.
pub open spec fn kill_table_cleared(u: KernelU, c: CpuId) -> bool {
    let pt = u.prc_mp[kill_process_target(u, c)].pt->Some_0;
    &&& pt.mapping_4k == Map::<VAddr, MapEntry>::empty() && pt.mapping_2m == Map::<VAddr, MapEntry>::empty()
    &&& pt.mapping_1g == Map::<VAddr, MapEntry>::empty() && pt.pt_window_locks == Map::<WindowVa, LockStateU>::empty()
}

/// What killer `c` holds: its cpu's process, unmarked, and its thread; a container killer what `kc_holds` says; and a
/// killer walking processes the target, every process on its walk marked and write-held by it, and the facts of its stage.
pub open spec fn kill_holds(u: KernelU, c: CpuId) -> bool {
    let cpu = u.cpu_arr[c as int];
    let pp = kill_own(u, c);
    &&& cpu.current_prc is Some
    &&& u.prc_mp.dom().contains(pp)
    &&& u.prc_mp[pp].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& !u.prc_mp[pp].being_killed
    &&& cur_thread(u, c).lock_state == (LockStateU::WriteLocked { writer: c })
    &&& kill_ctn(u, c) ==> kc_holds(u, c)
    &&& kill_walking(u, c) ==> kill_walk_holds(u, c)
}

/// What killer `c` walking processes holds: the target; its own process as the target only in a process kill and while
/// walking; every process on its walk marked and write-held by it; a container kill's target in the target container; and
/// the facts of its stage.
pub open spec fn kill_walk_holds(u: KernelU, c: CpuId) -> bool {
    let pp = kill_own(u, c);
    let tp = kill_process_target(u, c);
    let st = kill_process_stage(u, c);
    let t = u.prc_mp[tp];
    &&& u.prc_mp.dom().contains(tp)
    &&& t.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& tp == pp ==> st is Walk && !kill_ctn(u, c)
    &&& tp != pp ==> t.being_killed && (kill_ctn(u, c) || t.uppertree_seq.contains(pp))
    &&& forall|q: RwLockProcessPtr| #![trigger u.prc_mp[kill_process_target(u, c)].uppertree_seq.contains(q)]
        u.prc_mp.dom().contains(q) && u.prc_mp[kill_process_target(u, c)].uppertree_seq.contains(q) && (kill_ctn(u, c) || u.prc_mp[q].uppertree_seq.contains(pp))
            ==> u.prc_mp[q].being_killed && u.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& kill_ctn(u, c) ==> t.owning_ctn == kc_target(u, c)
    &&& kill_stage_ok(u, c)
}

/// The facts of the stage of killer `c`.
pub open spec fn kill_stage_ok(u: KernelU, c: CpuId) -> bool {
    let st = kill_process_stage(u, c);
    let t = u.prc_mp[kill_process_target(u, c)];
    &&& st is Thread ==> kill_victim_ok(u, c)
    &&& kill_stage_emptied(st) ==> t.children.len() == 0 && t.owned_thrds.len() == 0
    &&& kill_stage_reclaiming(st) ==> kill_tables_held(u, c)
    &&& kill_stage_flushed(st) ==> kill_table_cleared(u, c)
    &&& st is Quota ==> (t.it is Some ==> iommu_table_4k_empty(t.it->Some_0) && t.it->Some_0.lock_state is WriteLocked)
    &&& st is Quota ==> t.pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty()
    &&& st is TablesEmptied ==> !t.zombie
    &&& st is Retire ==> t.zombie
}

/// Every killer holds what its walk and stage need.
pub open spec fn kill_locks_held(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_kill(u, c) ==> kill_holds(u, c) }

/// Every marked container is write-held by a container killer on whose chain it lies.
pub open spec fn killed_ctns_held(u: KernelU) -> bool {
    forall|x: RwLockContainerPtr| #![trigger u.ctn_mp[x].being_killed] u.ctn_mp.dom().contains(x) && u.ctn_mp[x].being_killed ==> {
        let w = u.ctn_mp[x].lock_state->WriteLocked_writer;
        &&& u.ctn_mp[x].lock_state is WriteLocked
        &&& in_kill(u, w)
        &&& kill_ctn(u, w)
        &&& kc_on_chain(u, w, x)
    }
}

/// Every marked process is write-held by a killer on whose walk it lies.
pub open spec fn killed_held(u: KernelU) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].being_killed] u.prc_mp.dom().contains(p) && u.prc_mp[p].being_killed ==> {
        let w = u.prc_mp[p].lock_state->WriteLocked_writer;
        &&& u.prc_mp[p].lock_state is WriteLocked
        &&& in_kill(u, w)
        &&& kill_on_path(u, w, p)
    }
}

/// A thread with a syscall in progress or in IPC transit is write-locked, and one waiting on an endpoint names it. A thread
/// may share pages for any origin (`NewProcess`, `NewContainer`, `IpcPages`, `ShareCaller4k`); `new_process_holds` keeps
/// the world's own shares to process creation.
pub open spec fn thread_wf_at(t: ThreadU) -> bool {
    &&& t.syscall_progress is Some ==> t.lock_state is WriteLocked
    &&& t.state is IPC_TRANSIT ==> t.lock_state is WriteLocked
    &&& t.state.is_endpoint_waiting() ==> t.blocking_edp_ptr is Some
    &&& t.edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS
}

/// What `thread_wf_at` reads of a thread.
pub open spec fn thread_wf_view(t: ThreadU) -> (bool, bool, bool, bool, bool, bool, bool) {
    (t.edp_descriptors.len() == MAX_NUM_ENDPOINT_DESCRIPTORS, t.syscall_progress is Some, t.lock_state is WriteLocked, t.state is IPC_TRANSIT, t.state.is_endpoint_waiting(), t.blocking_edp_ptr is Some,
        t.syscall_progress is Some && t.syscall_progress->Some_0 is KillContainer)
}

pub open spec fn threads_wf(u: KernelU) -> bool { forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t]] u.thrd_mp.dom().contains(t) ==> thread_wf_at(u.thrd_mp[t]) }

/// An unlocked cpu runs outside a kernel step, and a write-locked cpu write-holds its running thread unless that thread
/// records no syscall progress, as in the offline-check window between the hold and the release or offline step.
pub open spec fn cpus_wf(u: KernelU) -> bool {
    forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x) ==> {
        &&& cpu_outside(u, x) ==> !(u.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u, x) && u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u, x).syscall_progress is None
    }
}

/// The process tree around `p`: children and parent agree and extend the ancestor sequence by one, ancestors have shorter
/// ancestor sequences, children and threads are listed once, every thread of `p` names `p` and is not dangling, and a live process
/// has a page table.
pub open spec fn proc_wf_at(u: KernelU, p: RwLockProcessPtr) -> bool {
    let pr = u.prc_mp[p];
    let par = pr.parent->Some_0;
    &&& forall|ch: RwLockProcessPtr| #![trigger pr.children.contains(ch)] pr.children.contains(ch)
        ==> u.prc_mp.dom().contains(ch) && u.prc_mp[ch].parent == Some(p) && u.prc_mp[ch].uppertree_seq == pr.uppertree_seq.push(p)
    &&& pr.parent is Some ==> u.prc_mp.dom().contains(par) && u.prc_mp[par].children.contains(p) && pr.uppertree_seq == u.prc_mp[par].uppertree_seq.push(par)
    &&& pr.parent is None ==> pr.uppertree_seq.len() == 0
    &&& forall|q: RwLockProcessPtr| #![trigger pr.uppertree_seq.contains(q)] pr.uppertree_seq.contains(q) && u.prc_mp.dom().contains(q)
        ==> u.prc_mp[q].uppertree_seq.len() < pr.uppertree_seq.len()
    &&& pr.children.no_duplicates()
    &&& pr.owned_thrds.no_duplicates()
    &&& forall|t: RwLockThreadPtr| #![trigger pr.owned_thrds.contains(t)] pr.owned_thrds.contains(t) ==> !(u.thrd_mp[t].state is DANGLING) && u.thrd_mp[t].owning_prc == p
    &&& !pr.zombie ==> pr.pt is Some
    &&& pr.owned_thrds.len() > 0 ==> !pr.zombie
}

pub open spec fn processes_wf(u: KernelU) -> bool { forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u, p)] u.prc_mp.dom().contains(p) ==> proc_wf_at(u, p) }

/// The invariants the kill needs from the whole world.
pub open spec fn kill_world_inv(u: KernelU) -> bool { kill_locks_held(u) && killed_held(u) && threads_wf(u) && cpus_wf(u) && processes_wf(u) && killed_ctns_held(u) }

/// Every cpu write-held by another cpu is marked, runs a thread that records no syscall progress, and runs outside a kernel
/// step: the cpu of a killer's running victim between the kill's mark and cpu-to-idle steps.
pub open spec fn victim_cpus_held(u: KernelU) -> bool {
    forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && u.cpu_arr[x as int].lock_state is WriteLocked
        && u.cpu_arr[x as int].lock_state->WriteLocked_writer != x ==> cpu_held_victim(u, x) && u.cpu_arr[x as int].being_killed
}

/// A write-locked cpu whose running thread records syscall progress write-holds itself: a cpu write-held by another cpu runs
/// a thread without progress (`victim_cpus_held`). Every U step precondition inside a syscall names the cpu as its own
/// writer, which this gives the never-blocked proofs.
pub proof fn progress_cpu_self_held(u: KernelU, c: CpuId)
    requires victim_cpus_held(u),
    ensures
        index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].lock_state is WriteLocked && u.cpu_arr[c as int].current_thrd is Some
            && cur_thread(u, c).syscall_progress is Some ==> u.cpu_arr[c as int].lock_state == (LockStateU::WriteLocked { writer: c }),
{ assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]); }

/// The boot facts the kill invariants start from: no process and no container is marked, every thread and process is well
/// formed, and no cpu runs a kernel step.
pub open spec fn kill_quiescent(u: KernelU) -> bool {
    &&& forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p].being_killed] u.prc_mp.dom().contains(p) ==> !u.prc_mp[p].being_killed
    &&& forall|x: RwLockContainerPtr| #![trigger u.ctn_mp[x].being_killed] u.ctn_mp.dom().contains(x) ==> !u.ctn_mp[x].being_killed
    &&& threads_wf(u)
    &&& processes_wf(u)
    &&& forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x) ==> !(u.cpu_arr[x as int].op is InStep)
}

/// A killer that is not on its own process has a target other than its own process; used to name the target's facts.
pub proof fn kill_holds_at(u: KernelU, c: CpuId)
    requires kill_locks_held(u), in_kill(u, c),
    ensures kill_holds(u, c), kill_walking(u, c) ==> kill_walk_holds(u, c), kill_ctn(u, c) ==> kc_holds(u, c),
{ assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]); }

pub proof fn proc_wf_at_of(u: KernelU, p: RwLockProcessPtr)
    requires processes_wf(u), u.prc_mp.dom().contains(p),
    ensures proc_wf_at(u, p),
{}

// ---------------------------------------------------------------------------------------------------------------------
// Wanted locks.

/// Entering locks the cpu, its process, its running thread, and the child at `child_index`.
pub open spec fn kill_enter_wanted(u: KernelU, c: CpuId, child_index: usize) -> bool {
    let cpu = u.cpu_arr[c as int];
    let pp = cpu.current_prc->Some_0;
    &&& cpu.lock_state is Unlocked
    &&& u.prc_mp[pp].lock_state is Unlocked
    &&& u.thrd_mp[cpu.current_thrd->Some_0].lock_state is Unlocked
    &&& u.prc_mp[u.prc_mp[pp].children[child_index as int]].lock_state is Unlocked
}

/// Descending locks the target's first child.
pub open spec fn kill_mark_child_wanted(u: KernelU, c: CpuId) -> bool {
    u.prc_mp[u.prc_mp[kill_process_target(u, c)].children[0]].lock_state is Unlocked
}

/// Marking the target's first thread locks it. A first thread waiting for its reply may already be write-held by `c`, which
/// drops its descriptors one by one, each needing its endpoint unlocked, and then cuts it loose, which needs its caller
/// unlocked or, dead, write-held by `c`.
pub open spec fn kill_thread_wanted(u: KernelU, c: CpuId) -> bool {
    let vt = u.thrd_mp[u.prc_mp[kill_process_target(u, c)].owned_thrds[0]];
    let i = crate::family_exit::exit_first_desc(vt, 0);
    let cl = u.thrd_mp[vt.caller->Some_0];
    &&& vt.lock_state is Unlocked || vt.state is WAITING_REPLY && vt.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& vt.state is WAITING_REPLY && i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.edp_mp[vt.edp_descriptors[i]->Some_0].lock_state is Unlocked
    &&& vt.state is WAITING_REPLY && i >= MAX_NUM_ENDPOINT_DESCRIPTORS && vt.caller is Some
        ==> cl.lock_state is Unlocked || cl.state is DANGLING && cl.lock_state == (LockStateU::WriteLocked { writer: c })
}

/// Dequeuing a victim that waits on an endpoint needs that endpoint unlocked; marking the cpu running the victim needs that
/// cpu unlocked, and forcing it to idle needs it write-held by `c`, as the marking step leaves it.
pub open spec fn kill_victim_wanted(u: KernelU, c: CpuId) -> bool {
    let vt = u.thrd_mp[kill_process_stage(u, c)->Thread_thrd_ptr];
    let r = u.cpu_arr[vt.state->RUNNING_cpu_id as int].lock_state;
    &&& vt.state.is_endpoint_waiting() ==> u.edp_mp[vt.blocking_edp_ptr->Some_0].lock_state is Unlocked
    &&& vt.state is RUNNING ==> r is Unlocked || r == (LockStateU::WriteLocked { writer: c })
}

/// Locking the empty target's page table needs it unlocked.
pub open spec fn kill_lock_table_wanted(u: KernelU, c: CpuId) -> bool { u.prc_mp[kill_process_target(u, c)].pt->Some_0.lock_state is Unlocked }

/// The target of killer `c` has given up its PCI functions: its function array is empty and its IOMMU table, if any, is
/// write-locked.
pub open spec fn kill_unowned(u: KernelU, c: CpuId) -> bool {
    let t = u.prc_mp[kill_process_target(u, c)];
    &&& t.pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty()
    &&& t.it is Some ==> t.it->Some_0.lock_state is WriteLocked
}

/// Releasing the target's PCI functions write-locks its IOMMU table, so until the target has given them up it needs the
/// table unlocked.
pub open spec fn kill_unown_wanted(u: KernelU, c: CpuId) -> bool {
    let t = u.prc_mp[kill_process_target(u, c)];
    !kill_unowned(u, c) ==> (t.it is Some ==> t.it->Some_0.lock_state is Unlocked)
}

/// The objects the next step of killer `c` must lock are free.
pub open spec fn kill_wanted_free(u: KernelU, c: CpuId) -> bool {
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let st = kill_process_stage(u, c);
    let away = tp != kill_own(u, c);
    &&& kill_walking(u, c) ==> {
        &&& away && st is Walk && t.children.len() > 0 ==> kill_mark_child_wanted(u, c)
        &&& away && st is Walk && t.children.len() == 0 && t.owned_thrds.len() > 0 ==> kill_thread_wanted(u, c)
        &&& away && st is Walk && kill_process_target_empty(u, c) && !t.zombie ==> kill_lock_table_wanted(u, c)
        &&& st == (KillStage::Reclaim { flushed: true }) ==> kill_unown_wanted(u, c)
        &&& st is Thread ==> kill_victim_wanted(u, c)
    }
    &&& kill_ctn(u, c) ==> kc_wanted_free(u, c)
}

/// Cpu `i` is the lowest-numbered cpu container `tc` owns.
pub open spec fn kc_lowest_cpu(u: KernelU, tc: RwLockContainerPtr, i: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, i)
    &&& u.cpu_arr[i as int].owning_ctn == tc
    &&& forall|j: int| #![trigger u.cpu_arr[j]] 0 <= j < i ==> u.cpu_arr[j].owning_ctn != tc
}

/// The objects the next container step of container killer `c` must lock are free: the first child container when
/// descending, the root process when marking it, the target's cpu set when moving on to the cpus, and the lowest cpu of the
/// target when moving it.
pub open spec fn kc_wanted_free(u: KernelU, c: CpuId) -> bool {
    let tc = kc_target(u, c);
    let t = u.ctn_mp[tc];
    let st = kc_stage(u, c);
    let away = tc != kill_own_ctn(u, c);
    &&& away && st is Walk && t.children.len() > 0 ==> u.ctn_mp[t.children[0]].lock_state is Unlocked
    &&& away && st is Walk && t.children.len() == 0 && !t.owned_prcs.is_empty() ==> u.prc_mp[t.root_prc].lock_state is Unlocked
    &&& away && st is Walk && t.children.len() == 0 && t.owned_prcs.is_empty() ==> t.cpu_set_lock is Unlocked
    &&& st is Cpus ==> forall|i: CpuId| #![trigger kc_lowest_cpu(u, tc, i)] kc_lowest_cpu(u, tc, i) ==> u.cpu_arr[i as int].lock_state is Unlocked
}

/// The labels of `kill_container` itself; its process steps are the labels of `kill_process`.
pub open spec fn kc_label(l: StepLabel) -> bool {
    ||| l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus
    ||| l is KillContainerMoveCpu || l is KillContainerPages || l is KillContainerMovePage || l is KillContainerRetireStage || l is KillContainerRetire
    ||| l is KillContainerFinish
}

/// Some kill step of `c` is enabled: a step of `kill_process`, or of `kill_container`, whose labels no process killer's
/// pre admits (they require `KillContainer` progress).
pub open spec fn kill_enabled(u: KernelU, c: CpuId) -> bool {
    exists|l: StepLabel, u2: KernelU| #[trigger] labeled_step(l, u, u2, c) && (kill_label(l) || kc_label(l))
}

/// The kill step preconditions every middle step shares hold for a killer walking processes away from its own process.
pub proof fn kill_holds_implies_step_pre(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), in_kill(u, c), kill_holds(u, c), kill_walking(u, c), kill_process_target(u, c) != kill_own(u, c),
    ensures kill_process_middle_step_pre(u, c),
{
    progress_cpu_self_held(u, c);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let tp = kill_process_target(u, c);
    let pp = kill_own(u, c);
    assert(kill_walk_holds(u, c));
    if !kill_ctn(u, c) {
        assert(u.prc_mp[tp].uppertree_seq.contains(pp));
        assert(u.prc_mp[pp].owning_ctn == u.prc_mp[tp].owning_ctn);
    } else {
        assert(kc_holds(u, c));
        assert(kc_target(u, c) != kill_own_ctn(u, c));
    }
}

/// Entering is enabled once its wanted locks are free, for a cpu running a live thread whose process has the child.
pub proof fn kill_enter_wanted_free_implies_enter_enabled(u: KernelU, c: CpuId, child_index: usize)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), cpu_runs_live_thread_at_entry(u, c),
        child_index < u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].children.len(), kill_enter_wanted(u, c, child_index),
    ensures kill_process_enter_step_pre(u, c, child_index),
{
    reveal(kill_process_enter_step_pre);
    let pp = u.cpu_arr[c as int].current_prc->Some_0;
    let ch = u.prc_mp[pp].children[child_index as int];
    proc_wf_at_of(u, pp);
    assert(u.prc_mp[pp].children.contains(ch));
    assert(!u.prc_mp[pp].being_killed && !u.prc_mp[ch].being_killed);
}

// ---------------------------------------------------------------------------------------------------------------------
// Container kill chains under frames.

/// Container `y` keeps its domain membership, lock, mark, ancestors, and parent.
pub open spec fn held_ctn_same(u: KernelU, u2: KernelU, y: RwLockContainerPtr) -> bool {
    &&& u2.ctn_mp.dom().contains(y)
    &&& u2.ctn_mp[y].lock_state == u.ctn_mp[y].lock_state
    &&& u2.ctn_mp[y].being_killed == u.ctn_mp[y].being_killed
    &&& u2.ctn_mp[y].uppertree_seq == u.ctn_mp[y].uppertree_seq
    &&& u2.ctn_mp[y].parent == u.ctn_mp[y].parent
}

/// Every container `c` write-holds keeps what its chain reads.
pub open spec fn held_ctns_same(u: KernelU, u2: KernelU, c: CpuId) -> bool {
    forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
        u.ctn_mp.dom().contains(y) && u.ctn_mp[y].lock_state == (LockStateU::WriteLocked { writer: c }) ==> held_ctn_same(u, u2, y)
}

pub proof fn held_ctns_same_implies_kc_chain_kept(u: KernelU, u2: KernelU, c: CpuId, x: RwLockContainerPtr, n: nat)
    requires kc_chain(u, c, x, n), kill_own_ctn(u2, c) == kill_own_ctn(u, c), held_ctns_same(u, u2, c),
    ensures kc_chain(u2, c, x, n),
    decreases n,
{
    if x != kill_own_ctn(u, c) && n > 0 {
        assert(held_ctn_same(u, u2, x));
        held_ctns_same_implies_kc_chain_kept(u, u2, c, u.ctn_mp[x].parent->Some_0, (n - 1) as nat);
    }
}

pub proof fn held_ctns_same_implies_kc_chain_has_kept(u: KernelU, u2: KernelU, c: CpuId, x: RwLockContainerPtr, y: RwLockContainerPtr, n: nat, m: nat)
    requires kc_chain(u, c, x, m), kc_chain_has(u, c, x, y, n), kill_own_ctn(u2, c) == kill_own_ctn(u, c), held_ctns_same(u, u2, c),
    ensures kc_chain_has(u2, c, x, y, n),
    decreases n,
{
    if x != y && x != kill_own_ctn(u, c) && n > 0 {
        assert(held_ctn_same(u, u2, x));
        held_ctns_same_implies_kc_chain_has_kept(u, u2, c, u.ctn_mp[x].parent->Some_0, y, (n - 1) as nat, (m - 1) as nat);
    }
}

/// The chain of container killer `c` and every container on it stay when the containers it holds stay.
pub proof fn held_ctns_same_implies_kc_chain_ok_kept(u: KernelU, u2: KernelU, c: CpuId)
    requires kc_chain_ok(u, c), kill_own_ctn(u2, c) == kill_own_ctn(u, c), kc_target(u2, c) == kc_target(u, c), held_ctns_same(u, u2, c),
    ensures kc_chain_ok(u2, c), forall|y: RwLockContainerPtr| #![trigger kc_on_chain(u2, c, y)] kc_on_chain(u, c, y) ==> kc_on_chain(u2, c, y),
{
    let m = choose|m: nat| #[trigger] kc_chain(u, c, kc_target(u, c), m);
    held_ctns_same_implies_kc_chain_kept(u, u2, c, kc_target(u, c), m);
    assert(kc_chain(u2, c, kc_target(u2, c), m));
    assert forall|y: RwLockContainerPtr| #![trigger kc_on_chain(u2, c, y)] kc_on_chain(u, c, y) implies kc_on_chain(u2, c, y) by {
        let n = choose|n: nat| #[trigger] kc_chain_has(u, c, kc_target(u, c), y, n);
        held_ctns_same_implies_kc_chain_has_kept(u, u2, c, kc_target(u, c), y, n, m);
        assert(kc_chain_has(u2, c, kc_target(u2, c), y, n));
    };
}

/// A step of another cpu that keeps the container killer `x`'s cpu and thread, every lock it holds, and the containers as
/// `containers_kept` says keeps what `x` holds.
pub proof fn foreign_frames_implies_kc_holds_kept(u: KernelU, u2: KernelU, d: CpuId, x: CpuId)
    requires
        kc_holds(u, x), x != d, u2.cpu_arr[x as int] == u.cpu_arr[x as int], cur_thread(u2, x) == cur_thread(u, x),
        foreign_holds_kept(u, u2, d), containers_kept(u, u2, d),
    ensures kc_holds(u2, x), held_ctns_same(u, u2, x),
{
    assert forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
        u.ctn_mp.dom().contains(y) && u.ctn_mp[y].lock_state == (LockStateU::WriteLocked { writer: x }) implies held_ctn_same(u, u2, y) by {
        assert(u2.ctn_mp.dom().contains(y));
        assert(u2.ctn_mp[y].lock_state == u.ctn_mp[y].lock_state);
    };
    assert(kc_target(u2, x) == kc_target(u, x) && kc_stage(u2, x) == kc_stage(u, x));
    held_ctns_same_implies_kc_chain_ok_kept(u, u2, x);
    let tc = kc_target(u, x);
    let oc = kill_own_ctn(u, x);
    assert(held_ctn_same(u, u2, oc));
    assert(held_ctn_same(u, u2, tc));
    let st = kc_stage(u, x);
    if st is Cpus || st is Pages || st is Retire {
        assert(u2.ctn_mp[tc].cpu_set_lock == u.ctn_mp[tc].cpu_set_lock);
        assert(u2.ctn_mp[tc].owned_prcs == u.ctn_mp[tc].owned_prcs && u2.ctn_mp[tc].children == u.ctn_mp[tc].children);
    }
    if st is Pages || st is Retire {
        assert forall|i: int| #![trigger u2.cpu_arr[i]] 0 <= i < NUM_CPUS implies u2.cpu_arr[i].owning_ctn != tc by {
            assert(u.cpu_arr[i].owning_ctn != tc);
            assert(index_valid(NUM_CPUS, i as CpuId) && u2.cpu_arr[(i as CpuId) as int] == u2.cpu_arr[i]);
        };
    }
}

/// The step keeps every container, with what a chain reads.
pub open spec fn ctns_shape_same(u: KernelU, u2: KernelU) -> bool {
    &&& u2.ctn_mp.dom() == u.ctn_mp.dom()
    &&& forall|y: RwLockContainerPtr| #![trigger u2.ctn_mp[y]] u.ctn_mp.dom().contains(y) ==> held_ctn_same(u, u2, y)
}

/// A step of `d` that keeps every container's shape keeps the marked containers `d` holds on its chain.
pub proof fn ctns_shape_same_implies_own_marks_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kill_world_inv(u), ctns_shape_same(u, u2), u2.cpu_arr[d as int].owning_ctn == u.cpu_arr[d as int].owning_ctn,
        in_kill(u, d) && kill_ctn(u, d) ==> in_kill(u2, d) && kill_ctn(u2, d) && kc_target(u2, d) == kc_target(u, d),
    ensures
        forall|x: RwLockContainerPtr| #![trigger u2.ctn_mp[x].being_killed]
            u2.ctn_mp.dom().contains(x) && u2.ctn_mp[x].being_killed && u2.ctn_mp[x].lock_state == (LockStateU::WriteLocked { writer: d })
                ==> in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x),
        in_kill(u, d) && kill_ctn(u, d) ==> kc_chain_ok(u2, d),
{
    if in_kill(u, d) && kill_ctn(u, d) {
        kill_holds_at(u, d);
        assert forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
            u.ctn_mp.dom().contains(y) && u.ctn_mp[y].lock_state == (LockStateU::WriteLocked { writer: d }) implies held_ctn_same(u, u2, y) by {};
        held_ctns_same_implies_kc_chain_ok_kept(u, u2, d);
    }
    assert forall|x: RwLockContainerPtr| #![trigger u2.ctn_mp[x].being_killed]
        u2.ctn_mp.dom().contains(x) && u2.ctn_mp[x].being_killed && u2.ctn_mp[x].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x) by {
        assert(held_ctn_same(u, u2, x));
        assert(u.ctn_mp[x].being_killed);
    };
}

/// A step of container killer `d` at the processes of its target that keeps its cpu, lock, own process, target, and every
/// container's shape keeps what it holds as a container killer.
pub proof fn ctns_shape_same_implies_kc_holds_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kill_world_inv(u), in_kill(u, d), kill_ctn(u, d), kc_holds(u, d), ctns_shape_same(u, u2), u2.cpu_arr[d as int] == u.cpu_arr[d as int],
        in_kill(u2, d), kill_ctn(u2, d), kc_target(u2, d) == kc_target(u, d), kc_stage(u, d) is Process, kc_stage(u2, d) is Process,
    ensures kc_holds(u2, d),
{
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert(held_ctn_same(u, u2, kill_own_ctn(u, d)));
    assert(held_ctn_same(u, u2, kc_target(u, d)));
}
} // verus!
