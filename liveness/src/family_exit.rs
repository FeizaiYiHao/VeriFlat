//! Round 10: `thread_exit` in the world; its five killed-thread reclaim steps joined in round 24 (`reclaim`). A cpu inside holds its cpu, its
//! thread, its process, and, for its container's root process, its container; a process's last thread also holds the
//! process's tables while it reclaims them (it is a `table_killer` then). `exit_holds` lists what each stage keeps, `exit_wanted_free` the objects the next step
//! locks or needs, and `exit_holds_wanted_free_implies_enabled` shows that some step is then enabled.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_steps::*;
use crate::kill_frame::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_map_4k::current_process_tlb_flush_step;

verus! {
/// The `thread_exit` steps in the world; the exit has no killed-thread reclaim steps since round 36 (`exit_reclaim_label`).
pub open spec fn exit_label(l: StepLabel) -> bool {
    ||| l is ThreadExitEnter || l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable || l is ThreadExitTableHidden
    ||| l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota
    ||| l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie
    ||| exit_reclaim_label(l)
}

/// The killed-thread reclaim labels of `thread_exit`: none since the exit frees a dead caller in its entry step.
pub open spec fn exit_reclaim_label(l: StepLabel) -> bool { false }

pub open spec fn exit_progress(p: SyscallProgress) -> bool { p is ThreadExit || p is ThreadExitReclaim || p is ThreadExitQuota || p is ThreadExitTablesEmptied }

/// `c` is inside `thread_exit`: its cpu is write-locked and its running thread records exit progress.
pub open spec fn in_exit(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& exit_progress(cur_thread(u, c).syscall_progress->Some_0)
}

/// The stages that hold the process's tables.
pub open spec fn exit_reclaiming(p: SyscallProgress) -> bool { p is ThreadExitReclaim || p is ThreadExitQuota }

/// The stages after the flush is recorded and before the tables are unlocked.
pub open spec fn exit_cleared(p: SyscallProgress) -> bool { p == (SyscallProgress::ThreadExitReclaim { flushed: true }) || p is ThreadExitQuota }

/// The stage has returned the quota of `size`.
pub open spec fn exit_returned(p: SyscallProgress, size: PageSize) -> bool {
    ||| p is ThreadExitTablesEmptied
    ||| p is ThreadExitQuota && (size is SZ4k || size is SZ2m && !(p->ThreadExitQuota_returned is SZ4k) || size is SZ1g && p->ThreadExitQuota_returned is SZ1g)
}

/// What exiting cpu `c` holds: its cpu runs its thread's process; it write-holds its thread, without a caller, its process,
/// and, when the process is its container's root process, of depth 0, its container; the descriptors before its position are
/// released, all once it reclaims; a reclaiming thread is its process's last, write-holds the page table, finds it cleared after
/// the flush and without PCI functions once it returns quota, and has returned the quota sizes it records.
pub open spec fn exit_holds(u: KernelU, c: CpuId) -> bool {
    let cpu = u.cpu_arr[c as int];
    let t = cur_thread(u, c);
    let p = t.owning_prc;
    let pr = u.prc_mp[p];
    let prog = t.syscall_progress->Some_0;
    let pt = pr.pt->Some_0;
    &&& cpu.current_prc == Some(p)
    &&& t.owning_ctn == cpu.owning_ctn
    &&& t.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& t.caller is None
    &&& u.prc_mp.dom().contains(p) && pr.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& pr.depth == 0 ==> u.ctn_mp[cpu.owning_ctn].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& prog is ThreadExit ==> prog->ThreadExit_next <= MAX_NUM_ENDPOINT_DESCRIPTORS
    &&& forall|j: int| #![trigger t.edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS && (!(prog is ThreadExit) || j < prog->ThreadExit_next)
        ==> t.edp_descriptors[j] is None
    &&& !(prog is ThreadExit) ==> pr.owned_thrds.len() == 1
    &&& exit_reclaiming(prog) ==> pr.pt is Some && pt.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& prog is ThreadExitQuota ==> pt.pci_functions == Map::<PciBdf, nat>::empty()
    &&& exit_cleared(prog) ==> pt.mapping_4k == Map::<VAddr, MapEntry>::empty() && pt.mapping_2m == Map::<VAddr, MapEntry>::empty()
        && pt.mapping_1g == Map::<VAddr, MapEntry>::empty() && pt.pt_window_locks == Map::<WindowVa, LockStateU>::empty()
    &&& prog is ThreadExitQuota ==> (pr.it is Some ==> iommu_table_4k_empty(pr.it->Some_0))
    &&& exit_returned(prog, PageSize::SZ4k) ==> pr.quota_4k == 0 && t.quota_4k == 0
    &&& exit_returned(prog, PageSize::SZ2m) ==> pr.quota_2m == 0 && t.quota_2m == 0
    &&& exit_returned(prog, PageSize::SZ1g) ==> pr.quota_1g == 0 && t.quota_1g == 0
}

/// Every exiting cpu holds what its stage needs.
pub open spec fn exit_locks_held(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_exit(u, c) ==> exit_holds(u, c) }

pub proof fn exit_holds_at(u: KernelU, c: CpuId)
    requires exit_locks_held(u), in_exit(u, c),
    ensures exit_holds(u, c),
{ assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]); }

/// `d` runs a thread of `p`.
pub open spec fn runs_proc(u: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd is Some && u.cpu_arr[d as int].current_prc == Some(p)
}

/// A process another cpu write-holds stays with its lock and threads, and changes beyond its subtree set only when `d` runs
/// one of its threads, by a PCI rendezvous, or in its page table as the process of the caller `d` records.
pub open spec fn held_procs_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d) ==> {
        &&& u2.prc_mp.dom().contains(p)
        &&& u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state
        &&& u2.prc_mp[p].owned_thrds == u.prc_mp[p].owned_thrds
        &&& proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) || runs_proc(u, d, p) || proc_pci_moved(u.prc_mp[p], u2.prc_mp[p])
            || caller_table_changed(u, u2, d, p) || transit_peer_table_changed(u, u2, d, p)
    }
}

pub proof fn kill_frame_implies_held_procs_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_frame(u, u2, d),
    ensures held_procs_kept(u, u2, d),
{
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d) implies {
        &&& u2.prc_mp.dom().contains(p)
        &&& u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state
        &&& u2.prc_mp[p].owned_thrds == u.prc_mp[p].owned_thrds
        &&& proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) || runs_proc(u, d, p) || proc_pci_moved(u.prc_mp[p], u2.prc_mp[p])
            || caller_table_changed(u, u2, d, p) || transit_peer_table_changed(u, u2, d, p)
    } by { assert(proc_kept(u, u2, d, p)); };
}

pub proof fn kill_d_frame_implies_held_procs_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_d_frame(u, u2, d),
    ensures held_procs_kept(u, u2, d),
{
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d) implies {
        &&& u2.prc_mp.dom().contains(p)
        &&& u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state
        &&& u2.prc_mp[p].owned_thrds == u.prc_mp[p].owned_thrds
        &&& proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) || runs_proc(u, d, p) || proc_pci_moved(u.prc_mp[p], u2.prc_mp[p])
            || caller_table_changed(u, u2, d, p) || transit_peer_table_changed(u, u2, d, p)
    } by { assert(proc_kview(u2.prc_mp[p]).lock_state == proc_kview(u.prc_mp[p]).lock_state); };
}

/// The only thread of a process runs on one cpu: no other cpu runs a thread of it.
pub proof fn sole_thread_implies_not_run_by_other(u: KernelU, x: CpuId, d: CpuId, p: RwLockProcessPtr)
    requires
        kernel_u_ownership_wf(u), index_valid(NUM_CPUS, x), u.cpu_arr[x as int].current_thrd is Some, u.cpu_arr[x as int].current_prc == Some(p),
        u.prc_mp[p].owned_thrds.len() == 1, x != d,
    ensures !runs_proc(u, d, p),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    if runs_proc(u, d, p) {
        let tx = u.cpu_arr[x as int].current_thrd->Some_0;
        let td = u.cpu_arr[d as int].current_thrd->Some_0;
        assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
        assert(u.thrd_mp.dom().contains(tx) && u.thrd_mp.dom().contains(td));
        assert(u.prc_mp[p].owned_thrds.contains(tx) && u.prc_mp[p].owned_thrds.contains(td));
        let s = u.prc_mp[p].owned_thrds;
        let i = choose|i: int| 0 <= i < s.len() && s[i] == tx;
        let j = choose|j: int| 0 <= j < s.len() && s[j] == td;
        assert(i == 0 && j == 0);
        assert(u.thrd_mp[tx].state == (ThreadState::RUNNING { cpu_id: x }));
        assert(u.thrd_mp[td].state == (ThreadState::RUNNING { cpu_id: d }));
    }
}

/// The only thread of `p` runs on `x`, so the caller another cpu `d` records, which waits for its reply, is not a thread of
/// `p`.
pub proof fn sole_thread_implies_not_caller_table_changed(u: KernelU, u2: KernelU, x: CpuId, d: CpuId, p: RwLockProcessPtr)
    requires
        kernel_u_ownership_wf(u), index_valid(NUM_CPUS, x), u.cpu_arr[x as int].current_thrd is Some, u.cpu_arr[x as int].current_prc == Some(p),
        u.prc_mp[p].owned_thrds.len() == 1,
    ensures !caller_table_changed(u, u2, d, p),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    if caller_table_changed(u, u2, d, p) {
        caller_table_changed_implies_has_thread(u, u2, d, p);
        let tx = u.cpu_arr[x as int].current_thrd->Some_0;
        let f = cur_thread(u, d).caller->Some_0;
        assert(u.thrd_mp.dom().contains(tx) && u.prc_mp[p].owned_thrds.contains(tx));
        let s = u.prc_mp[p].owned_thrds;
        let i = choose|i: int| 0 <= i < s.len() && s[i] == tx;
        let j = choose|j: int| 0 <= j < s.len() && s[j] == f;
        assert(i == 0 && j == 0);
        assert(u.thrd_mp[tx].state == (ThreadState::RUNNING { cpu_id: x }));
    }
}

/// The only thread of `p` runs on `x`, so the peer in transit with another cpu `d`'s pages transfer is not a thread of `p`.
pub proof fn sole_thread_implies_not_transit_peer_table_changed(u: KernelU, u2: KernelU, x: CpuId, d: CpuId, p: RwLockProcessPtr)
    requires
        kernel_u_ownership_wf(u), index_valid(NUM_CPUS, x), u.cpu_arr[x as int].current_thrd is Some, u.cpu_arr[x as int].current_prc == Some(p),
        u.prc_mp[p].owned_thrds.len() == 1,
    ensures !transit_peer_table_changed(u, u2, d, p),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    if transit_peer_table_changed(u, u2, d, p) {
        transit_peer_table_changed_implies_has_thread(u, u2, d, p);
        let tx = u.cpu_arr[x as int].current_thrd->Some_0;
        let f = ipc_pages_peer(u, d);
        assert(u.thrd_mp.dom().contains(tx) && u.prc_mp[p].owned_thrds.contains(tx));
        let s = u.prc_mp[p].owned_thrds;
        let i = choose|i: int| 0 <= i < s.len() && s[i] == tx;
        let j = choose|j: int| 0 <= j < s.len() && s[j] == f;
        assert(i == 0 && j == 0);
        assert(u.thrd_mp[tx].state == (ThreadState::RUNNING { cpu_id: x }));
    }
}

/// The only thread of `tp` runs on `d`, which write-holds it and holds no page table, so no cpu holding page tables works on,
/// shares from, or shares into the page table of `tp`.
pub proof fn sole_thread_implies_table_unworked(u: KernelU, d: CpuId, tp: RwLockProcessPtr)
    requires
        kernel_u_ownership_wf(u), index_valid(NUM_CPUS, d), u.cpu_arr[d as int].current_thrd is Some, u.cpu_arr[d as int].current_prc == Some(tp),
        u.prc_mp[tp].owned_thrds.len() == 1, !table_op(u, d), !table_sharer(u, d), cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }),
    ensures table_unworked(u, tp),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(td) && u.prc_mp[tp].owned_thrds.contains(td));
}

/// A step that keeps every other cpu, every foreign hold, and every process another cpu holds keeps the holds of every
/// exiting cpu but `d`, given those of `d`.
pub proof fn frame_implies_exit_locks_held_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), exit_locks_held(u), others_kept(u, u2, d), foreign_holds_kept(u, u2, d), held_procs_kept(u, u2, d),
        empty_held_procs_kept(u, u2, d), in_exit(u2, d) ==> exit_holds(u2, d),
    ensures exit_locks_held(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] in_exit(u2, x) implies exit_holds(u2, x) by {
        if x != d {
            assert(cpu_kept(u, u2, x));
            assert(cur_thread(u2, x) == cur_thread(u, x));
            assert(in_exit(u, x));
            exit_holds_at(u, x);
            let p = cur_thread(u, x).owning_prc;
            assert(held_by_other(u.prc_mp[p].lock_state, d));
            if !(cur_thread(u, x).syscall_progress->Some_0 is ThreadExit) {
                sole_thread_implies_not_run_by_other(u, x, d, p);
                sole_thread_implies_not_caller_table_changed(u, u2, x, d, p);
                sole_thread_implies_not_transit_peer_table_changed(u, u2, x, d, p);
                assert(u2.prc_mp[p].quota_4k == u.prc_mp[p].quota_4k && u2.prc_mp[p].quota_2m == u.prc_mp[p].quota_2m);
                assert(u2.prc_mp[p].quota_1g == u.prc_mp[p].quota_1g);
            }
        }
    };
}

// ---------------------------------------------------------------------------------------------------------------------
// Enabledness.

/// The first descriptor at or after `j` that holds an endpoint, or `MAX_NUM_ENDPOINT_DESCRIPTORS`.
pub open spec fn exit_first_desc(t: ThreadU, j: int) -> int
    decreases MAX_NUM_ENDPOINT_DESCRIPTORS as int - j,
{
    if j < 0 || j >= MAX_NUM_ENDPOINT_DESCRIPTORS as int { MAX_NUM_ENDPOINT_DESCRIPTORS as int }
    else if t.edp_descriptors[j] is Some { j } else { exit_first_desc(t, j + 1) }
}

pub proof fn exit_first_desc_bounds(t: ThreadU, j: int)
    requires 0 <= j <= MAX_NUM_ENDPOINT_DESCRIPTORS,
    ensures
        j <= exit_first_desc(t, j) <= MAX_NUM_ENDPOINT_DESCRIPTORS,
        exit_first_desc(t, j) < MAX_NUM_ENDPOINT_DESCRIPTORS ==> t.edp_descriptors[exit_first_desc(t, j)] is Some,
        forall|k: int| #![trigger t.edp_descriptors[k]] j <= k < exit_first_desc(t, j) ==> t.edp_descriptors[k] is None,
    decreases MAX_NUM_ENDPOINT_DESCRIPTORS as int - j,
{
    if j < MAX_NUM_ENDPOINT_DESCRIPTORS as int && !(t.edp_descriptors[j] is Some) { exit_first_desc_bounds(t, j + 1); }
}

/// The descriptor the next drop or release of exiting cpu `c` clears, or `MAX_NUM_ENDPOINT_DESCRIPTORS`.
pub open spec fn exit_next_desc(u: KernelU, c: CpuId) -> int { exit_first_desc(cur_thread(u, c), cur_thread(u, c).syscall_progress->Some_0->ThreadExit_next as int) }

/// The objects the next step of exiting cpu `c` locks or needs free: the endpoint of its next descriptor, its process's
/// page table before reclaiming, its container's cpu set while flushing, and its process's IOMMU table before giving up the PCI
/// functions.
pub open spec fn exit_wanted_free(u: KernelU, c: CpuId) -> bool {
    let t = cur_thread(u, c);
    let prog = t.syscall_progress->Some_0;
    let pr = u.prc_mp[t.owning_prc];
    let i = exit_next_desc(u, c);
    let ctn = u.ctn_mp[u.cpu_arr[c as int].owning_ctn];
    &&& prog is ThreadExit && i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> u.edp_mp[t.edp_descriptors[i]->Some_0].lock_state is Unlocked
    &&& prog is ThreadExit && i >= MAX_NUM_ENDPOINT_DESCRIPTORS && pr.owned_thrds.len() == 1 ==> pr.pt->Some_0.lock_state is Unlocked
    &&& prog == (SyscallProgress::ThreadExitReclaim { flushed: true }) && !exit_unowned(u, c) ==> (pr.it is Some ==> pr.it->Some_0.lock_state is Unlocked)
    &&& prog == (SyscallProgress::ThreadExitReclaim { flushed: false }) ==> ctn.cpu_set_lock.read_held_by(c) || !(ctn.cpu_set_lock is WriteLocked)
}

/// The process of exiting cpu `c` has given up its PCI functions: its function array is empty and its IOMMU table, if any, is
/// write-locked.
pub open spec fn exit_unowned(u: KernelU, c: CpuId) -> bool {
    let pr = u.prc_mp[cur_thread(u, c).owning_prc];
    &&& pr.pt->Some_0.pci_functions == Map::<PciBdf, nat>::empty()
    &&& pr.it is Some ==> pr.it->Some_0.lock_state is WriteLocked
}

/// Some exit step of `c` is enabled.
pub open spec fn exit_enabled(u: KernelU, c: CpuId) -> bool {
    exists|l: StepLabel, u2: KernelU| #[trigger] labeled_step(l, u, u2, c) && exit_label(l)
}

/// A set of at most one element that contains `x` is `{x}`.
pub proof fn small_set_contains_implies_singleton<A>(s: Set<A>, x: A)
    requires s.len() <= 1, s.contains(x),
    ensures s == set![x],
{
    assert(s.remove(x).len() == 0);
    s.remove(x).lemma_len0_is_empty();
    assert forall|y: A| s.contains(y) implies y == x by { if y != x { assert(s.remove(x).contains(y)); } };
    assert(s =~= set![x]);
}

/// An endpoint whose only reference is `(h, ix)`, held by a thread that waits on no endpoint, has no waiters: a waiter holds
/// a descriptor of the endpoint it waits on (`kernel_u_endpoint_waiter_holds_wf`), which would be a second reference.
pub proof fn sole_reference_not_waiting_implies_queue_empty(u: KernelU, e: RwLockEndpointPtr, h: RwLockThreadPtr, ix: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), threads_wf(u), u.edp_mp.dom().contains(e), u.edp_mp[e].owning_thrds == set![(h, ix)],
        !u.thrd_mp[h].state.is_endpoint_waiting(),
    ensures u.edp_mp[e].queue.len() == 0,
{
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_endpoint_waiter_holds_wf);
    let q = u.edp_mp[e].queue;
    if q.len() > 0 {
        let w = q[0];
        assert(q.contains(w));
        let ds = u.thrd_mp[w].edp_descriptors;
        assert(ds.contains(Some(e)));
        let j = choose|j: int| 0 <= j < ds.len() && ds[j] == Some(e);
        assert(thread_wf_at(u.thrd_mp[w]));
        let jx = j as EndpointIdx;
        assert(ds[jx as int] is Some);
        assert(u.edp_mp[e].owning_thrds.contains((w, jx)));
    }
}

/// The state after `c` finishes its exit, without flushing the default PCID, with the cpu and, for its root process, the
/// container released.
pub open spec fn exit_finish_unlocked_witness(u: KernelU, c: CpuId) -> KernelU {
    let cpu = u.cpu_arr[c as int];
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let td = cpu.current_thrd->Some_0;
    let container = u.ctn_mp[ctn_ptr];
    let released = if u.prc_mp[prc_ptr].depth == 0 { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..container } } else { container };
    let unlocked = KernelU {
        cpu_arr: u.cpu_arr.update(c as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
        ctn_mp: u.ctn_mp.insert(ctn_ptr, released),
        prc_mp: u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..u.prc_mp[prc_ptr] }),
        ..u
    };
    let thread = unlocked.thrd_mp[td];
    let process = unlocked.prc_mp[thread.owning_prc];
    let threads = process.owned_thrds.remove_value(td);
    let z = threads.len() == 0;
    KernelU {
        cpu_arr: unlocked.cpu_arr.update(c as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..unlocked.cpu_arr[c as int] }),
        ctn_mp: Map::new(unlocked.ctn_mp.dom(), |cc: RwLockContainerPtr| {
            let ct = unlocked.ctn_mp[cc];
            let quota_4k = if ct.owned_pgs.contains(td) { (ct.quota_4k + 1) as usize } else { ct.quota_4k };
            if cc == thread.owning_ctn {
                ContainerU {
                    zombie: ct.zombie || (z && ct.root_prc == thread.owning_prc), owned_thrds: ct.owned_thrds.remove(td), quota_4k,
                    free_pcids: if z && process_sole_live_pcid_holder(unlocked, thread.owning_prc) { ct.free_pcids.push(process.pcid) } else { ct.free_pcids }, ..ct
                }
            } else { ContainerU { quota_4k, ..ct } }
        }),
        prc_mp: unlocked.prc_mp.insert(thread.owning_prc, ProcessU {
            zombie: z, pt: if z { None } else { process.pt }, it: if z { None } else { process.it },
            quota_4k: (process.quota_4k + thread.quota_4k) as usize, quota_2m: (process.quota_2m + thread.quota_2m) as usize,
            quota_1g: (process.quota_1g + thread.quota_1g) as usize, owned_thrds: threads, ..process
        }),
        thrd_mp: unlocked.thrd_mp.remove(td),
        ..unlocked
    }
}

/// The state after `c` finishes its exit: for its root process the cpu, still in its kernel step, and the container,
/// under its recorded owner, stay write-held for the release step.
pub open spec fn exit_finish_witness(u: KernelU, c: CpuId) -> KernelU {
    let e = exit_finish_unlocked_witness(u, c);
    let cpu = u.cpu_arr[c as int];
    let ctn_ptr = cpu.owning_ctn;
    if u.prc_mp[cpu.current_prc->Some_0].depth == 0 {
        KernelU {
            cpu_arr: e.cpu_arr.update(c as int, CpuU { lock_state: LockStateU::WriteLocked { writer: c }, op: CpuOpState::InStep, ..e.cpu_arr[c as int] }),
            ctn_mp: e.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: c }, write_owner: u.ctn_mp[ctn_ptr].write_owner, ..e.ctn_mp[ctn_ptr] }),
            ..e
        }
    } else { e }
}

/// Finishing is enabled once its precondition holds; for a root process the container's recorded owner (G44) lets the
/// step keep the container for its release step.
proof fn exit_finish_pre_implies_enabled(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), thread_exit_exit_step_pre(u, c), exit_holds(u, c),
    ensures exit_enabled(u, c),
{
    reveal(kernel_u_own_container_owner_wf);
    reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed); reveal(kernel_u_cpu_ownership_wf); reveal(thread_exit_exit_step_pre);
    let u2 = exit_finish_witness(u, c);
    let e = exit_finish_unlocked_witness(u, c);
    let cpu = u.cpu_arr[c as int];
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    if u.prc_mp[cpu.current_prc->Some_0].depth == 0 {
        reveal(container_release_step_pre);
        assert(u.ctn_mp[cpu.owning_ctn].write_owner is Some);
        assert(e.ctn_mp.dom().contains(cpu.owning_ctn) && e.cpu_arr[c as int].owning_ctn == cpu.owning_ctn && e.cpu_arr[c as int].state is Idle);
        assert(cpu_and_container_unlocked(u2, c).cpu_arr =~= e.cpu_arr);
        assert(cpu_and_container_unlocked(u2, c).ctn_mp =~= e.ctn_mp);
        assert(cpu_and_container_unlocked(u2, c) == e);
        assert(container_release_step_pre(u2, c));
    }
    assert(labeled_step(StepLabel::ThreadExitFinish, u, u2, c));
}

/// The quota step of `c` from its progress.
pub open spec fn exit_quota_witness(u: KernelU, c: CpuId) -> KernelU {
    let thrd_ptr = u.cpu_arr[c as int].current_thrd->Some_0;
    let thread = u.thrd_mp[thrd_ptr];
    let process = u.prc_mp[thread.owning_prc];
    let container = u.ctn_mp[thread.owning_ctn];
    let progress = thread_exit_quota_progress_after(thread.syscall_progress->Some_0);
    let size = progress->Some_0->ThreadExitQuota_returned;
    KernelU {
        ctn_mp: u.ctn_mp.insert(thread.owning_ctn, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + process.quota_4k + thread.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + process.quota_2m + thread.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + process.quota_1g + thread.quota_1g) as usize, ..container },
        }),
        prc_mp: u.prc_mp.insert(thread.owning_prc, match size {
            PageSize::SZ4k => ProcessU { quota_4k: 0, ..process },
            PageSize::SZ2m => ProcessU { quota_2m: 0, ..process },
            PageSize::SZ1g => ProcessU { quota_1g: 0, ..process },
        }),
        thrd_mp: u.thrd_mp.insert(thrd_ptr, match size {
            PageSize::SZ4k => ThreadU { quota_4k: 0, syscall_progress: progress, ..thread },
            PageSize::SZ2m => ThreadU { quota_2m: 0, syscall_progress: progress, ..thread },
            PageSize::SZ1g => ThreadU { quota_1g: 0, syscall_progress: progress, ..thread },
        }),
        ..u
    }
}

/// Before reclaiming the exiting thread drops or releases its next descriptor, locks the tables, or finishes.
proof fn exit_descriptors_implies_enabled(u: KernelU, c: CpuId)
    requires
        victim_cpus_held(u), kernel_u_ownership_wf(u), threads_wf(u), processes_wf(u), in_exit(u, c), exit_holds(u, c), exit_wanted_free(u, c),
        cur_thread(u, c).syscall_progress->Some_0 is ThreadExit,
    ensures exit_enabled(u, c),
{
    reveal(kernel_u_own_container_owner_wf);
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    let cpu = u.cpu_arr[c as int];
    let td = cpu.current_thrd->Some_0;
    let t = u.thrd_mp[td];
    let p = t.owning_prc;
    let pr = u.prc_mp[p];
    let next = t.syscall_progress->Some_0->ThreadExit_next;
    let i = exit_next_desc(u, c);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    exit_first_desc_bounds(t, next as int);
    if i < MAX_NUM_ENDPOINT_DESCRIPTORS {
        let e = t.edp_descriptors[i]->Some_0;
        let ep = u.edp_mp[e];
        let ix = i as EndpointIdx;
        assert(u.thrd_mp[td].edp_descriptors[ix as int] is Some);
        assert(u.edp_mp.dom().contains(e) && ep.owning_thrds.contains((td, ix)));
        let nt = ThreadU { edp_descriptors: t.edp_descriptors.update(i, None), syscall_progress: Some(SyscallProgress::ThreadExit { next: (ix + 1) as EndpointIdx }), ..t };
        reveal(thread_exit_drop_step_pre);
        if ep.owning_thrds.len() > 1 {
            reveal(thread_exit_drop_step);
            let u2 = KernelU {
                thrd_mp: u.thrd_mp.insert(td, nt),
                edp_mp: u.edp_mp.insert(e, EndpointU { owning_thrds: ep.owning_thrds.remove((td, ix)), ..ep }),
                ..u
            };
            assert(labeled_step(StepLabel::ThreadExitDrop, u, u2, c));
        } else {
            reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released);
            small_set_contains_implies_singleton(ep.owning_thrds, (td, ix));
            sole_reference_not_waiting_implies_queue_empty(u, e, td, ix);
            assert(ep.queue =~= Seq::<RwLockThreadPtr>::empty());
            let cm = Map::new(u.ctn_mp.dom(), |cc: RwLockContainerPtr| {
                let container = u.ctn_mp[cc];
                ContainerU {
                    owned_edps: if cc == ep.owning_ctn { container.owned_edps.remove(e) } else { container.owned_edps },
                    quota_4k: if container.owned_pgs.contains(e) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
                }
            });
            let u2 = KernelU { ctn_mp: cm, thrd_mp: u.thrd_mp.insert(td, nt), edp_mp: u.edp_mp.remove(e), ..u };
            assert(labeled_step(StepLabel::ThreadExitRelease, u, u2, c));
        }
    } else {
        assert forall|j: int| #![trigger t.edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS implies t.edp_descriptors[j] is None by {
            if j >= next { assert(t.edp_descriptors[j] is None); }
        };
        assert(pr.owned_thrds.contains(td));
        proc_wf_at_of(u, p);
        if pr.owned_thrds.len() == 1 {
            reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step);
            let u2 = KernelU {
                thrd_mp: u.thrd_mp.insert(td, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: false }), ..t }),
                prc_mp: u.prc_mp.insert(p, ProcessU { pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: c }, ..pr.pt->Some_0 }), ..pr }),
                ..u
            };
            assert(labeled_step(StepLabel::ThreadExitLockTable, u, u2, c));
        } else {
            reveal(thread_exit_exit_step_pre);
            assert(thread_exit_exit_step_pre(u, c));
            exit_finish_pre_implies_enabled(u, c);
        }
    }
}

/// While reclaiming the exiting thread hides, flushes, removes an IOMMU leaf, returns quota, or unlocks; a zombie finishes.
proof fn exit_reclaim_implies_enabled(u: KernelU, c: CpuId)
    requires
        victim_cpus_held(u), kernel_u_ownership_wf(u), in_exit(u, c), exit_holds(u, c), exit_wanted_free(u, c), !(cur_thread(u, c).syscall_progress->Some_0 is ThreadExit),
    ensures exit_enabled(u, c),
{
    reveal(kernel_u_own_container_owner_wf);
    progress_cpu_self_held(u, c);
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[c as int];
    let td = cpu.current_thrd->Some_0;
    let t = u.thrd_mp[td];
    let p = t.owning_prc;
    let pr = u.prc_mp[p];
    let prog = t.syscall_progress->Some_0;
    let ctn_ptr = t.owning_ctn;
    let ctn = u.ctn_mp[ctn_ptr];
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    reveal(thread_exit_reclaim_step_pre);
    if prog == (SyscallProgress::ThreadExitReclaim { flushed: false }) {
        reveal(thread_exit_flush_step_pre);
        if thread_exit_flush_step_pre(u, c) {
            if ctn.cpu_set_lock.read_held_by(c) {
                reveal(thread_exit_record_flush_step);
                let u2 = KernelU {
                    thrd_mp: u.thrd_mp.insert(td, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitReclaim { flushed: true }), ..t }),
                    ctn_mp: u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: ctn.cpu_set_lock.without_reader(c), ..ctn }),
                    ..u
                };
                assert(labeled_step(StepLabel::ThreadExitFlushed, u, u2, c));
            } else {
                reveal(current_process_tlb_flush_step);
                let u2 = KernelU { ctn_mp: u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: ctn.cpu_set_lock.with_reader(c), ..ctn }), ..u };
                assert(labeled_step(StepLabel::ThreadExitTlbFlush, u, u2, c));
            }
        } else {
            reveal(process_pagetable_lowest_l4_hidden);
            let o = pr.pt->Some_0;
            assert(o.mapping_4k.restrict(o.mapping_4k.dom()) =~= o.mapping_4k);
            assert(o.mapping_2m.restrict(o.mapping_2m.dom()) =~= o.mapping_2m);
            assert(o.mapping_1g.restrict(o.mapping_1g.dom()) =~= o.mapping_1g);
            assert(o.pt_window_locks.restrict(o.pt_window_locks.dom()) =~= o.pt_window_locks);
            assert(u.prc_mp.insert(p, pr) =~= u.prc_mp);
            assert(labeled_step(StepLabel::ThreadExitTableHidden, u, u, c));
        }
    } else if prog == (SyscallProgress::ThreadExitReclaim { flushed: true }) && !exit_unowned(u, c) {
        reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_unown_functions_step);
        let pagetable = pr.pt->Some_0;
        let functions = pagetable.pci_functions.dom();
        let table = u.iommu_root_table;
        let u2 = KernelU {
            prc_mp: u.prc_mp.insert(p, ProcessU {
                pt: Some(PageTableU { pci_functions: Map::empty(), ..pagetable }),
                it: match pr.it { Some(x) => Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: c }, did: None, ..x }), None => None },
                ..pr
            }),
            iommu_root_table: IommuRootTableU {
                owners: if functions == Set::<PciBdf>::empty() { table.owners } else { pci_owners_after_release(table.owners, functions) },
                attached: if pr.it is Some { pci_attached_after_detach(table, functions) } else { table.attached },
            },
            iommu_tlb: if pr.it is Some && pr.it->Some_0.did is Some {
                u.iommu_tlb.insert(pr.it->Some_0.did->Some_0, SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
            } else { u.iommu_tlb },
            ..u
        };
        assert(labeled_step(StepLabel::ThreadExitUnown, u, u2, c));
    } else if prog == (SyscallProgress::ThreadExitReclaim { flushed: true }) && pr.it is Some && !iommu_table_4k_empty(pr.it->Some_0) {
        reveal(thread_exit_iommu_leaf_step);
        let it = pr.it->Some_0;
        let m = it.mapping_4k;
        vaddr_set_member_implies_least_member_exists(m.dom(), choose|x: VAddr| m.dom().contains(x));
        let iova = choose|iova: VAddr| m.dom().contains(iova) && forall|other: VAddr| #[trigger] m.dom().contains(other) ==> iova <= other;
        let kept = m.dom().remove(iova);
        let u2 = KernelU { prc_mp: u.prc_mp.insert(p, ProcessU { it: Some(PageTableU { mapping_4k: m.restrict(kept), ..it }), ..pr }), ..u };
        assert(m.restrict(kept).dom() =~= kept);
        assert(m.dom().difference(kept) =~= set![iova]);
        assert(labeled_step(StepLabel::ThreadExitIommuLeaf, u, u2, c));
    } else if prog == (SyscallProgress::ThreadExitQuota { returned: PageSize::SZ1g }) {
        reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_unlock_table_step);
        let u2 = KernelU {
            thrd_mp: u.thrd_mp.insert(td, ThreadU { syscall_progress: Some(SyscallProgress::ThreadExitTablesEmptied), ..t }),
            prc_mp: u.prc_mp.insert(p, ProcessU {
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..pr.pt->Some_0 }),
                it: match pr.it { Some(x) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..x }), None => None },
                ..pr
            }),
            ..u
        };
        assert(labeled_step(StepLabel::ThreadExitUnlockTable, u, u2, c));
    } else if prog is ThreadExitTablesEmptied {
        reveal(thread_exit_exit_step_pre);
        assert(forall|j: int| #![trigger t.edp_descriptors[j]] 0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> t.edp_descriptors[j] is None);
        assert(thread_exit_exit_step_pre(u, c));
        exit_finish_pre_implies_enabled(u, c);
    } else {
        reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_return_quota_step);
        assert(thread_exit_quota_progress_after(prog) is Some);
        assert(labeled_step(StepLabel::ThreadExitQuota, u, exit_quota_witness(u, c), c));
    }
}

/// Property (a) for `thread_exit`, never blocked on free objects: an exiting cpu that holds what its stage needs and whose
/// wanted objects are free has an enabled exit step.
pub proof fn exit_holds_wanted_free_implies_enabled(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), threads_wf(u), processes_wf(u), in_exit(u, c), exit_holds(u, c), exit_wanted_free(u, c),
    ensures exit_enabled(u, c),
{
    reveal(kernel_u_own_container_owner_wf);
    if cur_thread(u, c).syscall_progress->Some_0 is ThreadExit { exit_descriptors_implies_enabled(u, c); } else { exit_reclaim_implies_enabled(u, c); }
}
} // verus!
