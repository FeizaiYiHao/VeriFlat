//! Round 8: what a step of a family other than `kill_process` leaves alone for the kill invariants, and that it keeps
//! them. A step of `d` changes only `d`'s own process, never a process or thread another cpu write-holds in the fields the
//! kill reads, makes no thread dangling, and leaves every changed or new thread well formed.
use vstd::prelude::*;
use crate::*;
use crate::trace::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_steps::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_schedule::*;
use crate::family_env::*;
use crate::family_split_merge::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_hotplug_spec::*;
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_split_2m::syscall_split_2m::syscall_split_2m_spec::*;
use veriflat_syscall_merge_2m::syscall_merge_2m::syscall_merge_2m_spec::*;
use crate::family_call_reply::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*};

verus! {
/// The threads of `p` after the step were its threads before or are new.
pub open spec fn owned_grown_fresh(u: KernelU, u2: KernelU, p: RwLockProcessPtr) -> bool {
    &&& u2.prc_mp[p].owned_thrds.no_duplicates()
    &&& forall|t: RwLockThreadPtr| #![trigger u2.prc_mp[p].owned_thrds.contains(t)] u2.prc_mp[p].owned_thrds.contains(t)
        ==> u.prc_mp[p].owned_thrds.contains(t) || !u.thrd_mp.dom().contains(t) && u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].owning_prc == p
}

/// The children of `p` after the step are its children before and new processes naming `p` as their parent.
pub open spec fn children_grown_fresh(u: KernelU, u2: KernelU, p: RwLockProcessPtr) -> bool {
    &&& u2.prc_mp[p].children.no_duplicates()
    &&& forall|ch: RwLockProcessPtr| #![trigger u.prc_mp[p].children.contains(ch)] u.prc_mp[p].children.contains(ch) ==> u2.prc_mp[p].children.contains(ch)
    &&& forall|ch: RwLockProcessPtr| #![trigger u2.prc_mp[p].children.contains(ch)] u2.prc_mp[p].children.contains(ch) ==> u.prc_mp[p].children.contains(ch)
        || !u.prc_mp.dom().contains(ch) && u2.prc_mp.dom().contains(ch) && u2.prc_mp[ch].parent == Some(p)
            && u2.prc_mp[ch].uppertree_seq == u2.prc_mp[p].uppertree_seq.push(p)
}

/// `b` is `a` with only the PCI functions of its unlocked page table and the domain id of its IOMMU table changed, as a
/// PCI rendezvous changes the peer's process.
pub open spec fn proc_pci_moved(a: ProcessU, b: ProcessU) -> bool {
    &&& a.pt is Some && a.pt->Some_0.lock_state is Unlocked && b.pt is Some
    &&& proc_kview(b) == ProcessU {
        pt: Some(PageTableU { pci_functions: b.pt->Some_0.pci_functions, ..a.pt->Some_0 }),
        it: match a.it { Some(t) => Some(PageTableU { did: b.it->Some_0.did, ..t }), None => None }, ..proc_kview(a)
    }
}

/// Process `p` keeps its parent, ancestors, mark, and table presence; its children change only while `d` holds it, by new
/// processes; its lock changes only from unlocked or from `d`, and its threads only while `d` holds it; it changes beyond
/// its subtree set only as `d`'s running process, while `d` holds it, or, while it has threads, by a PCI rendezvous.
pub open spec fn proc_kept(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    let a = u.prc_mp[p];
    let b = u2.prc_mp[p];
    &&& b.parent == a.parent && b.uppertree_seq == a.uppertree_seq && b.depth == a.depth && b.owning_ctn == a.owning_ctn
    &&& b.children != a.children ==> a.lock_state == (LockStateU::WriteLocked { writer: d }) && children_grown_fresh(u, u2, p)
    &&& b.being_killed == a.being_killed && b.zombie == a.zombie && (b.pt is Some) == (a.pt is Some)
    &&& b.lock_state != a.lock_state ==> a.lock_state is Unlocked || a.lock_state == (LockStateU::WriteLocked { writer: d })
    &&& b.owned_thrds != a.owned_thrds ==> a.lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p) && !a.zombie
    &&& proc_kview(b) != proc_kview(a)
        ==> index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd is Some && u.cpu_arr[d as int].current_prc == Some(p)
            || a.lock_state == (LockStateU::WriteLocked { writer: d }) || a.owned_thrds.len() > 0 && proc_pci_moved(a, b) || caller_table_changed(u, u2, d, p)
            || transit_peer_table_changed(u, u2, d, p)
}

/// The step of `d` changes, of process `p`, only the page table, and `p` is the process of the peer in transit that `d`'s
/// pages transfer records, as the transfer's lock, share, and unlock steps change it.
pub open spec fn transit_peer_table_changed(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    let peer = ipc_pages_peer(u, d);
    let prog = cur_thread(u, d).syscall_progress->Some_0;
    &&& index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd is Some && cur_thread(u, d).syscall_progress is Some
    &&& prog is IpcPages || prog is Share4k && prog->Share4k_origin is IpcPages
    &&& u.thrd_mp.dom().contains(peer) && u.thrd_mp[peer].owning_prc == p && u.thrd_mp[peer].state is IPC_TRANSIT
    &&& proc_kview(u2.prc_mp[p]) == (ProcessU { pt: u2.prc_mp[p].pt, ..proc_kview(u.prc_mp[p]) })
}

/// A process whose thread is in transit with a pages transfer has a thread.
pub proof fn transit_peer_table_changed_implies_has_thread(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr)
    requires kernel_u_ownership_wf(u), transit_peer_table_changed(u, u2, d, p),
    ensures u.prc_mp[p].owned_thrds.len() > 0,
{
    reveal(kernel_u_thread_ownership_wf);
    let peer = ipc_pages_peer(u, d);
    assert(u.thrd_mp.dom().contains(peer));
    assert(u.prc_mp[p].owned_thrds.contains(peer));
}

/// The step of `d` changes, of process `p`, only the page table, and `p` is the process of the caller that `d`'s running
/// thread records, a thread of `p` waiting for its reply after a page fault, as `unmap_caller_4k` changes it.
pub open spec fn caller_table_changed(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    let f = cur_thread(u, d).caller->Some_0;
    &&& index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd is Some && cur_thread(u, d).caller is Some
    &&& u.thrd_mp.dom().contains(f) && u.thrd_mp[f].owning_prc == p && u.thrd_mp[f].state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    &&& proc_kview(u2.prc_mp[p]) == (ProcessU { pt: u2.prc_mp[p].pt, ..proc_kview(u.prc_mp[p]) })
}

/// A process whose caller-recorded thread waits for its reply has a thread.
pub proof fn caller_table_changed_implies_has_thread(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr)
    requires kernel_u_ownership_wf(u), caller_table_changed(u, u2, d, p),
    ensures u.prc_mp[p].owned_thrds.len() > 0, u.prc_mp[p].owned_thrds.contains(cur_thread(u, d).caller->Some_0),
{
    reveal(kernel_u_thread_ownership_wf);
    let f = cur_thread(u, d).caller->Some_0;
    assert(u.thrd_mp.dom().contains(f));
    assert(u.prc_mp[p].owned_thrds.contains(f));
}

/// A process that a step with the kill frame changes beyond its subtree set while `d` does not write-hold it has a thread.
pub proof fn proc_kview_changed_implies_has_thread(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr)
    requires
        kernel_u_ownership_wf(u), proc_kept(u, u2, d, p), proc_kview(u2.prc_mp[p]) != proc_kview(u.prc_mp[p]),
        u.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d }),
    ensures u.prc_mp[p].owned_thrds.len() > 0,
{
    if caller_table_changed(u, u2, d, p) { caller_table_changed_implies_has_thread(u, u2, d, p); }
    else if transit_peer_table_changed(u, u2, d, p) { transit_peer_table_changed_implies_has_thread(u, u2, d, p); }
    else if u.prc_mp[p].owned_thrds.len() == 0 { running_process_has_thread(u, d, p); }
}

/// A process the step creates is unmarked, write-held by `d`, without threads or children, and well formed.
pub open spec fn proc_new_ok(u2: KernelU, d: CpuId, p: RwLockProcessPtr) -> bool {
    let b = u2.prc_mp[p];
    &&& !b.being_killed && b.lock_state == (LockStateU::WriteLocked { writer: d }) && b.owned_thrds.len() == 0 && b.children.len() == 0
    &&& proc_wf_at(u2, p)
}

/// Thread `t` keeps its mark, keeps what the kill reads while another cpu holds it, does not become dangling, stays a zombie
/// or killed, and stays well formed; a new thread is well formed and not dangling.
pub open spec fn thread_kept(u: KernelU, u2: KernelU, d: CpuId, t: RwLockThreadPtr) -> bool {
    let a = u.thrd_mp[t];
    let b = u2.thrd_mp[t];
    &&& u.thrd_mp.dom().contains(t) ==> {
        &&& b.being_killed == a.being_killed && b.owning_prc == a.owning_prc
        &&& a.lock_state is WriteLocked && a.lock_state->WriteLocked_writer != d ==> b.lock_state == a.lock_state && b.state == a.state
            && b.blocking_edp_ptr == a.blocking_edp_ptr && b.syscall_progress == a.syscall_progress && b.caller == a.caller
            && b.edp_descriptors == a.edp_descriptors && b.quota_4k == a.quota_4k && b.quota_2m == a.quota_2m && b.quota_1g == a.quota_1g
            && b.owning_ctn == a.owning_ctn && b.ipc_payload == a.ipc_payload
        &&& b.state is DANGLING ==> a.state is DANGLING
        &&& (a.state is ZOMBIE ==> b.state is ZOMBIE) && (a.state is KILLED ==> b.state is KILLED)
        &&& thread_wf_at(b) || thread_wf_view(b) == thread_wf_view(a)
    }
    &&& !u.thrd_mp.dom().contains(t) ==> thread_wf_at(b) && !(b.state is DANGLING)
}

/// A container disappears only when `d` write-holds it marked; every container keeps its root process, parent, ancestors,
/// and depth, and its mark unless `d` marks it and write-holds it after; a container without processes that `d` does not
/// write-hold keeps its processes and children; and a cpu moves only into a new container or one with processes.
pub open spec fn containers_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp.dom().contains(c)] u.ctn_mp.dom().contains(c) ==> u2.ctn_mp.dom().contains(c)
        || u.ctn_mp[c].lock_state == (LockStateU::WriteLocked { writer: d }) && u.ctn_mp[c].being_killed
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) && u2.ctn_mp.dom().contains(c) ==> {
        &&& u2.ctn_mp[c].root_prc == u.ctn_mp[c].root_prc && u2.ctn_mp[c].parent == u.ctn_mp[c].parent
        &&& u2.ctn_mp[c].uppertree_seq == u.ctn_mp[c].uppertree_seq && u2.ctn_mp[c].depth == u.ctn_mp[c].depth
        &&& u2.ctn_mp[c].being_killed == u.ctn_mp[c].being_killed || !u.ctn_mp[c].being_killed && u2.ctn_mp[c].lock_state == (LockStateU::WriteLocked { writer: d })
        &&& u.ctn_mp[c].owned_prcs.is_empty() && u.ctn_mp[c].lock_state != (LockStateU::WriteLocked { writer: d })
            ==> u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs && u2.ctn_mp[c].children == u.ctn_mp[c].children
    }
    &&& forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && u2.cpu_arr[x as int].owning_ctn != u.cpu_arr[x as int].owning_ctn
        && u.ctn_mp.dom().contains(u2.cpu_arr[x as int].owning_ctn) ==> !u.ctn_mp[u2.cpu_arr[x as int].owning_ctn].owned_prcs.is_empty()
}

/// The kill frame of a step of `d` outside `kill_process`; it also keeps every container's root process and parent.
pub open spec fn kill_frame(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& u.prc_mp.dom().subset_of(u2.prc_mp.dom())
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> proc_kept(u, u2, d, p)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u2.prc_mp.dom().contains(p) && !u.prc_mp.dom().contains(p) ==> proc_new_ok(u2, d, p)
    &&& u.thrd_mp.dom().subset_of(u2.thrd_mp.dom())
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) ==> thread_kept(u, u2, d, t)
    &&& forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep
    &&& u2.kernel_l4_end == u.kernel_l4_end
    &&& containers_kept(u, u2, d)
    &&& u.ctn_mp.dom().subset_of(u2.ctn_mp.dom())
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c].being_killed] u2.ctn_mp.dom().contains(c)
        ==> u2.ctn_mp[c].being_killed == (u.ctn_mp.dom().contains(c) && u.ctn_mp[c].being_killed)
    &&& in_kill(u, d) || in_kill(u2, d) ==> u2.prc_mp == u.prc_mp && u2.thrd_mp == u.thrd_mp
        && u2.cpu_arr[d as int] == u.cpu_arr[d as int] && u2.ctn_mp == u.ctn_mp
    &&& index_valid(NUM_CPUS, d) && !cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || cur_thread(u2, d).syscall_progress is None
}

/// `d`'s running process has a thread, so an empty process is not `d`'s.
proof fn running_process_has_thread(u: KernelU, d: CpuId, p: RwLockProcessPtr)
    requires kernel_u_ownership_wf(u), index_valid(NUM_CPUS, d), u.cpu_arr[d as int].current_thrd is Some, u.cpu_arr[d as int].current_prc == Some(p),
    ensures u.prc_mp[p].owned_thrds.len() > 0,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let t = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(t));
    assert(u.prc_mp[p].owned_thrds.contains(t));
}

/// A process that a cpu other than `d` write-holds stays with its depth, and one without threads keeps everything but its
/// subtree set.
pub open spec fn empty_held_procs_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        && u.prc_mp[p].owned_thrds.len() == 0 ==> u2.prc_mp.dom().contains(p) && proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p])
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].depth == u.prc_mp[p].depth
}

pub proof fn kill_frame_implies_empty_held_procs_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_frame(u, u2, d),
    ensures empty_held_procs_kept(u, u2, d),
{
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        && u.prc_mp[p].owned_thrds.len() == 0 implies u2.prc_mp.dom().contains(p) && proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) by {
        assert(proc_kept(u, u2, d, p));
        if proc_kview(u2.prc_mp[p]) != proc_kview(u.prc_mp[p]) { proc_kview_changed_implies_has_thread(u, u2, d, p); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].depth == u.prc_mp[p].depth by { assert(proc_kept(u, u2, d, p)); };
}

pub proof fn kill_d_frame_implies_empty_held_procs_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_d_frame(u, u2, d),
    ensures empty_held_procs_kept(u, u2, d),
{}

/// A killer other than `d` keeps what it holds across a step with the kill frame.
proof fn kill_frame_implies_kill_holds_kept(u: KernelU, u2: KernelU, d: CpuId, x: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_frame(u, u2, d), foreign_holds_kept(u, u2, d), x != d, in_kill(u, x), cpu_kept(u, u2, x),
    ensures kill_holds(u2, x),
{
    reveal(kernel_u_process_ownership_wf);
    kill_holds_at(u, x);
    let pp = kill_own(u, x);
    assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int] && cur_thread(u2, x) == cur_thread(u, x));
    assert(kill_own(u2, x) == pp);
    assert(proc_kept(u, u2, d, pp));
    if kill_ctn(u, x) { foreign_frames_implies_kc_holds_kept(u, u2, d, x); }
    if kill_walking(u, x) {
        let tp = kill_process_target(u, x);
        let st = kill_process_stage(u, x);
        assert(kill_process_target(u2, x) == tp && kill_process_stage(u2, x) == st);
        assert(proc_kept(u, u2, d, tp));
        assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, x)].uppertree_seq.contains(q)]
            u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, x)].uppertree_seq.contains(q) && (kill_ctn(u2, x) || u2.prc_mp[q].uppertree_seq.contains(pp))
            implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: x }) by {
            assert(proc_kept(u, u2, d, q));
        };
        if st is Thread {
            let v = st->Thread_thrd_ptr;
            assert(u.thrd_mp.dom().contains(v));
            assert(thread_kept(u, u2, d, v));
        }
        if u.prc_mp[tp].owned_thrds.len() == 0 && proc_kview(u2.prc_mp[tp]) != proc_kview(u.prc_mp[tp]) {
            proc_kview_changed_implies_has_thread(u, u2, d, tp);
        }
        assert(kill_walk_holds(u2, x));
    }
}

/// Every step with the kill frame keeps the kill invariants.
pub proof fn kill_frame_implies_kill_world_inv_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), others_kept(u, u2, d), kill_frame(u, u2, d), foreign_holds_kept(u, u2, d),
    ensures kill_world_inv(u2),
{
    reveal(kernel_u_process_threads_wf); reveal(kernel_u_process_ownership_wf);
    if in_kill(u, d) || in_kill(u2, d) {
        assert(cur_thread(u2, d) == cur_thread(u, d));
        assert(in_kill(u, d) && in_kill(u2, d));
        kill_holds_at(u, d);
        assert(kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d) && kill_own(u2, d) == kill_own(u, d));
        assert(kc_target(u2, d) == kc_target(u, d) && kc_stage(u2, d) == kc_stage(u, d));
        assert forall|y: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, y)]
            u.ctn_mp.dom().contains(y) && u.ctn_mp[y].lock_state == (LockStateU::WriteLocked { writer: d }) implies held_ctn_same(u, u2, y) by {};
        if kill_ctn(u, d) {
            held_ctns_same_implies_kc_chain_ok_kept(u, u2, d);
            assert(kc_holds(u2, d));
        }
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] in_kill(u2, x) implies kill_holds(u2, x) by {
        if x != d {
            assert(cpu_kept(u, u2, x));
            assert(in_kill(u, x));
            kill_frame_implies_kill_holds_kept(u, u2, d, x);
        }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed] u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed implies {
        let w = u2.prc_mp[p].lock_state->WriteLocked_writer;
        &&& u2.prc_mp[p].lock_state is WriteLocked
        &&& in_kill(u2, w)
        &&& kill_on_path(u2, w, p)
    } by {
        if !u.prc_mp.dom().contains(p) { assert(proc_new_ok(u2, d, p)); }
        assert(proc_kept(u, u2, d, p));
        assert(u.prc_mp[p].being_killed);
        let w = u.prc_mp[p].lock_state->WriteLocked_writer;
        assert(in_kill(u, w));
        if w != d { assert(cpu_kept(u, u2, w)); }
        assert(cur_thread(u2, w) == cur_thread(u, w));
        kill_holds_at(u, w);
        let tw = kill_process_target(u, w);
        if kill_walking(u, w) {
            assert(proc_kept(u, u2, d, tw));
            if p != tw { assert(proc_kept(u, u2, d, p)); }
        }
    };
    assert forall|y: RwLockContainerPtr| #![trigger u2.ctn_mp[y].being_killed] u2.ctn_mp.dom().contains(y) && u2.ctn_mp[y].being_killed implies {
        let w = u2.ctn_mp[y].lock_state->WriteLocked_writer;
        &&& u2.ctn_mp[y].lock_state is WriteLocked
        &&& in_kill(u2, w)
        &&& kill_ctn(u2, w)
        &&& kc_on_chain(u2, w, y)
    } by {
        assert(u.ctn_mp.dom().contains(y) && u.ctn_mp[y].being_killed);
        let w = u.ctn_mp[y].lock_state->WriteLocked_writer;
        assert(in_kill(u, w) && kill_ctn(u, w));
        kill_holds_at(u, w);
        if w != d {
            assert(cpu_kept(u, u2, w));
            assert(cur_thread(u2, w) == cur_thread(u, w));
            foreign_frames_implies_kc_holds_kept(u, u2, d, w);
            held_ctns_same_implies_kc_chain_ok_kept(u, u2, w);
        } else {
            assert forall|z: RwLockContainerPtr| #![trigger held_ctn_same(u, u2, z)]
                u.ctn_mp.dom().contains(z) && u.ctn_mp[z].lock_state == (LockStateU::WriteLocked { writer: d }) implies held_ctn_same(u, u2, z) by {};
            held_ctns_same_implies_kc_chain_ok_kept(u, u2, d);
        }
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
        assert(thread_kept(u, u2, d, t));
    };
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) implies {
        &&& cpu_outside(u2, x) ==> !(u2.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u2, x) && u2.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u2, x).syscall_progress is None
    } by {
        assert(u.cpu_arr[x as int] == u.cpu_arr[x as int]);
        if x != d { assert(cpu_kept(u, u2, x)); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
        if !u.prc_mp.dom().contains(p) { assert(proc_new_ok(u2, d, p)); } else {
            proc_wf_at_of(u, p);
            let a = u.prc_mp[p];
            let b = u2.prc_mp[p];
            assert(proc_kept(u, u2, d, p));
            assert forall|ch: RwLockProcessPtr| #![trigger b.children.contains(ch)] b.children.contains(ch)
                implies u2.prc_mp.dom().contains(ch) && u2.prc_mp[ch].parent == Some(p) && u2.prc_mp[ch].uppertree_seq == b.uppertree_seq.push(p) by {
                if a.children.contains(ch) { assert(proc_kept(u, u2, d, ch)); } else { assert(children_grown_fresh(u, u2, p)); }
            };
            if b.parent is Some {
                let par = b.parent->Some_0;
                assert(proc_kept(u, u2, d, par));
                assert(a.parent == Some(par) && u.prc_mp[par].children.contains(p));
                if u2.prc_mp[par].children != u.prc_mp[par].children { assert(children_grown_fresh(u, u2, par)); }
            }
            assert forall|q: RwLockProcessPtr| #![trigger b.uppertree_seq.contains(q)] b.uppertree_seq.contains(q) && u2.prc_mp.dom().contains(q)
                implies u2.prc_mp[q].uppertree_seq.len() < b.uppertree_seq.len() by { assert(proc_kept(u, u2, d, q)); };
            assert forall|t: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t)] b.owned_thrds.contains(t)
                implies !(u2.thrd_mp[t].state is DANGLING) && u2.thrd_mp[t].owning_prc == p by {
                if a.owned_thrds.contains(t) {
                    assert(u.thrd_mp.dom().contains(t));
                    assert(thread_kept(u, u2, d, t));
                } else {
                    assert(owned_grown_fresh(u, u2, p));
                    assert(thread_kept(u, u2, d, t));
                }
            };
        }
    };
}

/// A traced step outside endpoint creation keeps the kill frame.
pub proof fn traced_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), new_endpoint_locks_held(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(current_process_pagetable_op_locked);
    match l {
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => {
            reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed);
            assert(in_new_endpoint(u, d));
        },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { range } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {
        assert(u2.prc_mp[p].lock_state != u.prc_mp[p].lock_state ==> u.prc_mp[p].lock_state is Unlocked || u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(u2.prc_mp[p].owned_thrds != u.prc_mp[p].owned_thrds ==> u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p)
            && !u.prc_mp[p].zombie);
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) {
            assert(u2.thrd_mp[t].being_killed == u.thrd_mp[t].being_killed && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc);
            assert(u2.thrd_mp[t].state is DANGLING ==> u.thrd_mp[t].state is DANGLING);
            assert(thread_wf_at(u2.thrd_mp[t]) || thread_wf_view(u2.thrd_mp[t]) == thread_wf_view(u.thrd_mp[t]));
        }
    };
    assert(!in_kill(u, d) && !in_kill(u2, d));
    assert(forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep);
    assert(!cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u2.prc_mp.dom() == u.prc_mp.dom() && u.thrd_mp.dom().subset_of(u2.thrd_mp.dom()) && u2.kernel_l4_end == u.kernel_l4_end);

}

/// A quota allocation keeps the kill frame.
pub proof fn alloc_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), alloc_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::AllocThreadQuota4k { alloc_amount } => { reveal(alloc_thread_quota_4k_step_pre); reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { alloc_amount } => { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { alloc_amount } => { reveal(alloc_thread_quota_2m_step_pre); reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { alloc_amount } => { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { alloc_amount } => { reveal(alloc_thread_quota_1g_step_pre); reveal(kernel_u_process2thread_quota_1g_moved); },
        StepLabel::ReturnQuota4k { return_amount } => { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); },
        StepLabel::ReturnThreadQuota4k { return_amount } => { reveal(return_thread_quota_4k_step_pre); reveal(kernel_u_thread2process_quota_4k_moved); },
        StepLabel::ReturnQuota2m { return_amount } => { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); },
        StepLabel::ReturnThreadQuota2m { return_amount } => { reveal(return_thread_quota_2m_step_pre); reveal(kernel_u_thread2process_quota_2m_moved); },
        StepLabel::ReturnQuota1g { return_amount } => { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); },
        StepLabel::ReturnThreadQuota1g { return_amount } => { reveal(return_thread_quota_1g_step_pre); reveal(kernel_u_thread2process_quota_1g_moved); },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {
        assert(u2.prc_mp[p].lock_state != u.prc_mp[p].lock_state ==> u.prc_mp[p].lock_state is Unlocked || u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(u2.prc_mp[p].owned_thrds != u.prc_mp[p].owned_thrds ==> u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p)
            && !u.prc_mp[p].zombie);
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) {
            assert(u2.thrd_mp[t].being_killed == u.thrd_mp[t].being_killed && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc);
            assert(u2.thrd_mp[t].state is DANGLING ==> u.thrd_mp[t].state is DANGLING);
            assert(thread_wf_at(u2.thrd_mp[t]) || thread_wf_view(u2.thrd_mp[t]) == thread_wf_view(u.thrd_mp[t]));
        }
    };
    assert(!in_kill(u, d) && !in_kill(u2, d));
    assert(forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep);
    assert(!cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u2.prc_mp.dom() == u.prc_mp.dom() && u.thrd_mp.dom().subset_of(u2.thrd_mp.dom()) && u2.kernel_l4_end == u.kernel_l4_end);

}

/// A thread-creation step keeps the kill frame: the new thread is scheduled, unlocked, and joins the process `d` holds.
pub proof fn new_thread_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), new_thread_locks_held(u), new_thread_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf);
    match l {
        StepLabel::NewThreadEnter { regs, uses_fp, endpoint_index } => { reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); },
        StepLabel::NewThreadFinish => {
            reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed);
            assert(in_new_thread(u, d) && new_thread_holds(u, d));
            let pd = u.cpu_arr[d as int].current_prc->Some_0;
            proc_wf_at_of(u, pd);
            running_process_has_thread(u, d, pd);
            let s = u.prc_mp[pd].owned_thrds;
            let n = u2.prc_mp[pd].owned_thrds.last();
            assert(u2.prc_mp[pd].owned_thrds == s.push(n) && !u.thrd_mp.dom().contains(n));
            assert(!s.contains(n));
            assert(s.push(n).no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < s.push(n).len() && 0 <= j < s.push(n).len() && i != j implies s.push(n)[i] != s.push(n)[j] by {
                    if i < s.len() && j < s.len() {} else if i < s.len() { assert(s.contains(s[i])); } else { assert(s.contains(s[j])); }
                };
            };
            assert forall|t: RwLockThreadPtr| #![trigger u2.prc_mp[pd].owned_thrds.contains(t)] u2.prc_mp[pd].owned_thrds.contains(t)
                implies s.contains(t) || !u.thrd_mp.dom().contains(t) && u2.thrd_mp.dom().contains(t) by {
                let i = choose|i: int| 0 <= i < s.push(n).len() && s.push(n)[i] == t;
                if i < s.len() { assert(s[i] == t); }
            };
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {
        assert(u2.prc_mp[p].lock_state != u.prc_mp[p].lock_state ==> u.prc_mp[p].lock_state is Unlocked || u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(u2.prc_mp[p].owned_thrds != u.prc_mp[p].owned_thrds ==> u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p)
            && !u.prc_mp[p].zombie);
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) {
            assert(u2.thrd_mp[t].being_killed == u.thrd_mp[t].being_killed && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc);
            assert(u2.thrd_mp[t].state is DANGLING ==> u.thrd_mp[t].state is DANGLING);
            assert(thread_wf_at(u2.thrd_mp[t]) || thread_wf_view(u2.thrd_mp[t]) == thread_wf_view(u.thrd_mp[t]));
        }
    };
    assert(!in_kill(u, d) && !in_kill(u2, d));
    assert(forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep);
    assert(!cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u2.prc_mp.dom() == u.prc_mp.dom() && u.thrd_mp.dom().subset_of(u2.thrd_mp.dom()) && u2.kernel_l4_end == u.kernel_l4_end);

}

/// A hotplug request keeps the kill frame.
pub proof fn cpu_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), cpu_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    match l {
        StepLabel::CpuOfflineRequest { target } => { reveal(cpu_offline_request_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnline { target } => { reveal(cpu_online_step_pre); reveal(kernel_u_cpu_online_changed); },
        StepLabel::CpuOfflineRequestChild { target } => { reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnlineChild { target } => { reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); },
        _ => {},
    }
}

/// A PCI attach or claim keeps the kill frame.
pub proof fn pci_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), pci_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::PciAttach { bus, device, function } => { reveal(pci_attach_dma_step_pre); reveal(kernel_u_pci_attach_dma_changed); },
        StepLabel::PciClaim { bus, device, function } => { reveal(pci_claim_step_pre); reveal(kernel_u_pci_claim_changed); },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {
        assert(u2.prc_mp[p].lock_state != u.prc_mp[p].lock_state ==> u.prc_mp[p].lock_state is Unlocked || u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(u2.prc_mp[p].owned_thrds != u.prc_mp[p].owned_thrds ==> u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p)
            && !u.prc_mp[p].zombie);
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) {
            assert(u2.thrd_mp[t].being_killed == u.thrd_mp[t].being_killed && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc);
            assert(u2.thrd_mp[t].state is DANGLING ==> u.thrd_mp[t].state is DANGLING);
            assert(thread_wf_at(u2.thrd_mp[t]) || thread_wf_view(u2.thrd_mp[t]) == thread_wf_view(u.thrd_mp[t]));
        }
    };
    assert(!in_kill(u, d) && !in_kill(u2, d));
    assert(forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep);
    assert(!cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u2.prc_mp.dom() == u.prc_mp.dom() && u.thrd_mp.dom().subset_of(u2.thrd_mp.dom()) && u2.kernel_l4_end == u.kernel_l4_end);

}

/// A switch, pull, or orphan pull keeps the kill frame: the threads it moves are unlocked.
pub proof fn schedule_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), schedule_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::Schedule { flushed_pcid } => { reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); },
        StepLabel::RebalancePull => { reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed); },
        StepLabel::OrphanPull { cursor } => { reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed); },
        _ => {},
    }
}

/// A split or merge section keeps the kill frame.
pub proof fn split_merge_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), split_merge_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
}

/// A handoff, acceptance, reply wake, or pager step keeps the kill frame: the threads it changes are unlocked and stay well
/// formed.
pub proof fn call_reply_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), call_reply_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcCallHandoff { channel_index, in_interrupt, flushed_pcid } => { reveal(ipc_call_handoff_step_pre); reveal(ipc_endpoint_at_entry); reveal(kernel_u_ipc_call_handoff_changed); },
        StepLabel::IpcReplyHandoff { channel_index, flushed_pcid } => { reveal(ipc_reply_handoff_step_pre); reveal(ipc_endpoint_at_entry); reveal(kernel_u_ipc_reply_handoff_changed); },
        StepLabel::IpcAcceptCall { channel_index } => { reveal(ipc_accept_call_step_pre); reveal(ipc_endpoint_at_entry); reveal(kernel_u_ipc_accept_call_changed); },
        StepLabel::IpcReplyWake { payload } => { reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); },
        StepLabel::SetPager { pager_endpoint } => { reveal(set_pager_step_pre); reveal(set_pager_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
}

/// `env_step_implies_kill_frame` for the labels `TrapEnter`, `TrapReturn`, `TrapDivert`, `RegsChanged`, `FpRegsChanged`.
proof fn trap_enter_to_fp_regs_changed_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is TrapEnter || l is TrapReturn || l is TrapDivert || l is RegsChanged || l is FpRegsChanged,
        kernel_u_ownership_wf(u), kill_world_inv(u), locked_cpus_in_step(u), env_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    env_step_implies_frame(u, u2, l, d);
    if index_valid(NUM_CPUS, d) && !cpu_outside(u, d) {
        assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
        assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp);
    }
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step_pre); reveal(kernel_u_trap_enter_step); },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step_pre); reveal(kernel_u_trap_return_step); },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step_pre); reveal(kernel_u_trap_divert_step); },
        StepLabel::RegsChanged { regs } => { reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); },
        StepLabel::FpRegsChanged { fp } => { reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step); },
        _ => {},
    }
}

/// `env_step_implies_kill_frame` for the labels `TrapReturnValuesWritten`, `CpuTlbFilled`, `IommuTlbFilled`,
/// `IommuContextCacheFilled`.
proof fn trap_return_values_written_to_iommu_context_cache_filled_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is TrapReturnValuesWritten || l is CpuTlbFilled || l is IommuTlbFilled || l is IommuContextCacheFilled,
        kernel_u_ownership_wf(u), kill_world_inv(u), locked_cpus_in_step(u), env_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    env_step_implies_frame(u, u2, l, d);
    if index_valid(NUM_CPUS, d) && !cpu_outside(u, d) {
        assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
        assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp);
    }
    match l {
        StepLabel::TrapReturnValuesWritten { rax, rdx, rsi } => {
            reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step);
        },
        StepLabel::CpuTlbFilled { cpu_id, pcid, added } => { reveal(kernel_u_cpu_tlb_filled_step); },
        StepLabel::IommuTlbFilled { did, added } => { reveal(kernel_u_iommu_tlb_filled_step); },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step); },
        _ => {},
    }
}

/// An environment step keeps the kill frame.
pub proof fn env_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), locked_cpus_in_step(u), env_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    if l is TrapEnter || l is TrapReturn || l is TrapDivert || l is RegsChanged || l is FpRegsChanged {
        trap_enter_to_fp_regs_changed_steps_implies_kill_frame(u, u2, l, d);
    } else {
        trap_return_values_written_to_iommu_context_cache_filled_steps_implies_kill_frame(u, u2, l, d);
    }
}
} // verus!
