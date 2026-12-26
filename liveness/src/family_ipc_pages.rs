//! The IPC pages transfer (`send_pages` and `receive_pages` meeting a waiting peer, SystemCalls.md §13). The enter step
//! write-holds the cpu, the running thread, the queue head, which goes into transit with the running thread, and the
//! channel; the lock step read-holds the sender's page table and reads or (to fill) write-holds the receiver's, with the 2M
//! windows of both ranges when both are user ranges; the check step either releases both tables with an error or starts the
//! share (`Share4k` with origin `IpcPages`), whose directory steps are charged to the receiver; a filling transfer downgrades
//! the receiver's table, shares one leaf per page, and unlocks both tables; the finish step schedules the peer and releases
//! the cpu, both threads, and the channel.
//!
//! The lock step needs both page tables free of writers (the receiver's unlocked, to fill), which other cpus hold across
//! steps, so a cpu inside the transfer is not in `in_world`: its never-blocked theorem is conditional on those locks and
//! windows being free (`world_quiescent_behavior_implies_ipc_pages_never_blocked`, hypothesis `ipc_pages_wanted_free`).
//! After the lock step the transfer is a downgrading sharer (`ipc_pages_tables_holder`), whose table facts are those of
//! `sharer_holds_tables`; what it holds besides is `ipc_pages_holds` (design item N8). One restriction closes a U gap:
//! `share_directory_room` (G26) for its directory steps. The former `ipc_pages_read_windows` (G29),
//! `ipc_pages_downgrade_windows` (G30), and `ipc_pages_channel_own` (G31) are gone: the read lock and downgrade pres require
//! every 2M window of the target range and `ipc_pages_held` the channel write-held by the acting cpu (4d71bd1b). The queue
//! head's recorded range is well formed by `kernel_u_ipc_payload_wf` (G28, closed).
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::fill_quota::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::family_kill::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_map_2m::*;
use crate::run_queue::*;
use crate::family_iommu::*;
use crate::family_unmap_caller::*;
use crate::family_ipc_endpoint::*;
use crate::family_share_caller::*;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::share_mapping_4k_spec::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::*;

verus! {
pub open spec fn ipc_pages_label(l: StepLabel) -> bool {
    l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish
}

/// A step of the pages family: one of its own labels, or a directory or leaf step of a pages rendezvous.
pub open spec fn ipc_pages_step(u: KernelU, l: StepLabel, d: CpuId) -> bool {
    ipc_pages_label(l) || (l is Share4kDirectory || l is Share4kLeaf) && ipc_pages_tables_holder(u, d)
}

/// `c` is inside a pages transfer: its cpu is write-locked and its running thread records the transfer or its share.
pub open spec fn in_ipc_pages(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& {
        let p = cur_thread(u, c).syscall_progress->Some_0;
        p is IpcPages || p is Share4k && p->Share4k_origin is IpcPages
    }
}

/// `c` write-holds the channel at descriptor `i` of its running thread.
pub open spec fn ipc_pages_channel_held(u: KernelU, c: CpuId, i: EndpointIdx) -> bool {
    let t = cur_thread(u, c);
    edp_idx_valid(i) && t.edp_descriptors[i as int] is Some && u.edp_mp[t.edp_descriptors[i as int]->Some_0].lock_state == (LockStateU::WriteLocked { writer: c })
}

/// What `c` inside a pages transfer holds: its running thread; its peer, in transit with that thread, without progress, of
/// another process, write-held by `c`; a channel; well-formed ranges of one length; and released tables once it records a
/// result.
pub open spec fn ipc_pages_holds(u: KernelU, c: CpuId) -> bool {
    let thrd = u.cpu_arr[c as int].current_thrd->Some_0;
    let peer = ipc_pages_peer(u, c);
    let prog = table_progress(u, c);
    &&& u.cpu_arr[c as int].current_prc is Some
    &&& u.thrd_mp.dom().contains(thrd) && cur_thread(u, c).lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thrd_mp.dom().contains(peer) && peer != thrd && u.thrd_mp[peer].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thrd_mp[peer].state is IPC_TRANSIT && u.thrd_mp[peer].state->IPC_TRANSIT_partner == thrd && u.thrd_mp[peer].syscall_progress is None
    &&& u.thrd_mp[peer].owning_prc != cur_thread(u, c).owning_prc
    &&& exists|i: EndpointIdx| #[trigger] ipc_pages_channel_held(u, c, i)
    &&& prog is IpcPages ==> prog->IpcPages_source_range.wf() && prog->IpcPages_target_range.wf() && prog->IpcPages_source_range.len > 0
        && prog->IpcPages_source_range.len == prog->IpcPages_target_range.len
    &&& prog is IpcPages && prog->IpcPages_result is Some ==> prog->IpcPages_phase is Unlocked
    &&& prog is IpcPages ==> !(prog->IpcPages_phase is Filled)
}

/// Every cpu inside a pages transfer holds what `ipc_pages_holds` says.
pub open spec fn ipc_pages_hold(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_ipc_pages(u, c) ==> ipc_pages_holds(u, c) }

/// The locks the lock step of `c` needs free and does not hold: before it locks, the sender's page table has no writer, the
/// receiver's is unlocked, and, for user ranges, the existing 2M windows of both ranges are unlocked.
pub open spec fn ipc_pages_wanted_free(u: KernelU, c: CpuId) -> bool {
    let prog = table_progress(u, c);
    let src = prog->IpcPages_source_range;
    let tgt = prog->IpcPages_target_range;
    prog is IpcPages && prog->IpcPages_phase is Unlocked && prog->IpcPages_result is None ==> {
        &&& !(table_lock(u, ipc_pages_source(u, c)) is WriteLocked)
        &&& table_lock(u, ipc_pages_target(u, c)) is Unlocked
        &&& user_va_range(u, src) && user_va_range(u, tgt)
            ==> pagetable_range_windows_unlocked(table_windows(u, ipc_pages_source(u, c)), src) && pagetable_range_windows_unlocked(table_windows(u, ipc_pages_target(u, c)), tgt)
    }
}

/// The descriptor index of a channel `c` write-holds inside a pages transfer.
pub open spec fn ipc_pages_channel(u: KernelU, c: CpuId) -> EndpointIdx { choose|i: EndpointIdx| #[trigger] ipc_pages_channel_held(u, c, i) }

/// Some step of `c` inside a pages transfer is enabled, on the channel it holds.
pub open spec fn ipc_pages_next_pre(u: KernelU, c: CpuId) -> bool {
    let i = ipc_pages_channel(u, c);
    ||| ipc_pages_lock_tables_step_pre(u, c, i, IpcPagesPhase::Fill) || ipc_pages_check_step_pre(u, c, i) || ipc_pages_exit_step_pre(u, c, i)
    ||| share_4k_directory_step_pre(u, c) || ipc_pages_downgrade_step_pre(u, c) || share_4k_leaf_step_pre(u, c) || ipc_pages_unlock_tables_step_pre(u, c)
}

/// One call with its arguments and result.
pub ghost struct IpcPagesCall { pub ep_idx: EndpointIdx, pub waiting_state: ThreadState, pub range: VaRange4k, pub flushed_default_pcid: bool, pub ret: RetValueType }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it, or nothing.
pub open spec fn ipc_pages_call_trace_ok(call: IpcPagesCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    t.len() == 0 || ipc_pages_syscall_trace(t, t[0].old_u, t.last().new_u, c, call.ep_idx, call.waiting_state, call.range, call.flushed_default_pcid, call.ret)
}

/// Enter, lock, check, per page a leaf and up to three directory pages, a downgrade, unlock, and finish.
pub open spec fn ipc_pages_call_bound(call: IpcPagesCall) -> nat { 4 * call.range.len as nat + 6 }

pub proof fn ipc_pages_call_trace_ok_implies_len_bounded(call: IpcPagesCall, t: Seq<KernelStep>, c: CpuId)
    requires ipc_pages_call_trace_ok(call, t, c),
    ensures t.len() <= ipc_pages_call_bound(call),
{
    reveal(ipc_pages_syscall_trace); reveal(ipc_pages_rendezvous_trace); reveal(ipc_ordinary_syscall_trace);
    if t.len() > 0 && !(call.ret is CpuIdle) && !(call.ret is ErrorIpcSameProcess || call.ret is ErrorIpcTypeMismatch) && t.len() >= 2 {
        reveal(ipc_pages_mapping_trace);
        let s = t.subrange(0, t.len() - 1);
        assert(s.len() == t.len() - 1);
    }
}

/// The facts every pages family step starts from about the acting cpu.
pub proof fn ipc_pages_step_implies_start(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d), labeled_step(l, u, u2, d),
    ensures
        index_valid(NUM_CPUS, d), u.cpu_arr[d as int].current_thrd is Some, u.thrd_mp.dom().contains(u.cpu_arr[d as int].current_thrd->Some_0),
        cur_thread(u, d).state == (ThreadState::RUNNING { cpu_id: d }), u.cpu_arr[d as int].current_prc == Some(cur_thread(u, d).owning_prc),
        !(l is IpcPagesEnter) ==> in_ipc_pages(u, d) && ipc_pages_holds(u, d),
        l is IpcPagesEnter ==> cpu_outside(u, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => { reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); },
        StepLabel::IpcPagesLockTables { channel_index, tables } => { reveal(ipc_pages_lock_tables_step_pre); },
        StepLabel::IpcPagesCheck { channel_index } => { reveal(ipc_pages_check_step_pre); },
        StepLabel::IpcPagesDowngrade => { reveal(ipc_pages_downgrade_step_pre); },
        StepLabel::IpcPagesUnlockTables => { reveal(ipc_pages_unlock_tables_step_pre); },
        StepLabel::IpcPagesFinish { channel_index } => { reveal(ipc_pages_exit_step_pre); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); },
        _ => {},
    }
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(tp));
    if !(l is IpcPagesEnter) { assert(in_ipc_pages(u, d)); }
}

/// The thread a pages family step of `d` moves besides its running thread: the queue head it takes into transit, or its
/// recorded peer.
pub open spec fn ipc_pages_moved(u: KernelU, l: StepLabel, d: CpuId) -> RwLockThreadPtr {
    let thread = cur_thread(u, d);
    if l is IpcPagesEnter { u.edp_mp[thread.edp_descriptors[l->IpcPagesEnter_channel_index as int]->Some_0].queue[0] } else { ipc_pages_peer(u, d) }
}

/// The thread a pages family step of `d` moves besides its running thread is another thread that runs on no cpu.
pub proof fn ipc_pages_step_implies_moved_idle(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        u.thrd_mp.dom().contains(ipc_pages_moved(u, l, d)), ipc_pages_moved(u, l, d) != u.cpu_arr[d as int].current_thrd->Some_0,
        !(u.thrd_mp[ipc_pages_moved(u, l, d)].state is RUNNING), thread_wf_at(u.thrd_mp[ipc_pages_moved(u, l, d)]),
        l is IpcPagesEnter ==> u.thrd_mp[ipc_pages_moved(u, l, d)].lock_state is Unlocked && u.thrd_mp[ipc_pages_moved(u, l, d)].state.is_endpoint_waiting(),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => {
            reveal(ipc_pages_enter_step_pre); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
            let q = u.edp_mp[cur_thread(u, d).edp_descriptors[channel_index as int]->Some_0].queue;
            assert(q.contains(q[0]));
        },
        _ => {},
    }
    assert(thread_wf_at(u.thrd_mp[ipc_pages_moved(u, l, d)]));
}

/// `ipc_pages_step_implies_frame` for the labels `IpcPagesEnter`.
proof fn ipc_pages_enter_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesEnter,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => { reveal(ipc_pages_enter_step_pre); reveal(ipc_pages_enter_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `IpcPagesLockTables`.
proof fn ipc_pages_lock_tables_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesLockTables,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `IpcPagesCheck`.
proof fn ipc_pages_check_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesCheck,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `IpcPagesDowngrade`.
proof fn ipc_pages_downgrade_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesDowngrade,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `IpcPagesUnlockTables`.
proof fn ipc_pages_unlock_tables_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesUnlockTables,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `IpcPagesFinish`.
proof fn ipc_pages_finish_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesFinish,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `Share4kDirectory`.
proof fn ipc_pages_share_4k_directory_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kDirectory,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `ipc_pages_step_implies_frame` for the label `Share4kLeaf`.
proof fn ipc_pages_share_4k_leaf_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kLeaf,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let m = ipc_pages_moved(u, l, d);
    reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(m)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// A pages family step of `d` keeps every other cpu and every foreign hold, and `d` is outside or inside the transfer before
/// and after it. One label at a time.
pub proof fn ipc_pages_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(), u2.ctn_mp.dom() == u.ctn_mp.dom(),
        u2.cpu_arr.len() == u.cpu_arr.len(),
        cpu_outside(u, d) || in_ipc_pages(u, d), cpu_outside(u2, d) || in_ipc_pages(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
        !in_share_caller(u2, d),
{
    if l is IpcPagesEnter { ipc_pages_enter_step_implies_frame(u, u2, l, d); }
    else if l is IpcPagesLockTables { ipc_pages_lock_tables_step_implies_frame(u, u2, l, d); }
    else if l is IpcPagesCheck { ipc_pages_check_step_implies_frame(u, u2, l, d); }
    else if l is IpcPagesDowngrade { ipc_pages_downgrade_step_implies_frame(u, u2, l, d); }
    else if l is IpcPagesUnlockTables { ipc_pages_unlock_tables_step_implies_frame(u, u2, l, d); }
    else if l is IpcPagesFinish { ipc_pages_finish_step_implies_frame(u, u2, l, d); }
    else if l is Share4kDirectory { ipc_pages_share_4k_directory_step_implies_frame(u, u2, l, d); }
    else { ipc_pages_share_4k_leaf_step_implies_frame(u, u2, l, d); }
}

/// `ipc_pages_step_implies_kill_frame` for the label `IpcPagesEnter`.
proof fn ipc_pages_enter_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
        l is IpcPagesEnter,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => { reveal(ipc_pages_enter_step_pre); reveal(ipc_pages_enter_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `IpcPagesLockTables`.
proof fn ipc_pages_lock_tables_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesLockTables,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `IpcPagesCheck`.
proof fn ipc_pages_check_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesCheck,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `IpcPagesDowngrade`.
proof fn ipc_pages_downgrade_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesDowngrade,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `IpcPagesUnlockTables`.
proof fn ipc_pages_unlock_tables_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesUnlockTables,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `IpcPagesFinish`.
proof fn ipc_pages_finish_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesFinish,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `Share4kDirectory`.
proof fn ipc_pages_share_4k_directory_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is Share4kDirectory,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `ipc_pages_step_implies_kill_frame` for the label `Share4kLeaf`.
proof fn ipc_pages_share_4k_leaf_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is Share4kLeaf,
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// A pages family step keeps the kill frame: it changes its own cpu and thread, the moved thread, which runs nowhere, and the
/// page tables of its own process and, by `transit_peer_table_changed`, of the peer's. One label at a time.
pub proof fn ipc_pages_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    if l is IpcPagesEnter { ipc_pages_enter_step_implies_kill_frame(u, u2, l, d); }
    else if l is IpcPagesLockTables { ipc_pages_lock_tables_step_implies_kill_frame(u, u2, l, d); }
    else if l is IpcPagesCheck { ipc_pages_check_step_implies_kill_frame(u, u2, l, d); }
    else if l is IpcPagesDowngrade { ipc_pages_downgrade_step_implies_kill_frame(u, u2, l, d); }
    else if l is IpcPagesUnlockTables { ipc_pages_unlock_tables_step_implies_kill_frame(u, u2, l, d); }
    else if l is IpcPagesFinish { ipc_pages_finish_step_implies_kill_frame(u, u2, l, d); }
    else if l is Share4kDirectory { ipc_pages_share_4k_directory_step_implies_kill_frame(u, u2, l, d); }
    else { ipc_pages_share_4k_leaf_step_implies_kill_frame(u, u2, l, d); }
}

/// A pages family step keeps what the status of every other cpu reads beyond its own entry: its kill frame keeps every
/// thread another cpu write-holds and every container's root process, and it keeps the container map's domain.
pub proof fn ipc_pages_step_implies_holder_refs_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures holder_refs_kept(u, u2, d),
{
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_kill_frame(u, u2, l, d);
    kill_frame_and_containers_dom_same_implies_holder_refs_kept(u, u2, d);
}

/// A pages family step other than the finish touches no run queue and no cpu's running thread.
pub proof fn ipc_pages_label_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), ipc_pages_label(l), !(l is IpcPagesFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => { reveal(ipc_pages_enter_step_pre); reveal(ipc_pages_enter_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry); },
        StepLabel::IpcPagesLockTables { channel_index, tables } => { reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step); },
        StepLabel::IpcPagesCheck { channel_index } => { reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step); },
        StepLabel::IpcPagesDowngrade => { reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step); },
        StepLabel::IpcPagesUnlockTables => { reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step); },
        StepLabel::IpcPagesFinish { channel_index } => { reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    if l is IpcPagesEnter {
        let q = u.edp_mp[u.thrd_mp[tp].edp_descriptors[l->IpcPagesEnter_channel_index as int]->Some_0].queue;
        assert(q.contains(q[0]));
        assert(u.thrd_mp[tp].state == (ThreadState::RUNNING { cpu_id: d }));
        assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
            implies waiting(u, x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn by {
            assert(x != q[0] && x != tp);
        };
        assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by { assert(x != q[0] && x != tp); };
    } else {
        assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u.thrd_mp.dom().contains(x)
            implies u2.thrd_mp.dom().contains(x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].being_killed == u.thrd_mp[x].being_killed
                && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn && u2.thrd_mp[x].last_cpu == u.thrd_mp[x].last_cpu by {};
        assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
            implies waiting(u, x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn by {
            assert(u2.thrd_mp.dom().contains(x));
        };
        assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by { assert(u2.thrd_mp[x].state == u.thrd_mp[x].state); };
    }
}

/// `ipc_pages_step_implies_own_holds` for the label `IpcPagesEnter`.
proof fn ipc_pages_enter_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
        l is IpcPagesEnter,
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => {
            reveal(ipc_pages_enter_step_pre); reveal(ipc_pages_enter_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
            let peer = ipc_pages_moved(u, l, d);
            let prog = table_progress(u2, d);
            assert(u.thrd_mp[peer].ipc_payload.wf()) by { reveal(kernel_u_ipc_payload_wf); };
            assert(ipc_pages_peer(u2, d) == peer);
            assert(u2.thrd_mp[peer].owning_prc != cur_thread(u2, d).owning_prc);
            assert(prog->IpcPages_source_range.wf() && prog->IpcPages_target_range.wf());
            assert(ipc_pages_channel_held(u2, d, channel_index));
        },
        _ => {},
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `IpcPagesLockTables`, on the channel `i` that `d` holds.
proof fn ipc_pages_lock_tables_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesLockTables, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `IpcPagesCheck`, on the channel `i` that `d` holds.
proof fn ipc_pages_check_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesCheck, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `IpcPagesDowngrade`, on the channel `i` that `d` holds.
proof fn ipc_pages_downgrade_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesDowngrade, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `IpcPagesUnlockTables`, on the channel `i` that `d` holds.
proof fn ipc_pages_unlock_tables_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesUnlockTables, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `IpcPagesFinish`, on the channel `i` that `d` holds.
proof fn ipc_pages_finish_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is IpcPagesFinish, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `Share4kDirectory`, on the channel `i` that `d` holds.
proof fn ipc_pages_share_4k_directory_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is Share4kDirectory, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_later_steps_implies_own_holds` for the label `Share4kLeaf`, on the channel `i` that `d` holds.
proof fn ipc_pages_share_4k_leaf_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, i: EndpointIdx)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d), l is Share4kLeaf, ipc_pages_channel_held(u, d, i),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_moved_idle(u, u2, l, d);
    ipc_pages_step_implies_frame(u, u2, l, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let ep = cur_thread(u, d).edp_descriptors[i as int]->Some_0;
    assert(u.edp_mp.dom().contains(ep));
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
    if in_ipc_pages(u2, d) {
        assert(u2.thrd_mp[tp].edp_descriptors == u.thrd_mp[tp].edp_descriptors);
        assert(u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state);
        assert(ipc_pages_channel_held(u2, d, i));
        assert(ipc_pages_peer(u2, d) == ipc_pages_peer(u, d));
    }
}

/// `ipc_pages_step_implies_own_holds` for the labels other than `IpcPagesEnter`, one label at a time on the channel `d`
/// holds.
proof fn ipc_pages_later_steps_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
        !(l is IpcPagesEnter),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    ipc_pages_step_implies_start(u, u2, l, d);
    let i = choose|i: EndpointIdx| #[trigger] ipc_pages_channel_held(u, d, i);
    assert(ipc_pages_channel_held(u, d, i));
    if l is IpcPagesLockTables { ipc_pages_lock_tables_step_implies_own_holds(u, u2, l, d, i); }
    else if l is IpcPagesCheck { ipc_pages_check_step_implies_own_holds(u, u2, l, d, i); }
    else if l is IpcPagesDowngrade { ipc_pages_downgrade_step_implies_own_holds(u, u2, l, d, i); }
    else if l is IpcPagesUnlockTables { ipc_pages_unlock_tables_step_implies_own_holds(u, u2, l, d, i); }
    else if l is IpcPagesFinish { ipc_pages_finish_step_implies_own_holds(u, u2, l, d, i); }
    else if l is Share4kDirectory { ipc_pages_share_4k_directory_step_implies_own_holds(u, u2, l, d, i); }
    else { ipc_pages_share_4k_leaf_step_implies_own_holds(u, u2, l, d, i); }
}

/// After a pages family step `d`, if inside the transfer, holds what it needs there, given the restrictions.
pub proof fn ipc_pages_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), ipc_pages_hold(u), ipc_pages_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
{
    if l is IpcPagesEnter { ipc_pages_enter_step_implies_own_holds(u, u2, l, d); } else { ipc_pages_later_steps_implies_own_holds(u, u2, l, d); }
}

/// A step that keeps every other cpu, with a kill frame or the frame of a kill or exit step, and every foreign hold, after
/// which `d` holds what it needs inside a pages transfer, keeps `ipc_pages_hold`.
pub proof fn frame_implies_ipc_pages_hold_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), ipc_pages_hold(u), others_kept(u, u2, d), kill_frame(u, u2, d) || kill_d_frame(u, u2, d),
        foreign_holds_kept(u, u2, d) || kill_d_frame(u, u2, d), in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d),
    ensures ipc_pages_hold(u2),
{
    reveal(kernel_u_endpoint_ownership_wf);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_ipc_pages(u2, c) implies ipc_pages_holds(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int] && cur_thread(u2, c) == cur_thread(u, c));
            assert(in_ipc_pages(u, c) && ipc_pages_holds(u, c));
            let thrd = u.cpu_arr[c as int].current_thrd->Some_0;
            let peer = ipc_pages_peer(u, c);
            assert(held_by_other(u.thrd_mp[peer].lock_state, d) && held_by_other(u.thrd_mp[thrd].lock_state, d));
            if kill_frame(u, u2, d) { assert(thread_kept(u, u2, d, peer) && thread_kept(u, u2, d, thrd)); }
            let i = choose|i: EndpointIdx| #[trigger] ipc_pages_channel_held(u, c, i);
            let ep = cur_thread(u, c).edp_descriptors[i as int]->Some_0;
            assert(u.edp_mp[ep].lock_state == (LockStateU::WriteLocked { writer: c }));
            assert(u.edp_mp.dom().contains(ep));
            assert(ipc_pages_channel_held(u2, c, i));
        }
    };
}

/// The running thread's process and the peer's of a cpu inside a pages transfer are distinct and have page tables.
pub proof fn ipc_pages_holds_implies_tables_present(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), in_ipc_pages(u, c), ipc_pages_holds(u, c),
    ensures
        table_present(u, cur_thread(u, c).owning_prc), table_present(u, u.thrd_mp[ipc_pages_peer(u, c)].owning_prc),
        ipc_pages_source(u, c) != ipc_pages_target(u, c), table_present(u, ipc_pages_source(u, c)), table_present(u, ipc_pages_target(u, c)),
        u.ctn_mp.dom().contains(u.thrd_mp[ipc_pages_peer(u, c)].owning_ctn),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let thrd = u.cpu_arr[c as int].current_thrd->Some_0;
    let peer = ipc_pages_peer(u, c);
    let pp = u.thrd_mp[peer].owning_prc;
    assert(u.thrd_mp.dom().contains(thrd) && u.thrd_mp.dom().contains(peer));
    assert(u.prc_mp.dom().contains(pp) && u.prc_mp[pp].owned_thrds.contains(peer));
    proc_wf_at_of(u, pp);
    assert(u.prc_mp[pp].owned_thrds.len() > 0);
}

/// `ipc_pages_lock_check_implies_locks_and_vas_kept` for the labels `IpcPagesLockTables`.
proof fn ipc_pages_lock_tables_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesLockTables,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is IpcPagesLockTables || l is IpcPagesCheck,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = ipc_pages_source(u, d);
    let p1 = ipc_pages_target(u, d);
    ipc_pages_holds_implies_tables_present(u, d);
    if table_sharer(u, d) {
        assert(sharer_holds_tables(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    if table_progress(u, d) is Share4k { assert(sharer_vas(u, d)); }
    let prog = table_progress(u, d);
    match l {
        StepLabel::IpcPagesLockTables { channel_index, tables } => {
            reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step);
            let src = prog->IpcPages_source_range;
            let tgt = prog->IpcPages_target_range;
            assert(table_proc(u2, d) == p0 && sharer_child(u2, d) == Some(p1));
            assert(table_range(u2, d) == src && sharer_target_range(u2, d) == tgt);
            assert(downgrader_fill_ok(u2, d));
            pager_enter_implies_locks_consistent_kept(u, u2, d, p0, p1, src, tgt, tables is Fill);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `ipc_pages_lock_check_implies_locks_and_vas_kept` for the labels `IpcPagesCheck`.
proof fn ipc_pages_check_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesCheck,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is IpcPagesLockTables || l is IpcPagesCheck,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = ipc_pages_source(u, d);
    let p1 = ipc_pages_target(u, d);
    ipc_pages_holds_implies_tables_present(u, d);
    if table_sharer(u, d) {
        assert(sharer_holds_tables(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    if table_progress(u, d) is Share4k { assert(sharer_vas(u, d)); }
    let prog = table_progress(u, d);
    match l {
        StepLabel::IpcPagesCheck { channel_index } => {
            reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step);
            if ipc_pages_check_result(u, d) is Success {
                let src = prog->IpcPages_source_range;
                let tgt = prog->IpcPages_target_range;
                assert(sharer_payer(u2, d) == ipc_pages_receiver(u, d));
                assert(downgrader_fill_ok(u2, d));
                table_views_same_implies_locks_consistent_kept(u, u2, d);
                let st = u.prc_mp[p0].pt->Some_0;
                let tt = u.prc_mp[p1].pt->Some_0;
                assert forall|k: int| #![trigger src.view()[k]] 0 <= k < src.len implies table_mapping(u2, d).dom().contains(src.view()[k]) by {
                    assert(st.mapping_4k.dom().contains(src.view()[k]));
                };
                assert forall|k: int| #![trigger tgt.view()[k]] 0 <= k < src.len implies !u2.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(tgt.view()[k]) by {
                    assert(!tt.mapping_4k.dom().contains(tgt.view()[k]));
                };
                assert(sharer_vas(u2, d));
                table_mappings_same_implies_vas_kept(u, u2, d);
            } else {
                pager_exit_implies_locks_consistent_kept(u, u2, d, p0, p1);
                table_mappings_same_implies_vas_kept(u, u2, d);
            }
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// The lock and check steps of a pages transfer keep pagetable lock consistency and VA progress.
proof fn ipc_pages_lock_check_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is IpcPagesLockTables || l is IpcPagesCheck,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    if l is IpcPagesLockTables {
        ipc_pages_lock_tables_step_implies_locks_and_vas_kept(u, u2, l, d);
    } else {
        ipc_pages_check_step_implies_locks_and_vas_kept(u, u2, l, d);
    }
}

/// `ipc_pages_release_implies_locks_and_vas_kept` for the labels `IpcPagesDowngrade`.
proof fn ipc_pages_downgrade_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesDowngrade,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is IpcPagesDowngrade || l is IpcPagesUnlockTables,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = ipc_pages_source(u, d);
    let p1 = ipc_pages_target(u, d);
    ipc_pages_holds_implies_tables_present(u, d);
    if table_sharer(u, d) {
        assert(sharer_holds_tables(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    if table_progress(u, d) is Share4k { assert(sharer_vas(u, d)); }
    match l {
        StepLabel::IpcPagesDowngrade => {
            reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step);
            assert(table_lock(u, p1) == (LockStateU::WriteLocked { writer: d }));
            assert(downgrader_fill_ok(u2, d));
            pager_downgrade_implies_locks_consistent_kept(u, u2, d, p1);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `ipc_pages_release_implies_locks_and_vas_kept` for the labels `IpcPagesUnlockTables`.
proof fn ipc_pages_unlock_tables_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcPagesUnlockTables,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is IpcPagesDowngrade || l is IpcPagesUnlockTables,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = ipc_pages_source(u, d);
    let p1 = ipc_pages_target(u, d);
    ipc_pages_holds_implies_tables_present(u, d);
    if table_sharer(u, d) {
        assert(sharer_holds_tables(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    if table_progress(u, d) is Share4k { assert(sharer_vas(u, d)); }
    match l {
        StepLabel::IpcPagesUnlockTables => {
            reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step);
            pager_exit_implies_locks_consistent_kept(u, u2, d, p0, p1);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// The downgrade and unlock steps of a pages transfer keep pagetable lock consistency and VA progress.
proof fn ipc_pages_release_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is IpcPagesDowngrade || l is IpcPagesUnlockTables,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    if l is IpcPagesDowngrade {
        ipc_pages_downgrade_step_implies_locks_and_vas_kept(u, u2, l, d);
    } else {
        ipc_pages_unlock_tables_step_implies_locks_and_vas_kept(u, u2, l, d);
    }
}

/// `ipc_pages_share_steps_implies_locks_and_vas_kept` for the labels `Share4kDirectory`.
proof fn share_4k_directory_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kDirectory,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is Share4kDirectory || l is Share4kLeaf,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = ipc_pages_source(u, d);
    let p1 = ipc_pages_target(u, d);
    ipc_pages_holds_implies_tables_present(u, d);
    if table_sharer(u, d) {
        assert(sharer_holds_tables(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    if table_progress(u, d) is Share4k { assert(sharer_vas(u, d)); }
    match l {
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
            let old_w = table_windows(u, p1);
            let new_w = table_windows(u2, p1);
            if cur_thread(u2, d).syscall_progress->Some_0->Share4k_directory is L3 {
                assert(!new_w.dom().subset_of(old_w.dom()));
                let w0 = choose|w0: WindowVa| new_w.dom().contains(w0) && !old_w.dom().contains(w0);
                assert(new_w == pagetable_window_locks_after_new_l2_page(old_w, spec_v2l4index(w0.va), spec_v2l3index(w0.va), sharer_target_range(u, d), d));
            }
            assert(old_w.dom().subset_of(new_w.dom()));
            assert(sharer_payer(u2, d) == sharer_payer(u, d));
            assert(downgrader_fill_ok(u2, d));
            assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
                && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())) by {};
            assert forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
                table_present(u2, p) && table_windows(u2, p).dom().contains(w) implies window_kept_or_new(u, u2, d, p, w) by {};
            table_frame_implies_locks_consistent_kept(u, u2, d);
            assert(sharer_vas(u2, d)) by {
                assert(table_maps(u2, p0) == table_maps(u, p0) && table_maps(u2, p1) == table_maps(u, p1));
            };
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `ipc_pages_share_steps_implies_locks_and_vas_kept` for the labels `Share4kLeaf`.
proof fn share_4k_leaf_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kLeaf,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is Share4kDirectory || l is Share4kLeaf,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = ipc_pages_source(u, d);
    let p1 = ipc_pages_target(u, d);
    ipc_pages_holds_implies_tables_present(u, d);
    if table_sharer(u, d) {
        assert(sharer_holds_tables(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    if table_progress(u, d) is Share4k { assert(sharer_vas(u, d)); }
    match l {
        StepLabel::Share4kLeaf => {
            reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
            let rs = table_range(u, d);
            let rt = sharer_target_range(u, d);
            let m = sharer_shared(u, d);
            assert(downgrader_fill_ok(u2, d));
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            assert(sharer_vas(u2, d)) by {
                assert(table_maps(u2, p0) == table_maps(u, p0));
                assert forall|k: int| #![trigger rt.view()[k]] m + 1 <= k < rs.len implies !u2.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                    assert(rt.view()[k] != rt.view()[m]);
                };
            };
            pager_leaf_implies_vas_kept(u, u2, d, p1, rt.view()[m]);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// The directory and leaf steps of a pages transfer keep pagetable lock consistency and VA progress.
proof fn ipc_pages_share_steps_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is Share4kDirectory || l is Share4kLeaf,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    if l is Share4kDirectory {
        share_4k_directory_step_implies_locks_and_vas_kept(u, u2, l, d);
    } else {
        share_4k_leaf_step_implies_locks_and_vas_kept(u, u2, l, d);
    }
}

/// Every pages family step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and every
/// IOMMU table.
pub proof fn ipc_pages_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), ipc_pages_hold(u),
        ipc_pages_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    ipc_pages_step_implies_frame(u, u2, l, d);
    ipc_pages_step_implies_start(u, u2, l, d);
    ipc_pages_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    match l {
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => {
            reveal(ipc_pages_enter_step_pre); reveal(ipc_pages_enter_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
            assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
                implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
                assert(table_view(u2, p).0 == table_present(u2, p));
            };
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
                implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
        },
        StepLabel::IpcPagesFinish { channel_index } => {
            reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
            assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
                implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
                assert(table_view(u2, p).0 == table_present(u2, p));
            };
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
                implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
        },
        StepLabel::IpcPagesLockTables { .. } | StepLabel::IpcPagesCheck { .. } => { ipc_pages_lock_check_implies_locks_and_vas_kept(u, u2, l, d); },
        StepLabel::IpcPagesDowngrade | StepLabel::IpcPagesUnlockTables => { ipc_pages_release_implies_locks_and_vas_kept(u, u2, l, d); },
        StepLabel::Share4kDirectory | StepLabel::Share4kLeaf => { ipc_pages_share_steps_implies_locks_and_vas_kept(u, u2, l, d); },
        _ => {},
    }
    windows_grown_implies_fill_quotas_kept(u, u2, d);
}

/// Property (a) for the pages transfer, conditional: under the world invariants a cpu inside the transfer whose wanted locks
/// are free has an enabled step: before locking, the lock step to fill; locked, the check; sharing, as a pager does; after
/// releasing, the finish.
pub proof fn invariants_wanted_free_implies_ipc_pages_enabled(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), kill_world_inv(u), ipc_pages_hold(u), in_ipc_pages(u, c), ipc_pages_wanted_free(u, c),
    ensures ipc_pages_next_pre(u, c),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_check_step_pre); reveal(ipc_pages_exit_step_pre);
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_pre_at); reveal(ipc_pages_downgrade_step_pre);
    reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); reveal(ipc_pages_unlock_tables_step_pre);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    assert(ipc_pages_holds(u, c));
    ipc_pages_holds_implies_tables_present(u, c);
    let i = ipc_pages_channel(u, c);
    assert(ipc_pages_channel_held(u, c, i));
    let thrd = u.cpu_arr[c as int].current_thrd->Some_0;
    let peer = ipc_pages_peer(u, c);
    assert(u.thrd_mp.dom().contains(thrd));
    assert(u.edp_mp.dom().contains(cur_thread(u, c).edp_descriptors[i as int]->Some_0));
    let prog = table_progress(u, c);
    let p0 = ipc_pages_source(u, c);
    let p1 = ipc_pages_target(u, c);
    if prog is IpcPages {
        if prog->IpcPages_result is Some { assert(ipc_pages_exit_step_pre(u, c, i)); }
        else if prog->IpcPages_phase is Unlocked { assert(ipc_pages_lock_tables_step_pre(u, c, i, IpcPagesPhase::Fill)); }
        else {
            assert(table_sharer(u, c));
            assert(sharer_holds_tables(u, c));
            assert(downgrader_fill_ok(u, c));
            assert(ipc_pages_check_step_pre(u, c, i));
        }
    } else {
        assert(table_sharer(u, c));
        assert(sharer_holds_tables(u, c));
        assert(sharer_vas(u, c));
        let r = sharer_payer(u, c);
        assert(u.thrd_mp.dom().contains(r));
        if table_lock(u, p1) is WriteLocked {
            assert(table_lock(u, p1) == (LockStateU::WriteLocked { writer: c }));
            if pagetable_range_windows_exist(table_windows(u, p1), sharer_target_range(u, c)) { assert(ipc_pages_downgrade_step_pre(u, c)); }
            else { assert(share_4k_directory_step_pre(u, c)); }
        } else {
            let m = prog->Share4k_shared as int;
            if m < prog->Share4k_source_range.len {
                assert(table_mapping(u, c).dom().contains(prog->Share4k_source_range.view()[m]));
                assert(!u.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(prog->Share4k_target_range.view()[m]));
                assert(share_4k_leaf_step_pre(u, c));
            } else { assert(ipc_pages_unlock_tables_step_pre(u, c)); }
        }
    }
}
} // verus!
