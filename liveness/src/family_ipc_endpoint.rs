//! The IPC endpoint transfer (`send_endpoint` and `receive_endpoint` meeting a waiting peer, SystemCalls.md §12): the
//! transit step write-holds the cpu, the running thread, and the queue head, which goes into transit with the running thread
//! as its partner; the finish step moves the payload endpoint into the receiver's descriptor, schedules the peer, and
//! releases all three. The finish step needs the payload endpoint unlocked, which another cpu may hold across steps, so a
//! cpu inside the transfer is not in `in_world`: its never-blocked theorem is conditional on that endpoint being free
//! (`world_quiescent_behavior_implies_ipc_endpoint_never_blocked`), as for the kill and the exit. A cpu inside holds its
//! peer and finds the payload descriptor in place (`ipc_endpoints_hold`, design item N8), given the restriction
//! `endpoint_transit_source_valid` (G25 in `u_gaps.md`).
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_iommu::*;
use crate::family_unmap_caller::*;
use crate::trace::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::*;

verus! {
pub open spec fn ipc_endpoint_label(l: StepLabel) -> bool { l is IpcEndpointTransit || l is IpcEndpointFinish }

/// `c` is inside an endpoint transfer: its cpu is write-locked and its running thread records the transfer.
pub open spec fn in_ipc_endpoint(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_array[c as int].lock_state is WriteLocked
    &&& u.cpu_array[c as int].current_thread is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is IpcEndpoint
}

/// The sender of the transfer `c` records: its running thread when it sends, its peer otherwise.
pub open spec fn ipc_endpoint_sender(u: KernelU, c: CpuId) -> RwLockThreadPtr {
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog->IpcEndpoint_caller_sends { u.cpu_array[c as int].current_thread->Some_0 } else { prog->IpcEndpoint_peer }
}

/// The sender's descriptor index the transfer `c` records moves.
pub open spec fn ipc_endpoint_source_index(u: KernelU, c: CpuId) -> EndpointIdx {
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog->IpcEndpoint_caller_sends { prog->IpcEndpoint_payload_index } else { u.thread_map[prog->IpcEndpoint_peer].ipc_payload->Endpoint_endpoint_index }
}

/// The payload endpoint of the transfer `c` records.
pub open spec fn ipc_endpoint_payload(u: KernelU, c: CpuId) -> RwLockEndpointPtr {
    u.thread_map[ipc_endpoint_sender(u, c)].endpoint_descriptors[ipc_endpoint_source_index(u, c) as int]->Some_0
}

/// What `c` inside an endpoint transfer holds: its running thread and its peer, in transit with that thread and without
/// progress, write-held by `c`, and the sender's descriptor at a valid source index.
pub open spec fn ipc_endpoint_holds(u: KernelU, c: CpuId) -> bool {
    let thrd = u.cpu_array[c as int].current_thread->Some_0;
    let peer = cur_thread(u, c).syscall_progress->Some_0->IpcEndpoint_peer;
    &&& u.cpu_array[c as int].current_process is Some
    &&& u.thread_map.dom().contains(thrd) && cur_thread(u, c).lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thread_map.dom().contains(peer) && u.thread_map[peer].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thread_map[peer].state is IPC_TRANSIT && u.thread_map[peer].state->IPC_TRANSIT_partner == thrd && u.thread_map[peer].syscall_progress is None
    &&& edp_idx_valid(ipc_endpoint_source_index(u, c))
    &&& u.thread_map[ipc_endpoint_sender(u, c)].endpoint_descriptors[ipc_endpoint_source_index(u, c) as int] is Some
}

/// Every cpu inside an endpoint transfer holds what `ipc_endpoint_holds` says.
pub open spec fn ipc_endpoints_hold(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_array[c as int]] in_ipc_endpoint(u, c) ==> ipc_endpoint_holds(u, c) }

/// The object the finish step of `c` needs free and does not hold: the payload endpoint.
pub open spec fn ipc_endpoint_wanted_free(u: KernelU, c: CpuId) -> bool { u.endpoint_map[ipc_endpoint_payload(u, c)].lock_state is Unlocked }

/// Restriction `endpoint_transit_source_valid` (G25, `u_gaps.md`): a transit runs in the direction of `send_endpoint` or
/// `receive_endpoint`, and a receiver takes a peer whose recorded payload index is a valid descriptor index. U's transit
/// pre admits every endpoint waiting state, while the finish step reads the direction as `waiting_state is SENDING`, and
/// U states no bound on the payload index a blocked sender records.
pub open spec fn endpoint_transit_source_valid(u: KernelU, l: StepLabel, d: CpuId) -> bool {
    let ws = l->IpcEndpointTransit_waiting_state;
    let thread = cur_thread(u, d);
    let peer = u.thread_map[u.endpoint_map[thread.endpoint_descriptors[l->IpcEndpointTransit_channel_index as int]->Some_0].queue[0]];
    l is IpcEndpointTransit ==> (ws is SENDING || ws is RECEIVING) && (ws is RECEIVING ==> edp_idx_valid(peer.ipc_payload->Endpoint_endpoint_index))
}

/// One call with its arguments and result.
pub ghost struct IpcEndpointCall { pub ep_idx: EndpointIdx, pub waiting_state: ThreadState, pub payload_index: EndpointIdx, pub flushed_default_pcid: bool, pub ret: RetValueType }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it, or nothing.
pub open spec fn ipc_endpoint_call_trace_ok(call: IpcEndpointCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    t.len() == 0 || ipc_endpoint_syscall_trace(t, t[0].old_u, t.last().new_u, c, call.ep_idx, call.waiting_state, call.payload_index, call.flushed_default_pcid, call.ret)
}

pub open spec fn ipc_endpoint_call_bound(call: IpcEndpointCall) -> nat { 2 }

/// An endpoint transfer records at most its transit and finish steps.
pub proof fn ipc_endpoint_call_trace_ok_implies_len_bounded(call: IpcEndpointCall, t: Seq<KernelStep>, c: CpuId)
    requires ipc_endpoint_call_trace_ok(call, t, c),
    ensures t.len() <= ipc_endpoint_call_bound(call),
{ reveal(ipc_endpoint_syscall_trace); reveal(ipc_endpoint_rendezvous_trace); reveal(ipc_ordinary_syscall_trace); }

/// A transit or finish step of `d` keeps every other cpu, every object lock, and every page table, keeps the kill frame and
/// every IOMMU table, and leaves `d` outside every syscall or inside the transfer before and after.
pub proof fn ipc_endpoint_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), ipc_endpoints_hold(u), ipc_endpoint_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2), tables_kept(u, u2), u2.process_map == u.process_map, kill_frame(u, u2, d),
        iommu_tables_kept(u, u2, d), cpu_outside(u, d) || in_ipc_endpoint(u, d), cpu_outside(u2, d) || in_ipc_endpoint(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !table_op(u, d), !table_op(u2, d), !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !in_iommu(u2, d), !in_unmap_caller(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_array[d as int];
    let thrd = ud.current_thread->Some_0;
    match l {
        StepLabel::IpcEndpointTransit { channel_index, waiting_state, payload_index } => {
            reveal(ipc_endpoint_transit_step_pre); reveal(ipc_endpoint_transit_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre);
            let q = u.endpoint_map[u.thread_map[thrd].endpoint_descriptors[channel_index as int]->Some_0].queue;
            let peer = q[0];
            assert(q.contains(peer));
            assert(thread_wf_at(u.thread_map[peer]) && peer != thrd);
            assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies thread_kept(u, u2, d, t) by {
                if t != thrd && t != peer { assert(u2.thread_map[t] == u.thread_map[t]); } else if t == peer { assert(u.thread_map[peer].lock_state is Unlocked); }
            };
        },
        StepLabel::IpcEndpointFinish => {
            reveal(ipc_endpoint_finish_step_pre); reveal(ipc_endpoint_finish_step);
            assert(u.cpu_array[d as int] == ud);
            assert(in_ipc_endpoint(u, d) && ipc_endpoint_holds(u, d));
            let peer = u.thread_map[thrd].syscall_progress->Some_0->IpcEndpoint_peer;
            assert(thread_wf_at(u.thread_map[peer]) && peer != thrd);
            assert forall|t: RwLockThreadPtr| #![trigger u2.thread_map[t]] u2.thread_map.dom().contains(t) implies thread_kept(u, u2, d, t) by {
                if t != thrd && t != peer { assert(u2.thread_map[t] == u.thread_map[t]); }
            };
        },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by {
        let ux = u.cpu_array[x as int];
        if ux.current_thread is Some { assert(u.thread_map[ux.current_thread->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.process_map[p]] u.process_map.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// After a transit or finish step `d` holds what it needs inside the transfer, given the restriction G25.
pub proof fn ipc_endpoint_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), ipc_endpoints_hold(u), ipc_endpoint_label(l), labeled_step(l, u, u2, d), endpoint_transit_source_valid(u, l, d),
    ensures in_ipc_endpoint(u2, d) ==> ipc_endpoint_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcEndpointTransit { channel_index, waiting_state, payload_index } => {
            reveal(ipc_endpoint_transit_step_pre); reveal(ipc_endpoint_transit_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_step_pre);
            let thrd = u.cpu_array[d as int].current_thread->Some_0;
            let q = u.endpoint_map[u.thread_map[thrd].endpoint_descriptors[channel_index as int]->Some_0].queue;
            assert(q.contains(q[0]));
            assert(thread_wf_at(u.thread_map[q[0]]) && q[0] != thrd);
        },
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_finish_step_pre); reveal(ipc_endpoint_finish_step); },
        _ => {},
    }
}

/// A step that keeps every other cpu and, with a kill frame or the frame of a kill or exit step, every thread another cpu
/// write-holds, after which `d` holds what it needs inside a transfer, keeps `ipc_endpoints_hold`.
pub proof fn frame_implies_ipc_endpoints_hold_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        ipc_endpoints_hold(u), others_kept(u, u2, d), kill_frame(u, u2, d) || kill_d_frame(u, u2, d), in_ipc_endpoint(u2, d) ==> ipc_endpoint_holds(u2, d),
    ensures ipc_endpoints_hold(u2),
{
    assert forall|c: CpuId| #![trigger u2.cpu_array[c as int]] in_ipc_endpoint(u2, c) implies ipc_endpoint_holds(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_array[c as int] == u.cpu_array[c as int] && cur_thread(u2, c) == cur_thread(u, c));
            assert(in_ipc_endpoint(u, c) && ipc_endpoint_holds(u, c));
            let thrd = u.cpu_array[c as int].current_thread->Some_0;
            let peer = cur_thread(u, c).syscall_progress->Some_0->IpcEndpoint_peer;
            assert(held_by_other(u.thread_map[peer].lock_state, d) && held_by_other(u.thread_map[thrd].lock_state, d));
            if kill_frame(u, u2, d) { assert(thread_kept(u, u2, d, peer) && thread_kept(u, u2, d, thrd)); }
        }
    };
}

/// Property (a) for the endpoint transfer, conditional: under the world invariant a cpu inside the transfer whose payload
/// endpoint is unlocked has its finish step enabled.
pub proof fn ipc_endpoints_hold_wanted_free_implies_finish_enabled(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), ipc_endpoints_hold(u), in_ipc_endpoint(u, c), ipc_endpoint_wanted_free(u, c),
    ensures ipc_endpoint_finish_step_pre(u, c),
{
    reveal(ipc_endpoint_finish_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    assert(u.cpu_array[c as int] == u.cpu_array[c as int]);
    assert(ipc_endpoint_holds(u, c));
    let peer = cur_thread(u, c).syscall_progress->Some_0->IpcEndpoint_peer;
    assert(u.thread_map.dom().contains(peer));
    let s = ipc_endpoint_sender(u, c);
    let i = ipc_endpoint_source_index(u, c);
    assert(u.thread_map[s].endpoint_descriptors[i as int] is Some);
}
} // verus!
