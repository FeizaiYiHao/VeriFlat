//! Round 18: the one-step call and pager system calls that keep the running thread on its cpu. `receive_call` accepts the
//! calling head of its endpoint (`IpcAcceptCall`) or takes an ordinary block or rendezvous step; `reply` wakes a live caller
//! onto the replying cpu's shard (`IpcReplyWake`); `set_pager` names a pager endpoint (`SetPager`); `caller_pcid` records no
//! step. Each step starts from an unlocked cpu with an unlocked running thread and leaves both unlocked, so it has no inside
//! and is never blocked, and a call records at most one step (none for `caller_pcid`). A reply to the dangling thread of a
//! killed caller takes the dangling-caller path, which has no length bound and is not a world step, so a reply call here
//! is one that does not return `ErrorIpcCallerKilled`.
//!
//! Left out: the call and reply handoffs (`IpcCallHandoff`, also the page-fault entry, and `IpcReplyHandoff`) switch the
//! cpu's running thread and process without a Schedule. A cpu can then hand off back and forth between a thread of a
//! killed process and a live thread forever, which keeps the scheduler entry alternately unwanted and wanted, so the
//! scheduling theorem's hypotheses no longer force a Schedule.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*};

verus! {
pub open spec fn call_reply_label(l: StepLabel) -> bool { l is IpcAcceptCall || l is IpcReplyWake || l is SetPager }

/// One call with its arguments and result.
pub ghost enum CallReplyCall {
    ReceiveCall { ep_idx: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType }, Reply { payload: IPCPayLoad, ret: RetValueType },
    SetPager { pager_endpoint: Option<EndpointIdx>, ret: RetValueType }, CallerPcid,
}

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: one step or nothing, a reply off the
/// dangling-caller path, and nothing for `caller_pcid`.
pub open spec fn call_reply_call_trace_ok(call: CallReplyCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    match call {
        CallReplyCall::ReceiveCall { ep_idx, flushed_default_pcid, ret } => t.len() == 0 || ipc_receive_call_syscall_trace(t, t[0].old_u, t[0].new_u, c, ep_idx, flushed_default_pcid, ret),
        CallReplyCall::Reply { payload, ret } => t.len() == 0 || !(ret is ErrorIpcCallerKilled) && ipc_reply_wake_syscall_trace(t, t[0].old_u, t[0].new_u, c, payload, ret),
        CallReplyCall::SetPager { pager_endpoint, ret } => t.len() == 0 || set_pager_syscall_trace(t, t[0].old_u, t[0].new_u, c, pager_endpoint, ret),
        CallReplyCall::CallerPcid => t.len() == 0,
    }
}

pub open spec fn call_reply_call_bound(call: CallReplyCall) -> nat { if call is CallerPcid { 0 } else { 1 } }

pub proof fn call_reply_call_trace_ok_implies_len_bounded(call: CallReplyCall, t: Seq<KernelStep>, c: CpuId)
    requires call_reply_call_trace_ok(call, t, c),
    ensures t.len() <= call_reply_call_bound(call),
{ reveal(ipc_receive_call_syscall_trace); reveal(ipc_ordinary_syscall_trace); reveal(ipc_reply_wake_syscall_trace); reveal(set_pager_syscall_trace); }

/// An acceptance, reply wake, or pager step of `d` keeps every other cpu, every lock, and every pagetable; `d` is unlocked
/// before and after.
pub proof fn call_reply_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), call_reply_label(l), labeled_step(l, u, u2, d),
    ensures single_step_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcAcceptCall { channel_index } => { reveal(ipc_accept_call_step_pre); reveal(ipc_step_pre); reveal(kernel_u_ipc_accept_call_changed); },
        StepLabel::IpcReplyWake { payload } => { reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); },
        StepLabel::SetPager { pager_endpoint } => { reveal(set_pager_step_pre); reveal(set_pager_step); },
        _ => {},
    }
}
} // verus!
