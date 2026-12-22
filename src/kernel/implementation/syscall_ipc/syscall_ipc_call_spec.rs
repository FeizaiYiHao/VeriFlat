use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;

verus! {
/// The queue head of the endpoint at `edp_idx` of the thread running on `cpu_id`.
pub open spec fn ipc_queue_head(pre: KernelK, cpu_id: CpuId, edp_idx: EndpointIdx) -> RwLockThreadPtr {
    let thread = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view();
    pre.edp_mp.spec_index(thread.edp_descriptors.view().spec_index(edp_idx as int)->Some_0).view().queue.view().spec_index(0)
}

/// The recorded caller of the thread running on `cpu_id`.
pub open spec fn ipc_recorded_caller(pre: KernelK, cpu_id: CpuId) -> RwLockThreadPtr {
    pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().caller->Some_0
}

/// The value a call-family syscall returns for the `payload` it delivers: the carried usize, the error code, address and instruction
/// of a page fault, or Success.
pub open spec fn ipc_call_result(payload: IpcPayload) -> RetValueType {
    match payload {
        IpcPayload::Usize { value } => RetValueType::SuccessUsize { value },
        IpcPayload::PageFault { error_code, addr, rip } => RetValueType::SuccessThreeUsize { value1: error_code as usize, value2: addr, value3: rip },
        _ => RetValueType::Success,
    }
}

/// The value a reply of `payload` delivers to a caller in state `caller_state`: a caller blocked by the page-fault entry resumes with
/// its registers unchanged for an empty reply and ends for a usize reply; any other caller receives the call result of `payload`.
pub open spec fn ipc_reply_result(caller_state: ThreadState, payload: IpcPayload) -> RetValueType {
    if caller_state == (ThreadState::WAITING_REPLY { in_interrupt: true }) {
        if payload is Usize { RetValueType::EndThread } else { RetValueType::ResumeUnchanged }
    } else { ipc_call_result(payload) }
}

/// The value the running receive-call thread returns when it accepts the queue head's call.
pub open spec fn ipc_accept_call_result(pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> RetValueType {
    let thread = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
    ipc_call_result(pre.thrd_mp.spec_index(pre.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0).queue.spec_index(0)).ipc_payload)
}

/// The rejection of a reply_and_receive decided from the state at entry: a cpu no longer Running or marked by a killer, a killed
/// running thread, no recorded caller, or a missing descriptor; then, unless the recorded caller is the dangling thread of a killed
/// caller, a queue of waiting senders or callers or a killed recorded caller.
#[verifier::opaque]
pub open spec fn ipc_reply_and_receive_entry_result(pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> Option<RetValueType> {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let caller = pre.thrd_mp.spec_index(thread.caller->Some_0);
    let endpoint = pre.edp_mp.spec_index(thread.edp_descriptors.spec_index(edp_idx as int)->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { Some(RetValueType::CpuIdle) }
    else if thread.being_killed { Some(RetValueType::ErrorThreadKilled) }
    else if thread.caller is None { Some(RetValueType::ErrorReplyOutOfPhase) }
    else if thread.edp_descriptors.spec_index(edp_idx as int) is None { Some(RetValueType::ErrorInvalidEndpoint) }
    else if !caller.being_killed && caller.state is DANGLING { None }
    else if endpoint.queue.len() != 0 && endpoint.queue_state is SEND { Some(RetValueType::ErrorIpcSameDirection) }
    else if caller.being_killed { Some(RetValueType::ErrorIpcPeerKilled) }
    else { None }
}

/// The unlocked queue head of the endpoint at `edp_idx` is a receive-call waiter of the caller's
/// container, so the caller hands it the CPU.
#[verifier::opaque]
pub open spec fn ipc_call_handoff_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let caller_thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let edp_ptr = caller_thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let callee_thread = old_u.thrd_mp.spec_index(endpoint.queue.spec_index(0));
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& caller_thread.callee is None
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue_state is RECEIVE
    &&& old_u.thrd_mp.dom().contains(endpoint.queue.spec_index(0))
    &&& callee_thread.lock_state is Unlocked
    &&& !callee_thread.being_killed
    &&& callee_thread.state is RECEIVING_CALL
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& callee_thread.blocking_edp_ptr == Some(edp_ptr)
    &&& callee_thread.owning_ctn == caller_thread.owning_ctn
    &&& old_u.prc_mp.dom().contains(callee_thread.owning_prc)
}

/// User-visible call handoff: the queue head records the caller and runs on the caller's CPU, and the caller
/// parks the frame of the cpu's trap-frame slot and waits for the reply.
#[verifier::opaque]
pub open spec fn ipc_call_handoff_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, flushed_pcid: Option<Pcid>) -> bool {
    let caller_thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let edp_ptr = old_u.thrd_mp.spec_index(caller_thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0;
    kernel_u_ipc_call_handoff_changed(old_u, new_u, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, old_u.edp_mp.spec_index(edp_ptr).queue.spec_index(0), in_interrupt, flushed_pcid)
}

/// The running receive-call thread holds no caller and the unlocked queue head of the endpoint at
/// `edp_idx` is a caller of its container, so it accepts the call.
#[verifier::opaque]
pub open spec fn ipc_accept_call_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let edp_ptr = callee_thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let caller_thread = old_u.thrd_mp.spec_index(endpoint.queue.spec_index(0));
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue_state is SEND
    &&& old_u.thrd_mp.dom().contains(endpoint.queue.spec_index(0))
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.being_killed
    &&& caller_thread.state is CALLING
    &&& caller_thread.callee is None
    &&& caller_thread.blocking_edp_ptr == Some(edp_ptr)
    &&& caller_thread.owning_ctn == callee_thread.owning_ctn
}

/// User-visible call acceptance: the queue head leaves the queue and waits for the reply, and the running
/// thread records it as its caller.
#[verifier::opaque]
pub open spec fn ipc_accept_call_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let callee_thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let edp_ptr = old_u.thrd_mp.spec_index(callee_thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0;
    kernel_u_ipc_accept_call_changed(old_u, new_u, cpu_id, callee_thrd_ptr, edp_ptr, edp_idx, old_u.edp_mp.spec_index(edp_ptr).queue.spec_index(0))
}

/// The running thread records an unlocked live caller of its container that waits for its reply, and the
/// endpoint at `edp_idx` is empty or waits in the receive direction.
#[verifier::opaque]
pub open spec fn ipc_reply_handoff_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thrd->Some_0;
    let callee_thread = old_u.thrd_mp.spec_index(callee_thrd_ptr);
    let edp_ptr = callee_thread.edp_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.edp_mp.spec_index(edp_ptr);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thrd_mp.spec_index(caller_thrd_ptr);
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& callee_thread.caller is Some
    &&& callee_thread.callee is None
    &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.being_killed
    &&& caller_thread.state is WAITING_REPLY
    &&& caller_thread.callee == Some(callee_thrd_ptr)
    &&& caller_thread.owning_ctn == callee_thread.owning_ctn
    &&& old_u.prc_mp.dom().contains(caller_thread.owning_prc)
}

/// User-visible reply handoff: the recorded caller resumes on the CPU, and the running thread parks the frame of the cpu's
/// trap-frame slot and waits for the next call on the endpoint at `edp_idx`.
#[verifier::opaque]
pub open spec fn ipc_reply_handoff_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_pcid: Option<Pcid>) -> bool {
    let callee_thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let callee_thread = old_u.thrd_mp.spec_index(callee_thrd_ptr);
    kernel_u_ipc_reply_handoff_changed(old_u, new_u, cpu_id, callee_thrd_ptr, callee_thread.edp_descriptors.spec_index(edp_idx as int)->Some_0, edp_idx, callee_thread.caller->Some_0, flushed_pcid)
}

/// A call is one block step or a CpuIdle stutter as in ordinary IPC, one rendezvous error step against a plain receiver or a
/// foreign receive-call waiter, one handoff step, or a stuttering rejection; `in_interrupt` marks a call made by the page-fault entry.
#[verifier::opaque]
pub open spec fn ipc_call_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, payload: IpcPayload,
    flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    if ret is CpuIdle {
        ipc_ordinary_syscall_trace(trace, pre, post, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload, flushed_default_pcid, ret)
    } else if ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload)
        &&& ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload)
        &&& ipc_rendezvous_step(pre, post, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload)
    } else if ret is Success || ret is SuccessUsize || ret is SuccessThreeUsize {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_call_result(payload)
        &&& ipc_call_handoff_step_pre(pre, cpu_id, edp_idx)
        &&& ipc_call_handoff_step(pre, post, cpu_id, edp_idx, in_interrupt, flushed_pcid)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// A receive_call is one block step or a CpuIdle stutter as in ordinary IPC, one rendezvous error step against a plain sender
/// or a foreign caller, one acceptance step, or a stuttering rejection.
#[verifier::opaque]
pub open spec fn ipc_receive_call_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType) -> bool {
    if ret is CpuIdle {
        ipc_ordinary_syscall_trace(trace, pre, post, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty, flushed_default_pcid, ret)
    } else if ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty)
        &&& ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty)
        &&& ipc_rendezvous_step(pre, post, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty)
    } else if ret is Success || ret is SuccessUsize || ret is SuccessThreeUsize {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_accept_call_result(pre, cpu_id, edp_idx)
        &&& ipc_accept_call_step_pre(pre, cpu_id, edp_idx)
        &&& ipc_accept_call_step(pre, post, cpu_id, edp_idx)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The running thread holds a descriptor at `edp_idx` and records the dangling thread of a killed caller that waits for its reply;
/// either the cpu, the running thread, and the dangling thread are all unlocked, or, when the 4K cache was drained first, all three are
/// write-locked by `cpu_id` with the cpu in a step.
#[verifier::opaque]
pub open spec fn ipc_reply_and_receive_take_over_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thrd->Some_0;
    let callee_thread = old_u.thrd_mp.spec_index(callee_thrd_ptr);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thrd_mp.spec_index(caller_thrd_ptr);
    let held = LockStateU::WriteLocked { writer: cpu_id };
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& old_u.ctn_mp.dom().contains(callee_thread.owning_ctn)
    &&& edp_idx_valid(edp_idx)
    &&& callee_thread.edp_descriptors.spec_index(edp_idx as int) is Some
    &&& callee_thread.caller is Some
    &&& callee_thread.callee is None
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& {
        ||| cpu.lock_state is Unlocked && callee_thread.lock_state is Unlocked && caller_thread.lock_state is Unlocked
        ||| cpu.lock_state == held && cpu.op is InStep && callee_thread.lock_state == held && caller_thread.lock_state == held
    }
    &&& !caller_thread.being_killed
    &&& caller_thread.state is DANGLING
    &&& caller_thread.callee == Some(callee_thrd_ptr)
}

/// When the 4K cache must be drained before the running thread's dead caller is freed, the cpu, the running thread, and the dead
/// caller, write-locked by `cpu_id` since the step began, become visible as one step of their own.
#[verifier::opaque]
pub open spec fn ipc_reply_dangling_caller_locked_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thrd->Some_0;
    let dangling_thrd_ptr = old_u.thrd_mp.spec_index(callee_thrd_ptr).caller->Some_0;
    &&& old_u.thrd_mp.spec_index(callee_thrd_ptr).caller is Some
    &&& old_u.thrd_mp.dom().contains(dangling_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(dangling_thrd_ptr).state is DANGLING
    &&& new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(callee_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(callee_thrd_ptr) })
            .insert(dangling_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(dangling_thrd_ptr) }),
        ..old_u
    })
}

/// A reply to the dangling thread of a killed caller frees it in one step: the running thread drops its caller, the dead caller is
/// freed (`kernel_u_dead_thread_freed`, its page refunding its owning container), and the cpu and the running thread end unlocked.
#[verifier::opaque]
pub open spec fn ipc_reply_dangling_caller_freed_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thrd->Some_0;
    let dangling_thrd_ptr = old_u.thrd_mp.spec_index(callee_thrd_ptr).caller->Some_0;
    let cut = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(callee_thrd_ptr, ThreadU { caller: None, lock_state: LockStateU::Unlocked, ..old_u.thrd_mp.spec_index(callee_thrd_ptr) }),
        ..old_u
    };
    new_u == kernel_u_dead_thread_freed(cut, dangling_thrd_ptr, None)
}

/// A reply_and_receive is one reply handoff step, which returns the reply result for the recorded caller; a reply to the dangling thread of
/// a killed caller is one step that frees it, after a step that shows the locks taken when the 4K cache had to be drained first; a
/// rejection stutters.
#[verifier::opaque]
pub open spec fn ipc_reply_and_receive_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload,
    flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    if ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread {
        let callee_thread = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0);
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_reply_result(pre.thrd_mp.spec_index(callee_thread.caller->Some_0).state, payload)
        &&& ipc_reply_handoff_step_pre(pre, cpu_id, edp_idx)
        &&& ipc_reply_handoff_step(pre, post, cpu_id, edp_idx, flushed_pcid)
    } else if ret is ErrorIpcCallerKilled {
        &&& trace.len() == 1 || trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& ipc_reply_and_receive_take_over_step_pre(pre, cpu_id, edp_idx)
        &&& trace.len() == 2 ==> ipc_reply_dangling_caller_locked_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& trace.last().new_u == post
        &&& ipc_reply_and_receive_take_over_step_pre(trace.last().old_u, cpu_id, edp_idx)
        &&& ipc_reply_dangling_caller_freed_step(trace.last().old_u, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// Dequeues the receive-call callee, runs it on `cpu_id`, records on it the caller and a call depth one more than the caller's, and
/// parks the caller waiting for the reply with the frame of the cpu's trap-frame slot, which then holds the callee's
/// frame; a callee of another process also switches `cpu_id` to that process and updates the affected PCID publication and TLB state.
#[verifier::opaque]
pub(super) open spec fn ipc_call_handoff_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, callee_thrd_ptr: RwLockThreadPtr, in_interrupt: bool) -> bool {
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let old_cpu = cpu_before.view().view();
    let new_cpu = cpu_after.view().view();
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr).view();
    let next_prc_ptr = callee.owning_prc;
    let target = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view();
    let pcid = target.pcid;
    let dirty = cpu_before.view().tlb_dirty_map().spec_index(pcid);
    let same = old_cpu.current_prc == Some(next_prc_ptr);
    let flush = !same && (pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
        || (dirty is Some && (dirty->Some_0.prc_ptr != next_prc_ptr || dirty->Some_0.pt_ptr != target.pt_ptr)));
    let callee_node = callee.edp_linkedlist_node.addr();
    let needflush_before = pre.pcid_needflush.spec_index(cpu_id, pcid);
    let needflush_after = post.pcid_needflush.spec_index(cpu_id, pcid);
    let endpoint_before = pre.edp_mp.spec_index(edp_ptr);
    let endpoint_after = post.edp_mp.spec_index(edp_ptr);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, cpu_tlb: post.cpu_tlb,
        cpu_trap_frame: post.cpu_trap_frame, cpu_fp: post.cpu_fp, ..pre
    })
    &&& post.cpu_fp.view().view() == if callee.uses_fp { pre.cpu_fp.view().view().update(cpu_id as int, callee.fp_area.view()) } else if old_cpu.fp_on {
        pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state())
    } else { pre.cpu_fp.view().view() }
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().insert(cpu_id, post.cpu_trap_frame.view().view().spec_index(cpu_id))
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).addr() == pre.thrd_mp.spec_index(callee_thrd_ptr).view().trap_frame.addr()
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == pre.thrd_mp.spec_index(callee_thrd_ptr).view().trap_frame.view()->Some_0
    &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
    &&& (forall|c: CpuId| #![trigger pre.cpu_arr.spec_index(c)] #![trigger post.cpu_arr.spec_index(c)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_arr.spec_index(c) == pre.cpu_arr.spec_index(c))
    &&& cpu_after.is_init() == cpu_before.is_init()
    &&& cpu_after.view_rodata() == cpu_before.view_rodata()
    &&& cpu_after.view_ghost() == cpu_before.view_ghost()
    &&& cpu_after.view().kernel_call_perm() == cpu_before.view().kernel_call_perm()
    &&& cpu_after.being_killed() == cpu_before.being_killed()
    &&& cpu_after.killer_info() == cpu_before.killer_info()
    &&& cpu_after.locking_thread() == cpu_before.locking_thread()
    &&& new_cpu == if same { CpuView { current_thrd: Some(callee_thrd_ptr), fp_on: callee.uses_fp, ..old_cpu } } else {
        CpuView {
            state: CpuState::Running, current_prc: Some(next_prc_ptr),
            current_thrd: Some(callee_thrd_ptr), current_pt: Some(target.pt_ptr),
            current_cr3: target.cr3, current_pcid: pcid, prc_depth: target.depth,
            tlb_dirty_map: new_cpu.tlb_dirty_map, fp_on: callee.uses_fp, ..old_cpu
        }
    }
    &&& cpu_after.view().wf()
    &&& cpu_after.view().tlb_dirty_map() == if same { cpu_before.view().tlb_dirty_map() } else {
        cpu_before.view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { prc_ptr: next_prc_ptr, pt_ptr: target.pt_ptr }))
    }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_allc_cache_4k == before.view().temp_allc_cache_4k
        &&& after.view().temp_allc_cache_2m == before.view().temp_allc_cache_2m
        &&& after.view().temp_allc_cache_1g == before.view().temp_allc_cache_1g
        &&& after.view().edp_descriptors == before.view().edp_descriptors
        &&& (ptr != caller_thrd_ptr && ptr != callee_thrd_ptr ==> after == before)
        &&& (ptr == caller_thrd_ptr || ptr == callee_thrd_ptr ==> {
            &&& after.is_init() == before.is_init()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == before.view_ghost()
            &&& after.being_killed() == before.being_killed()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.view().inv()
        })
        &&& (ptr == caller_thrd_ptr ==> {
            &&& after.view() == (Thread {
                state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_thrd_ptr), trap_frame: after.view().trap_frame, fp_area: after.view().fp_area, ..before.view()
            })
            &&& after.view().trap_frame.is_some()
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
            &&& after.view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value())
        })
        &&& (ptr == callee_thrd_ptr ==> {
            &&& after.view() == (Thread {
                state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_thrd_ptr), call_depth: Ghost(pre.thrd_mp.spec_index(caller_thrd_ptr).view().call_depth.view() + 1),
                blocking_edp_ptr: None, blocking_edp_idx: None, edp_linkedlist_node: after.view().edp_linkedlist_node, last_cpu: cpu_id,
                trap_frame: after.view().trap_frame, ..before.view()
            })
            &&& after.view().edp_linkedlist_node.is_init()
            &&& after.view().edp_linkedlist_node.addr() == before.view().edp_linkedlist_node.addr()
            &&& after.view().trap_frame.is_none()
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
        })
    })
    &&& post.thrd_mp.spec_index(caller_thrd_ptr).view().fp_area.addr() == pre.thrd_mp.spec_index(caller_thrd_ptr).view().fp_area.addr()
    &&& pre.thrd_mp.spec_index(caller_thrd_ptr).view().uses_fp ==> {
        &&& post.thrd_mp.spec_index(caller_thrd_ptr).view().fp_area.valid()
        &&& post.thrd_mp.spec_index(caller_thrd_ptr).view().fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int)
    }
    &&& !pre.thrd_mp.spec_index(caller_thrd_ptr).view().uses_fp ==> post.thrd_mp.spec_index(caller_thrd_ptr).view().fp_area == pre.thrd_mp.spec_index(caller_thrd_ptr).view().fp_area
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& (forall|key: RwLockEndpointPtr| #![trigger pre.edp_mp.spec_index(key)] #![trigger post.edp_mp.spec_index(key)] pre.edp_mp.dom().contains(key) ==> {
        &&& post.edp_mp.view().spec_index(key).is_init() == pre.edp_mp.view().spec_index(key).is_init()
        &&& post.edp_mp.view().spec_index(key).addr() == pre.edp_mp.view().spec_index(key).addr()
        &&& (key != edp_ptr ==> post.edp_mp.spec_index(key) == pre.edp_mp.spec_index(key))
    })
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.view() == (Endpoint { queue: endpoint_after.view().queue, ..endpoint_before.view() })
    &&& endpoint_after.view().queue.ctn_depth == endpoint_before.view().queue.ctn_depth
    &&& endpoint_after.view().queue.lock_minor() == endpoint_before.view().queue.lock_minor()
    &&& endpoint_after.view().queue.view() == endpoint_before.view().queue.view().skip(1)
    &&& endpoint_after.view().queue.length as int == endpoint_before.view().queue.length as int - 1
    &&& endpoint_after.view().queue.map() == endpoint_before.view().queue.map().remove(callee_node)
    &&& endpoint_after.view().queue.dom() == endpoint_before.view().queue.dom().remove(callee_node)
    &&& needflush_after.view().index() == needflush_before.view().index()
    &&& needflush_after.is_init() == needflush_before.is_init()
    &&& needflush_after.view_rodata() == needflush_before.view_rodata()
    &&& needflush_after.view_ghost() == needflush_before.view_ghost()
    &&& needflush_after.being_killed() == needflush_before.being_killed()
    &&& needflush_after.locking_thread() == needflush_before.locking_thread()
    &&& needflush_after.view() == (PcidNeedFlush { needflush: same && needflush_before.view().needflush, ..needflush_before.view() })
    &&& (forall|c: CpuId, p: Pcid| #![trigger pre.pcid_needflush.spec_index(c, p)] #![trigger post.pcid_needflush.spec_index(c, p)]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
    &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu()
    &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == if same { pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() } else { (target.cr3, pcid) }
    &&& (forall|c: CpuId| #![trigger pre.cpu_hw_cr3_pcid.spec_index(c as int)] #![trigger post.cpu_hw_cr3_pcid.spec_index(c as int)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid.spec_index(c as int) == pre.cpu_hw_cr3_pcid.spec_index(c as int))
    &&& post.cpu_tlb.view() == if flush { pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))) } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flush { pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))) } else { pre.cpu_tlb.structure_caches() }
    &&& (forall|c: CpuId, p: Pcid| #![trigger pre.cpu_tlb.spec_index((c, p))] #![trigger post.cpu_tlb.spec_index((c, p))]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && !(flush && c == cpu_id && p == pcid) ==> post.cpu_tlb.spec_index((c, p)) == pre.cpu_tlb.spec_index((c, p)))
    &&& flush ==> single_tlb_subset_of_present_pagetable(post.cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pt_ptr))
    &&& flush ==> single_structure_cache_subset_of_present_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pt_ptr))
}

/// Dequeues the caller at the queue head, parks it waiting for the reply of the running callee, and records it as that callee's
/// caller, with a call depth one more than the caller's.
#[verifier::opaque]
pub(super) open spec fn ipc_accept_call_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, caller_thrd_ptr: RwLockThreadPtr) -> bool {
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr).view();
    let caller_node = caller.edp_linkedlist_node.addr();
    let endpoint_before = pre.edp_mp.spec_index(edp_ptr);
    let endpoint_after = post.edp_mp.spec_index(edp_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, ..pre })
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_allc_cache_4k == before.view().temp_allc_cache_4k
        &&& after.view().temp_allc_cache_2m == before.view().temp_allc_cache_2m
        &&& after.view().temp_allc_cache_1g == before.view().temp_allc_cache_1g
        &&& after.view().edp_descriptors == before.view().edp_descriptors
        &&& (ptr != caller_thrd_ptr && ptr != callee_thrd_ptr ==> after == before)
        &&& (ptr == caller_thrd_ptr || ptr == callee_thrd_ptr ==> {
            &&& after.is_init() == before.is_init()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == before.view_ghost()
            &&& after.being_killed() == before.being_killed()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.view().inv()
        })
        &&& (ptr == callee_thrd_ptr ==> after.view() == (Thread { caller: Some(caller_thrd_ptr), call_depth: Ghost(pre.thrd_mp.spec_index(caller_thrd_ptr).view().call_depth.view() + 1), ..before.view() }))
        &&& (ptr == caller_thrd_ptr ==> {
            &&& after.view() == (Thread {
                state: ThreadState::WAITING_REPLY { in_interrupt: caller.state->CALLING_in_interrupt }, callee: Some(callee_thrd_ptr), blocking_edp_ptr: None,
                blocking_edp_idx: None, edp_linkedlist_node: after.view().edp_linkedlist_node, ..before.view()
            })
            &&& after.view().edp_linkedlist_node.is_init()
            &&& after.view().edp_linkedlist_node.addr() == before.view().edp_linkedlist_node.addr()
        })
    })
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& (forall|key: RwLockEndpointPtr| #![trigger pre.edp_mp.spec_index(key)] #![trigger post.edp_mp.spec_index(key)] pre.edp_mp.dom().contains(key) ==> {
        &&& post.edp_mp.view().spec_index(key).is_init() == pre.edp_mp.view().spec_index(key).is_init()
        &&& post.edp_mp.view().spec_index(key).addr() == pre.edp_mp.view().spec_index(key).addr()
        &&& (key != edp_ptr ==> post.edp_mp.spec_index(key) == pre.edp_mp.spec_index(key))
    })
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.view() == (Endpoint { queue: endpoint_after.view().queue, ..endpoint_before.view() })
    &&& endpoint_after.view().queue.ctn_depth == endpoint_before.view().queue.ctn_depth
    &&& endpoint_after.view().queue.lock_minor() == endpoint_before.view().queue.lock_minor()
    &&& endpoint_after.view().queue.view() == endpoint_before.view().queue.view().skip(1)
    &&& endpoint_after.view().queue.length as int == endpoint_before.view().queue.length as int - 1
    &&& endpoint_after.view().queue.map() == endpoint_before.view().queue.map().remove(caller_node)
    &&& endpoint_after.view().queue.dom() == endpoint_before.view().queue.dom().remove(caller_node)
}

/// Resumes the recorded caller on `cpu_id` and parks the replying callee, without caller and with call depth 0, with the frame of the
/// cpu's trap-frame slot, which then holds the caller's frame, at the endpoint tail as a receive-call waiter; a caller of another
/// process also switches `cpu_id` to that process and updates the affected PCID publication and TLB state.
#[verifier::opaque]
pub(super) open spec fn ipc_reply_handoff_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, caller_thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let old_cpu = cpu_before.view().view();
    let new_cpu = cpu_after.view().view();
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr).view();
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr).view();
    let next_prc_ptr = caller.owning_prc;
    let target = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view();
    let pcid = target.pcid;
    let dirty = cpu_before.view().tlb_dirty_map().spec_index(pcid);
    let same = old_cpu.current_prc == Some(next_prc_ptr);
    let flush = !same && (pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
        || (dirty is Some && (dirty->Some_0.prc_ptr != next_prc_ptr || dirty->Some_0.pt_ptr != target.pt_ptr)));
    let callee_node = callee.edp_linkedlist_node.addr();
    let needflush_before = pre.pcid_needflush.spec_index(cpu_id, pcid);
    let needflush_after = post.pcid_needflush.spec_index(cpu_id, pcid);
    let endpoint_before = pre.edp_mp.spec_index(edp_ptr);
    let endpoint_after = post.edp_mp.spec_index(edp_ptr);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, cpu_tlb: post.cpu_tlb,
        cpu_trap_frame: post.cpu_trap_frame, cpu_fp: post.cpu_fp, ..pre
    })
    &&& post.cpu_fp.view().view() == if caller.uses_fp { pre.cpu_fp.view().view().update(cpu_id as int, caller.fp_area.view()) } else if old_cpu.fp_on {
        pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state())
    } else { pre.cpu_fp.view().view() }
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().insert(cpu_id, post.cpu_trap_frame.view().view().spec_index(cpu_id))
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).addr() == pre.thrd_mp.spec_index(caller_thrd_ptr).view().trap_frame.addr()
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == pre.thrd_mp.spec_index(caller_thrd_ptr).view().trap_frame.view()->Some_0
    &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
    &&& (forall|c: CpuId| #![trigger pre.cpu_arr.spec_index(c)] #![trigger post.cpu_arr.spec_index(c)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_arr.spec_index(c) == pre.cpu_arr.spec_index(c))
    &&& cpu_after.is_init() == cpu_before.is_init()
    &&& cpu_after.view_rodata() == cpu_before.view_rodata()
    &&& cpu_after.view_ghost() == cpu_before.view_ghost()
    &&& cpu_after.view().kernel_call_perm() == cpu_before.view().kernel_call_perm()
    &&& cpu_after.being_killed() == cpu_before.being_killed()
    &&& cpu_after.killer_info() == cpu_before.killer_info()
    &&& cpu_after.locking_thread() == cpu_before.locking_thread()
    &&& new_cpu == if same { CpuView { current_thrd: Some(caller_thrd_ptr), fp_on: caller.uses_fp, ..old_cpu } } else {
        CpuView {
            state: CpuState::Running, current_prc: Some(next_prc_ptr),
            current_thrd: Some(caller_thrd_ptr), current_pt: Some(target.pt_ptr),
            current_cr3: target.cr3, current_pcid: pcid, prc_depth: target.depth,
            tlb_dirty_map: new_cpu.tlb_dirty_map, fp_on: caller.uses_fp, ..old_cpu
        }
    }
    &&& cpu_after.view().wf()
    &&& cpu_after.view().tlb_dirty_map() == if same { cpu_before.view().tlb_dirty_map() } else {
        cpu_before.view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { prc_ptr: next_prc_ptr, pt_ptr: target.pt_ptr }))
    }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_allc_cache_4k == before.view().temp_allc_cache_4k
        &&& after.view().temp_allc_cache_2m == before.view().temp_allc_cache_2m
        &&& after.view().temp_allc_cache_1g == before.view().temp_allc_cache_1g
        &&& after.view().edp_descriptors == before.view().edp_descriptors
        &&& (ptr != caller_thrd_ptr && ptr != callee_thrd_ptr ==> after == before)
        &&& (ptr == caller_thrd_ptr || ptr == callee_thrd_ptr ==> {
            &&& after.is_init() == before.is_init()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == before.view_ghost()
            &&& after.being_killed() == before.being_killed()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.view().inv()
        })
        &&& (ptr == callee_thrd_ptr ==> {
            &&& after.view() == (Thread {
                state: ThreadState::RECEIVING_CALL, caller: None, call_depth: Ghost(0), blocking_edp_ptr: Some(edp_ptr), blocking_edp_idx: Some(edp_idx),
                ipc_payload: IpcPayload::Empty, trap_frame: after.view().trap_frame, edp_linkedlist_node: after.view().edp_linkedlist_node, fp_area: after.view().fp_area,
                ..before.view()
            })
            &&& after.view().fp_area.addr() == before.view().fp_area.addr()
            &&& before.view().uses_fp ==> after.view().fp_area.valid() && after.view().fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int)
            &&& !before.view().uses_fp ==> after.view().fp_area == before.view().fp_area
            &&& !after.view().edp_linkedlist_node.is_init()
            &&& after.view().edp_linkedlist_node.addr() == before.view().edp_linkedlist_node.addr()
            &&& after.view().trap_frame.is_some()
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
            &&& after.view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value())
        })
        &&& (ptr == caller_thrd_ptr ==> {
            &&& after.view() == (Thread { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, trap_frame: after.view().trap_frame, ..before.view() })
            &&& after.view().trap_frame.is_none()
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
        })
    })
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& (forall|key: RwLockEndpointPtr| #![trigger pre.edp_mp.spec_index(key)] #![trigger post.edp_mp.spec_index(key)] pre.edp_mp.dom().contains(key) ==> {
        &&& post.edp_mp.view().spec_index(key).is_init() == pre.edp_mp.view().spec_index(key).is_init()
        &&& post.edp_mp.view().spec_index(key).addr() == pre.edp_mp.view().spec_index(key).addr()
        &&& (key != edp_ptr ==> post.edp_mp.spec_index(key) == pre.edp_mp.spec_index(key))
    })
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.view() == (Endpoint { queue: endpoint_after.view().queue, queue_state: endpoint_after.view().queue_state, ..endpoint_before.view() })
    &&& endpoint_after.view().queue.wf()
    &&& endpoint_after.view().queue.ctn_depth == endpoint_before.view().queue.ctn_depth
    &&& endpoint_after.view().queue.lock_minor() == endpoint_before.view().queue.lock_minor()
    &&& endpoint_after.view().queue.view() == endpoint_before.view().queue.view().push(callee_thrd_ptr)
    &&& endpoint_after.view().queue.length as int == endpoint_before.view().queue.length as int + 1
    &&& endpoint_after.view().queue.map() == endpoint_before.view().queue.map().insert(callee_node, callee_thrd_ptr)
    &&& endpoint_after.view().queue.dom() == endpoint_before.view().queue.dom().insert(callee_node)
    &&& endpoint_after.view().queue_state == if endpoint_before.view().queue.length == 0 { EndpointState::RECEIVE } else { endpoint_before.view().queue_state }
    &&& needflush_after.view().index() == needflush_before.view().index()
    &&& needflush_after.is_init() == needflush_before.is_init()
    &&& needflush_after.view_rodata() == needflush_before.view_rodata()
    &&& needflush_after.view_ghost() == needflush_before.view_ghost()
    &&& needflush_after.being_killed() == needflush_before.being_killed()
    &&& needflush_after.locking_thread() == needflush_before.locking_thread()
    &&& needflush_after.view() == (PcidNeedFlush { needflush: same && needflush_before.view().needflush, ..needflush_before.view() })
    &&& (forall|c: CpuId, p: Pcid| #![trigger pre.pcid_needflush.spec_index(c, p)] #![trigger post.pcid_needflush.spec_index(c, p)]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
    &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu()
    &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == if same { pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() } else { (target.cr3, pcid) }
    &&& (forall|c: CpuId| #![trigger pre.cpu_hw_cr3_pcid.spec_index(c as int)] #![trigger post.cpu_hw_cr3_pcid.spec_index(c as int)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid.spec_index(c as int) == pre.cpu_hw_cr3_pcid.spec_index(c as int))
    &&& post.cpu_tlb.view() == if flush { pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))) } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flush { pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))) } else { pre.cpu_tlb.structure_caches() }
    &&& (forall|c: CpuId, p: Pcid| #![trigger pre.cpu_tlb.spec_index((c, p))] #![trigger post.cpu_tlb.spec_index((c, p))]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && !(flush && c == cpu_id && p == pcid) ==> post.cpu_tlb.spec_index((c, p)) == pre.cpu_tlb.spec_index((c, p)))
    &&& flush ==> single_tlb_subset_of_present_pagetable(post.cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pt_ptr))
    &&& flush ==> single_structure_cache_subset_of_present_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pt_ptr))
}

/// The result and the complete trace of `syscall_call`, given the PCID flushes that the entry state decides
/// (`flushed_default_pcid`, `flushed_pcid`).
pub open spec fn call_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    &&& ipc_call_syscall_trace(trace, pre, post,
        cpu_id, edp_idx, false, payload, flushed_default_pcid, flushed_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt: false }, true)
    &&& ret is CpuIdle || ret is Success || ret is SuccessUsize || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers
}

/// What `syscall_call` ensures: `call_syscall_spec` on the projected states with the PCID flushes that the entry state decides;
/// unless it returns `CpuIdle`, the cpu is Running at return.
pub open spec fn call_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    let flushed_pcid = context_switch_flushed_pcid(*pre, cpu_id, ipc_queue_head(*pre, cpu_id, edp_idx));
    &&& call_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, payload, flushed_default_pcid, flushed_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}

/// The result and the complete trace of `syscall_receive_call`, given the default-PCID flush that the entry state decides.
pub open spec fn receive_call_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_receive_call_syscall_trace(trace, pre, post,
        cpu_id, edp_idx, flushed_default_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, true)
    &&& ret is CpuIdle || ret is Success || ret is SuccessUsize || ret is SuccessThreeUsize || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase || ret is ErrorInvalidEndpoint
        || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers
}

/// What `syscall_receive_call` ensures: `receive_call_syscall_spec` on the projected states with the default-PCID flush that the
/// entry state decides; unless it returns `CpuIdle`, the cpu is Running at return.
pub open spec fn receive_call_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& receive_call_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, flushed_default_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}

/// The result and the complete trace of `syscall_reply_and_receive`, given the PCID flush that the entry state decides.
pub open spec fn reply_and_receive_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    &&& ipc_reply_and_receive_syscall_trace(trace, pre, post,
        cpu_id, edp_idx, payload, flushed_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_reply_and_receive_entry_result(pre, cpu_id, edp_idx)
    &&& ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase
        || ret is ErrorInvalidEndpoint || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled
}

/// What `syscall_reply_and_receive` ensures: `reply_and_receive_syscall_spec` on the projected states with the PCID flush that
/// the entry state decides; unless it returns `CpuIdle`, the cpu is Running at return.
pub open spec fn reply_and_receive_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_pcid = context_switch_flushed_pcid(*pre, cpu_id, ipc_recorded_caller(*pre, cpu_id));
    &&& reply_and_receive_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, payload, flushed_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
}
