use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;

verus! {
/// The queue head of the endpoint at `edp_idx` of the thread running on `cpu_id`.
pub open spec fn ipc_queue_head(pre: KernelK, cpu_id: CpuId, edp_idx: EndpointIdx) -> RwLockThreadPtr {
    let thread = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view();
    pre.ep_mp.spec_index(thread.endpoint_descriptors.view().spec_index(edp_idx as int)->Some_0).view().queue.view().spec_index(0)
}

/// The recorded caller of the thread running on `cpu_id`.
pub open spec fn ipc_recorded_caller(pre: KernelK, cpu_id: CpuId) -> RwLockThreadPtr {
    pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().caller->Some_0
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
    let thread = pre.thread_map.spec_index(pre.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
    ipc_call_result(pre.thread_map.spec_index(pre.endpoint_map.spec_index(thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0).queue.spec_index(0)).ipc_payload)
}

/// The rejection of a reply_and_receive decided from the state at entry: a cpu no longer Running or marked by a killer, a killed
/// running thread, no recorded caller, a missing descriptor, a queue of waiting senders or callers, or a killed recorded caller.
#[verifier::opaque]
pub open spec fn ipc_reply_and_receive_entry_result(pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> Option<RetValueType> {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
    let endpoint = pre.endpoint_map.spec_index(thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0);
    if !(cpu.state is Running) || cpu.killed { Some(RetValueType::CpuIdle) }
    else if thread.killed { Some(RetValueType::ErrorThreadKilled) }
    else if thread.caller is None { Some(RetValueType::ErrorReplyOutOfPhase) }
    else if thread.endpoint_descriptors.spec_index(edp_idx as int) is None { Some(RetValueType::ErrorInvalidEndpoint) }
    else if endpoint.queue.len() != 0 && endpoint.queue_state is SEND { Some(RetValueType::ErrorIpcSameDirection) }
    else if pre.thread_map.spec_index(thread.caller->Some_0).killed { Some(RetValueType::ErrorIpcPeerKilled) }
    else { None }
}

/// The unlocked queue head of the endpoint at `edp_idx` is a receive-call waiter of the caller's
/// container, so the caller hands it the CPU.
#[verifier::opaque]
pub open spec fn ipc_call_handoff_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let caller_thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let edp_ptr = caller_thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    let callee_thread = old_u.thread_map.spec_index(endpoint.queue.spec_index(0));
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& caller_thread.callee is None
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue_state is RECEIVE
    &&& old_u.thread_map.dom().contains(endpoint.queue.spec_index(0))
    &&& callee_thread.lock_state is Unlocked
    &&& !callee_thread.killed
    &&& callee_thread.state is RECEIVING_CALL
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& callee_thread.blocking_endpoint_ptr == Some(edp_ptr)
    &&& callee_thread.owning_container == caller_thread.owning_container
    &&& old_u.process_map.dom().contains(callee_thread.owning_proc)
}

/// User-visible call handoff: the queue head records the caller and runs on the caller's CPU, and the caller
/// parks the frame of the cpu's trap-frame slot and waits for the reply.
#[verifier::opaque]
pub open spec fn ipc_call_handoff_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, flushed_pcid: Option<Pcid>) -> bool {
    let caller_thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let edp_ptr = old_u.thread_map.spec_index(caller_thrd_ptr).endpoint_descriptors.spec_index(edp_idx as int)->Some_0;
    kernel_u_ipc_call_handoff_changed(old_u, new_u, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, old_u.endpoint_map.spec_index(edp_ptr).queue.spec_index(0), in_interrupt, flushed_pcid)
}

/// The running receive-call thread holds no caller and the unlocked queue head of the endpoint at
/// `edp_idx` is a caller of its container, so it accepts the call.
#[verifier::opaque]
pub open spec fn ipc_accept_call_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    let edp_ptr = callee_thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    let caller_thread = old_u.thread_map.spec_index(endpoint.queue.spec_index(0));
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& callee_thread.caller is None
    &&& callee_thread.callee is None
    &&& endpoint.queue.len() > 0
    &&& endpoint.queue_state is SEND
    &&& old_u.thread_map.dom().contains(endpoint.queue.spec_index(0))
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.killed
    &&& caller_thread.state is CALLING
    &&& caller_thread.callee is None
    &&& caller_thread.blocking_endpoint_ptr == Some(edp_ptr)
    &&& caller_thread.owning_container == callee_thread.owning_container
}

/// User-visible call acceptance: the queue head leaves the queue and waits for the reply, and the running
/// thread records it as its caller.
#[verifier::opaque]
pub open spec fn ipc_accept_call_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let callee_thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let edp_ptr = old_u.thread_map.spec_index(callee_thrd_ptr).endpoint_descriptors.spec_index(edp_idx as int)->Some_0;
    kernel_u_ipc_accept_call_changed(old_u, new_u, cpu_id, callee_thrd_ptr, edp_ptr, edp_idx, old_u.endpoint_map.spec_index(edp_ptr).queue.spec_index(0))
}

/// The running thread records an unlocked live caller of its container that waits for its reply, and the
/// endpoint at `edp_idx` is empty or waits in the receive direction.
#[verifier::opaque]
pub open spec fn ipc_reply_handoff_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thread->Some_0;
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let edp_ptr = callee_thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0;
    let endpoint = old_u.endpoint_map.spec_index(edp_ptr);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& callee_thread.caller is Some
    &&& callee_thread.callee is None
    &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.killed
    &&& caller_thread.state is WAITING_REPLY
    &&& caller_thread.callee == Some(callee_thrd_ptr)
    &&& caller_thread.owning_container == callee_thread.owning_container
    &&& old_u.process_map.dom().contains(caller_thread.owning_proc)
}

/// User-visible reply handoff: the recorded caller resumes on the CPU, and the running thread parks the frame of the cpu's
/// trap-frame slot and waits for the next call on the endpoint at `edp_idx`.
#[verifier::opaque]
pub open spec fn ipc_reply_handoff_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_pcid: Option<Pcid>) -> bool {
    let callee_thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    kernel_u_ipc_reply_handoff_changed(old_u, new_u, cpu_id, callee_thrd_ptr, callee_thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0, edp_idx, callee_thread.caller->Some_0, flushed_pcid)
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

/// The running thread records the unlocked dangling thread of a killed caller that waits for its reply, and the endpoint at
/// `edp_idx` is empty or waits in the receive direction.
#[verifier::opaque]
pub open spec fn ipc_reply_and_receive_take_over_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thread->Some_0;
    let callee_thread = old_u.thread_map.spec_index(callee_thrd_ptr);
    let endpoint = old_u.endpoint_map.spec_index(callee_thread.endpoint_descriptors.spec_index(edp_idx as int)->Some_0);
    let caller_thrd_ptr = callee_thread.caller->Some_0;
    let caller_thread = old_u.thread_map.spec_index(caller_thrd_ptr);
    &&& ipc_endpoint_at_entry(old_u, cpu_id, edp_idx)
    &&& callee_thread.caller is Some
    &&& callee_thread.callee is None
    &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& old_u.thread_map.dom().contains(caller_thrd_ptr)
    &&& caller_thread.lock_state is Unlocked
    &&& !caller_thread.killed
    &&& caller_thread.state is DANGLING
    &&& caller_thread.callee == Some(callee_thrd_ptr)
}

/// Taking over the dangling thread write-locks the cpu, the running thread, and the dangling thread, drops the running thread's caller and
/// records the reply to the dangling thread in its progress, and leaves the dangling thread a killed thread without a callee.
#[verifier::opaque]
pub open spec fn ipc_reply_dangling_caller_take_over_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thread->Some_0;
    let dangling_thrd_ptr = old_u.thread_map.spec_index(callee_thrd_ptr).caller->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        thread_map: old_u.thread_map.insert(callee_thrd_ptr, ThreadU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, caller: None, syscall_progress: Some(SyscallProgress::ReplyDangling { caller: dangling_thrd_ptr }), ..old_u.thread_map.spec_index(callee_thrd_ptr)
        })
            .insert(dangling_thrd_ptr, ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thread_map.spec_index(dangling_thrd_ptr) }),
        ..old_u
    })
}

/// The cpu and its running thread, which records a reply to a dangling thread, stay write-held between the steps of that reply.
#[verifier::opaque]
pub open spec fn ipc_reply_dangling_caller_release_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.state is Running
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is ReplyDangling
}

/// Releasing the cpu and the running thread and clearing its progress after the dangling thread is reclaimed.
#[verifier::opaque]
pub open spec fn ipc_reply_dangling_caller_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let callee_thrd_ptr = cpu.current_thread->Some_0;
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        thread_map: old_u.thread_map.insert(callee_thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..old_u.thread_map.spec_index(callee_thrd_ptr) }),
        ..old_u
    })
}

/// A reply_and_receive is one reply handoff step, which returns the reply result for the recorded caller; a reply to the dangling thread of
/// a killed caller takes the dangling thread over, reclaims it and the killed callers it takes over one step per change within the running
/// thread's container, and releases the cpu and the running thread; a rejection stutters.
#[verifier::opaque]
pub open spec fn ipc_reply_and_receive_syscall_trace(
    trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload,
    flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    if ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread {
        let callee_thread = pre.thread_map.spec_index(pre.cpu_array.spec_index(cpu_id as int).current_thread->Some_0);
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& ret == ipc_reply_result(pre.thread_map.spec_index(callee_thread.caller->Some_0).state, payload)
        &&& ipc_reply_handoff_step_pre(pre, cpu_id, edp_idx)
        &&& ipc_reply_handoff_step(pre, post, cpu_id, edp_idx, flushed_pcid)
    } else if ret is ErrorIpcCallerKilled {
        let last = trace.len() - 1;
        // take over + at least one reclaim step + release
        &&& trace.len() >= 3
        &&& trace.spec_index(0).old_u == pre
        &&& ipc_reply_and_receive_take_over_step_pre(pre, cpu_id, edp_idx)
        &&& ipc_reply_dangling_caller_take_over_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < last
            ==> ipc_reply_dangling_caller_release_step_pre(trace.spec_index(j).old_u, cpu_id)
                && killed_thread_reclaim_within_container(trace.spec_index(j).old_u, trace.spec_index(j).new_u, cpu_id, trace.spec_index(j).old_u.thread_map.spec_index(trace.spec_index(j).old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).owning_container)
        &&& ipc_reply_dangling_caller_release_step_pre(trace.spec_index(last).old_u, cpu_id)
        &&& trace.spec_index(last).new_u == post
        &&& ipc_reply_dangling_caller_release_step(trace.spec_index(last).old_u, post, cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// Dequeues the receive-call callee, runs it on `cpu_id`, records the caller on it, and parks the caller waiting for
/// the reply with the frame of the cpu's trap-frame slot, which then holds the callee's frame; a callee of another process also switches `cpu_id` to that process and updates the
/// affected PCID publication and TLB state.
#[verifier::opaque]
pub(super) open spec fn ipc_call_handoff_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, callee_thrd_ptr: RwLockThreadPtr, in_interrupt: bool) -> bool {
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let old_cpu = cpu_before.view().view();
    let new_cpu = cpu_after.view().view();
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr).view();
    let next_prc_ptr = callee.owning_proc;
    let target = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view();
    let pcid = target.pcid;
    let dirty = cpu_before.view().tlb_dirty_map().spec_index(pcid);
    let same = old_cpu.current_process == Some(next_prc_ptr);
    let flush = !same && (pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
        || (dirty is Some && (dirty->Some_0.process_ptr != next_prc_ptr || dirty->Some_0.pagetable_ptr != target.pagetable)));
    let callee_node = callee.endpoint_linkedlist_node.addr();
    let needflush_before = pre.pcid_needflush.spec_index(cpu_id, pcid);
    let needflush_after = post.pcid_needflush.spec_index(cpu_id, pcid);
    let endpoint_before = pre.ep_mp.spec_index(edp_ptr);
    let endpoint_after = post.ep_mp.spec_index(edp_ptr);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, cpu_tlb: post.cpu_tlb,
        cpu_trap_frame: post.cpu_trap_frame, ..pre
    })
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
    &&& new_cpu == if same { CpuView { current_thread: Some(callee_thrd_ptr), ..old_cpu } } else {
        CpuView {
            state: CpuState::Running, current_process: Some(next_prc_ptr),
            current_thread: Some(callee_thrd_ptr), current_pagetable: Some(target.pagetable),
            current_cr3: target.cr3, current_pcid: pcid, process_depth: target.depth,
            tlb_dirty_bitmap: new_cpu.tlb_dirty_bitmap, ..old_cpu
        }
    }
    &&& cpu_after.view().wf()
    &&& cpu_after.view().tlb_dirty_map() == if same { cpu_before.view().tlb_dirty_map() } else {
        cpu_before.view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { process_ptr: next_prc_ptr, pagetable_ptr: target.pagetable }))
    }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_alloc_cache_4k == before.view().temp_alloc_cache_4k
        &&& after.view().temp_alloc_cache_2m == before.view().temp_alloc_cache_2m
        &&& after.view().temp_alloc_cache_1g == before.view().temp_alloc_cache_1g
        &&& after.view().endpoint_descriptors == before.view().endpoint_descriptors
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
            &&& after.view() == (Thread { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_thrd_ptr), trap_frame: after.view().trap_frame, ..before.view() })
            &&& after.view().trap_frame.is_some()
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
            &&& after.view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value())
        })
        &&& (ptr == callee_thrd_ptr ==> {
            &&& after.view() == (Thread {
                state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_thrd_ptr), call_depth: Ghost(pre.thrd_mp.spec_index(caller_thrd_ptr).view().call_depth.view() + 1),
                blocking_endpoint_ptr: None, blocking_endpoint_index: None, endpoint_linkedlist_node: after.view().endpoint_linkedlist_node, last_cpu: cpu_id,
                trap_frame: after.view().trap_frame, ..before.view()
            })
            &&& after.view().endpoint_linkedlist_node.is_init()
            &&& after.view().endpoint_linkedlist_node.addr() == before.view().endpoint_linkedlist_node.addr()
            &&& after.view().trap_frame.is_none()
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
        })
    })
    &&& post.ep_mp.dom() == pre.ep_mp.dom()
    &&& (forall|key: RwLockEndpointPtr| #![trigger pre.ep_mp.spec_index(key)] #![trigger post.ep_mp.spec_index(key)] pre.ep_mp.dom().contains(key) ==> {
        &&& post.ep_mp.view().spec_index(key).is_init() == pre.ep_mp.view().spec_index(key).is_init()
        &&& post.ep_mp.view().spec_index(key).addr() == pre.ep_mp.view().spec_index(key).addr()
        &&& (key != edp_ptr ==> post.ep_mp.spec_index(key) == pre.ep_mp.spec_index(key))
    })
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.view() == (Endpoint { queue: endpoint_after.view().queue, ..endpoint_before.view() })
    &&& endpoint_after.view().queue.container_depth == endpoint_before.view().queue.container_depth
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
    &&& flush ==> single_tlb_subset_of_present_pagetable(post.cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pagetable))
    &&& flush ==> single_structure_cache_subset_of_present_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pagetable))
}

/// Dequeues the caller at the queue head, parks it waiting for the reply of the running callee, and records
/// it as that callee's caller.
#[verifier::opaque]
pub(super) open spec fn ipc_accept_call_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, caller_thrd_ptr: RwLockThreadPtr) -> bool {
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr).view();
    let caller_node = caller.endpoint_linkedlist_node.addr();
    let endpoint_before = pre.ep_mp.spec_index(edp_ptr);
    let endpoint_after = post.ep_mp.spec_index(edp_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, ..pre })
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_alloc_cache_4k == before.view().temp_alloc_cache_4k
        &&& after.view().temp_alloc_cache_2m == before.view().temp_alloc_cache_2m
        &&& after.view().temp_alloc_cache_1g == before.view().temp_alloc_cache_1g
        &&& after.view().endpoint_descriptors == before.view().endpoint_descriptors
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
                state: ThreadState::WAITING_REPLY { in_interrupt: caller.state->CALLING_in_interrupt }, callee: Some(callee_thrd_ptr), blocking_endpoint_ptr: None,
                blocking_endpoint_index: None, endpoint_linkedlist_node: after.view().endpoint_linkedlist_node, ..before.view()
            })
            &&& after.view().endpoint_linkedlist_node.is_init()
            &&& after.view().endpoint_linkedlist_node.addr() == before.view().endpoint_linkedlist_node.addr()
        })
    })
    &&& post.ep_mp.dom() == pre.ep_mp.dom()
    &&& (forall|key: RwLockEndpointPtr| #![trigger pre.ep_mp.spec_index(key)] #![trigger post.ep_mp.spec_index(key)] pre.ep_mp.dom().contains(key) ==> {
        &&& post.ep_mp.view().spec_index(key).is_init() == pre.ep_mp.view().spec_index(key).is_init()
        &&& post.ep_mp.view().spec_index(key).addr() == pre.ep_mp.view().spec_index(key).addr()
        &&& (key != edp_ptr ==> post.ep_mp.spec_index(key) == pre.ep_mp.spec_index(key))
    })
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.view() == (Endpoint { queue: endpoint_after.view().queue, ..endpoint_before.view() })
    &&& endpoint_after.view().queue.container_depth == endpoint_before.view().queue.container_depth
    &&& endpoint_after.view().queue.lock_minor() == endpoint_before.view().queue.lock_minor()
    &&& endpoint_after.view().queue.view() == endpoint_before.view().queue.view().skip(1)
    &&& endpoint_after.view().queue.length as int == endpoint_before.view().queue.length as int - 1
    &&& endpoint_after.view().queue.map() == endpoint_before.view().queue.map().remove(caller_node)
    &&& endpoint_after.view().queue.dom() == endpoint_before.view().queue.dom().remove(caller_node)
}

/// Resumes the recorded caller on `cpu_id` and parks the replying callee with the frame of the cpu's trap-frame slot, which then holds the caller's frame, at the endpoint tail as a
/// receive-call waiter; a caller of another process also switches `cpu_id` to that process and updates the affected
/// PCID publication and TLB state.
#[verifier::opaque]
pub(super) open spec fn ipc_reply_handoff_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, caller_thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let old_cpu = cpu_before.view().view();
    let new_cpu = cpu_after.view().view();
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr).view();
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr).view();
    let next_prc_ptr = caller.owning_proc;
    let target = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view();
    let pcid = target.pcid;
    let dirty = cpu_before.view().tlb_dirty_map().spec_index(pcid);
    let same = old_cpu.current_process == Some(next_prc_ptr);
    let flush = !same && (pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
        || (dirty is Some && (dirty->Some_0.process_ptr != next_prc_ptr || dirty->Some_0.pagetable_ptr != target.pagetable)));
    let callee_node = callee.endpoint_linkedlist_node.addr();
    let needflush_before = pre.pcid_needflush.spec_index(cpu_id, pcid);
    let needflush_after = post.pcid_needflush.spec_index(cpu_id, pcid);
    let endpoint_before = pre.ep_mp.spec_index(edp_ptr);
    let endpoint_after = post.ep_mp.spec_index(edp_ptr);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, cpu_tlb: post.cpu_tlb,
        cpu_trap_frame: post.cpu_trap_frame, ..pre
    })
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
    &&& new_cpu == if same { CpuView { current_thread: Some(caller_thrd_ptr), ..old_cpu } } else {
        CpuView {
            state: CpuState::Running, current_process: Some(next_prc_ptr),
            current_thread: Some(caller_thrd_ptr), current_pagetable: Some(target.pagetable),
            current_cr3: target.cr3, current_pcid: pcid, process_depth: target.depth,
            tlb_dirty_bitmap: new_cpu.tlb_dirty_bitmap, ..old_cpu
        }
    }
    &&& cpu_after.view().wf()
    &&& cpu_after.view().tlb_dirty_map() == if same { cpu_before.view().tlb_dirty_map() } else {
        cpu_before.view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { process_ptr: next_prc_ptr, pagetable_ptr: target.pagetable }))
    }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_alloc_cache_4k == before.view().temp_alloc_cache_4k
        &&& after.view().temp_alloc_cache_2m == before.view().temp_alloc_cache_2m
        &&& after.view().temp_alloc_cache_1g == before.view().temp_alloc_cache_1g
        &&& after.view().endpoint_descriptors == before.view().endpoint_descriptors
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
                state: ThreadState::RECEIVING_CALL, caller: None, blocking_endpoint_ptr: Some(edp_ptr), blocking_endpoint_index: Some(edp_idx),
                ipc_payload: IpcPayload::Empty, trap_frame: after.view().trap_frame, endpoint_linkedlist_node: after.view().endpoint_linkedlist_node, ..before.view()
            })
            &&& !after.view().endpoint_linkedlist_node.is_init()
            &&& after.view().endpoint_linkedlist_node.addr() == before.view().endpoint_linkedlist_node.addr()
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
    &&& post.ep_mp.dom() == pre.ep_mp.dom()
    &&& (forall|key: RwLockEndpointPtr| #![trigger pre.ep_mp.spec_index(key)] #![trigger post.ep_mp.spec_index(key)] pre.ep_mp.dom().contains(key) ==> {
        &&& post.ep_mp.view().spec_index(key).is_init() == pre.ep_mp.view().spec_index(key).is_init()
        &&& post.ep_mp.view().spec_index(key).addr() == pre.ep_mp.view().spec_index(key).addr()
        &&& (key != edp_ptr ==> post.ep_mp.spec_index(key) == pre.ep_mp.spec_index(key))
    })
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.view() == (Endpoint { queue: endpoint_after.view().queue, queue_state: endpoint_after.view().queue_state, ..endpoint_before.view() })
    &&& endpoint_after.view().queue.wf()
    &&& endpoint_after.view().queue.container_depth == endpoint_before.view().queue.container_depth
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
    &&& flush ==> single_tlb_subset_of_present_pagetable(post.cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pagetable))
    &&& flush ==> single_structure_cache_subset_of_present_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pagetable))
}

/// The user-visible result and full trace, with the flush decisions supplied where needed.
pub open spec fn call_syscall_spec(pre_u: KernelU, post_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    &&& ipc_call_syscall_trace(trace, pre_u, post_u,
        cpu_id, edp_idx, false, payload, flushed_default_pcid, flushed_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre_u, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt: false }, true)
    &&& ret is CpuIdle || ret is Success || ret is SuccessUsize || ret is ErrorThreadKilled || ret is ErrorInvalidEndpoint || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers
}

/// The trace and result together with the physical state facts at the syscall boundary.
pub open spec fn call_syscall_post(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    let flushed_pcid = context_switch_flushed_pcid(*pre, cpu_id, ipc_queue_head(*pre, cpu_id, edp_idx));
    &&& call_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, payload, flushed_default_pcid, flushed_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}

/// The user-visible result and full trace, with the flush decisions supplied where needed.
pub open spec fn receive_call_syscall_spec(pre_u: KernelU, post_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    flushed_default_pcid: bool, ret: RetValueType,
) -> bool {
    &&& ipc_receive_call_syscall_trace(trace, pre_u, post_u,
        cpu_id, edp_idx, flushed_default_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_entry_result(pre_u, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, true)
    &&& ret is CpuIdle || ret is Success || ret is SuccessUsize || ret is SuccessThreeUsize || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase || ret is ErrorInvalidEndpoint
        || ret is ErrorIpcPeerKilled || ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers
}

/// The trace and result together with the physical state facts at the syscall boundary.
pub open spec fn receive_call_syscall_post(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_default_pcid = ipc_block_flushed_default_pcid(*pre, cpu_id);
    &&& receive_call_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, flushed_default_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}

/// The user-visible result and full trace, with the flush decisions supplied where needed.
pub open spec fn reply_and_receive_syscall_spec(pre_u: KernelU, post_u: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, flushed_pcid: Option<Pcid>, ret: RetValueType,
) -> bool {
    &&& ipc_reply_and_receive_syscall_trace(trace, pre_u, post_u,
        cpu_id, edp_idx, payload, flushed_pcid, ret)
    &&& ipc_entry_result_of_ret(ret) == ipc_reply_and_receive_entry_result(pre_u, cpu_id, edp_idx)
    &&& ret is Success || ret is SuccessUsize || ret is ResumeUnchanged || ret is EndThread || ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorReplyOutOfPhase
        || ret is ErrorInvalidEndpoint || ret is ErrorIpcSameDirection || ret is ErrorIpcPeerKilled || ret is ErrorIpcCallerKilled
}

/// The trace and result together with the physical state facts at the syscall boundary.
pub open spec fn reply_and_receive_syscall_post(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx,
    payload: IpcPayload, ret: RetValueType,
) -> bool {
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let flushed_pcid = context_switch_flushed_pcid(*pre, cpu_id, ipc_recorded_caller(*pre, cpu_id));
    &&& reply_and_receive_syscall_spec(pre_u, post_u, trace, cpu_id, edp_idx, payload, flushed_pcid, ret)
    &&& !(ret is CpuIdle) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
}
}
