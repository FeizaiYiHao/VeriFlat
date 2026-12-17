use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_call_spec::*;

verus! {
/// The reply rejection on the user projection of `krnl` is `ret` when `ret` follows the same checks on `krnl`.
pub(super) proof fn ipc_reply_and_receive_entry_result_from_k(krnl: &KernelK, cpu_id: CpuId, edp_idx: EndpointIdx, ret: Option<RetValueType>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(cpu.view().view().current_thrd->Some_0);
            let edp_ptr = thread.view().edp_descriptors.view()[edp_idx as int];
            let endpoint = krnl.edp_mp.spec_index(edp_ptr->Some_0).view();
            let caller = krnl.thrd_mp.spec_index(thread.view().caller->Some_0);
            if !(cpu.view().view().state is Running) || cpu.being_killed() { ret == Some(RetValueType::CpuIdle) }
            else if !krnl.thrd_mp.dom().contains(cpu.view().view().current_thrd->Some_0) { false }
            else if thread.being_killed() { ret == Some(RetValueType::ErrorThreadKilled) }
            else if thread.view().caller is None { ret == Some(RetValueType::ErrorReplyOutOfPhase) }
            else if edp_ptr is None { ret == Some(RetValueType::ErrorInvalidEndpoint) }
            else if !caller.being_killed() && caller.view().state is DANGLING { ret is None }
            else if !krnl.edp_mp.dom().contains(edp_ptr->Some_0) { false }
            else if endpoint.queue.view().len() != 0 && endpoint.queue_state is SEND { ret == Some(RetValueType::ErrorIpcSameDirection) }
            else { ret == if caller.being_killed() { Some(RetValueType::ErrorIpcPeerKilled) } else { None } }
        }),
    ensures ipc_reply_and_receive_entry_result(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx) == ret,
{
    reveal(ipc_reply_and_receive_entry_result); kernel_cpu_projection_at(krnl, cpu_id);
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0;
    let edp_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[edp_idx as int];
    if krnl.thrd_mp.dom().contains(thrd_ptr) {
        kernel_thread_projection_at(krnl, thrd_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr);
        if krnl.thrd_mp.spec_index(thrd_ptr).view().caller is Some { kernel_thread_projection_at(krnl, krnl.thrd_mp.spec_index(thrd_ptr).view().caller->Some_0); }
    }
    if edp_ptr is Some && krnl.edp_mp.dom().contains(edp_ptr->Some_0) { kernel_endpoint_projection_at(krnl, edp_ptr->Some_0); }
}

/// The accepted call's result on the user projection of `krnl` is `ret` when `ret` is the call result of the queue head `caller_ptr` on `krnl`.
pub(super) proof fn ipc_accept_call_result_from_k(
    krnl: &KernelK, cpu_id: CpuId, edp_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, caller_ptr: RwLockThreadPtr, ret: RetValueType,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.thrd_mp.dom().contains(callee_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.edp_mp.dom().contains(edp_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(callee_ptr),
        krnl.thrd_mp.spec_index(callee_ptr).view().edp_descriptors.view()[edp_idx as int] == Some(edp_ptr),
        krnl.edp_mp.spec_index(edp_ptr).view().queue.view()[0] == caller_ptr,
        ret == ipc_call_result(krnl.thrd_mp.spec_index(caller_ptr).view().ipc_payload),
    ensures ipc_accept_call_result(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx) == ret,
{ kernel_cpu_projection_at(krnl, cpu_id); kernel_thread_projection_at(krnl, callee_ptr); kernel_thread_projection_at(krnl, caller_ptr); kernel_endpoint_queue_projection_at(krnl, edp_ptr); }

/// The cpu, the running callee with a descriptor at `edp_idx`, and its dangling caller on `krnl`, each unlocked or write-locked by
/// `cpu_id`, give the pre of a reply_and_receive that finds the caller dangling.
pub(super) proof fn ipc_reply_and_receive_take_over_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, edp_idx: EndpointIdx, prc_ptr: RwLockProcessPtr, callee_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, held: bool,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(callee_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != callee_ptr,
        if held {
            &&& krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
            &&& krnl.cpu_op.view().view()[cpu_id as int] is InStep
            &&& krnl.thrd_mp.spec_index(callee_ptr).wlocked_by_thread(cpu_id)
            &&& krnl.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id)
        } else {
            &&& krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
            &&& krnl.thrd_mp.spec_index(callee_ptr).locking_thread() is None
            &&& krnl.thrd_mp.spec_index(caller_ptr).locking_thread() is None
        },
        !krnl.cpu_arr.spec_index(cpu_id).value.being_killed(),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(callee_ptr)
        }),
        ({
            let callee = krnl.thrd_mp.spec_index(callee_ptr);
            &&& !callee.being_killed()
            &&& callee.view().state == (ThreadState::RUNNING { cpu_id })
            &&& callee.view().owning_prc == prc_ptr
            &&& krnl.ctn_mp.dom().contains(callee.view().owning_ctn)
            &&& callee.view().syscall_progress.view() is None
            &&& callee.view().caller == Some(caller_ptr)
            &&& callee.view().callee is None
            &&& callee.view().edp_descriptors.view()[edp_idx as int] is Some
        }),
        !krnl.thrd_mp.spec_index(caller_ptr).being_killed(),
        krnl.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(callee_ptr),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& ipc_reply_and_receive_take_over_step_pre(pre, cpu_id, edp_idx)
            &&& pre.cpu_arr[cpu_id as int].state is Running
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(callee_ptr)
            &&& pre.thrd_mp[callee_ptr].caller == Some(caller_ptr)
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& pre.thrd_mp[caller_ptr].state is DANGLING
        }),
{ reveal(ipc_reply_and_receive_take_over_step_pre); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, callee_ptr, None); kernel_thread_projection_at(krnl, caller_ptr); }

/// The steps recorded since `before` by a reply_and_receive to the dead caller, the freed step after the lock step when the 4K cache was
/// drained first, are its ErrorIpcCallerKilled trace.
pub(super) proof fn ipc_reply_and_receive_trace_from_dangling(
    trace: Seq<KernelStep>, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload, flushed_pcid: Option<Pcid>,
)
    requires
        trace.len() == before.len() + 1 || trace.len() == before.len() + 2,
        trace[before.len() as int].old_u == pre,
        trace.len() == before.len() + 2 ==> ipc_reply_dangling_caller_locked_step(pre, trace[before.len() as int].new_u, cpu_id),
        ipc_reply_and_receive_take_over_step_pre(pre, cpu_id, edp_idx),
        ipc_reply_and_receive_take_over_step_pre(trace.last().old_u, cpu_id, edp_idx),
        ipc_reply_dangling_caller_freed_step(trace.last().old_u, trace.last().new_u, cpu_id),
        trace.last().new_u == post,
    ensures
        ipc_reply_and_receive_syscall_trace(trace.subrange(before.len() as int, trace.len() as int), pre, post, cpu_id, edp_idx, payload, flushed_pcid, RetValueType::ErrorIpcCallerKilled),
{ reveal(ipc_reply_and_receive_syscall_trace); }

/// The call-handoff wrapper's user-view facts are exactly the call handoff step on `pre`/`post`.
pub(super) proof fn ipc_call_handoff_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool,
    flushed_pcid: Option<Pcid>, pre_k: KernelK,
)
    requires
        pre == kernel_k_to_kernel_u(pre_k),
        !pre_k.cpu_arr.spec_index(cpu_id).value.being_killed(),
        kernel_u_ipc_call_handoff_changed(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let caller = pre.thrd_mp.spec_index(caller_ptr);
            let callee = pre.thrd_mp.spec_index(callee_ptr);
            let endpoint = pre.edp_mp.spec_index(edp_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_thrd == Some(caller_ptr)
            &&& cpu.current_prc == Some(caller.owning_prc)
            &&& pre.prc_mp.dom().contains(caller.owning_prc)
            &&& pre.ctn_mp.dom().contains(caller.owning_ctn)
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& caller.lock_state is Unlocked
            &&& caller.syscall_progress is None
            &&& !caller.being_killed
            &&& caller.state == (ThreadState::RUNNING { cpu_id })
            &&& caller.callee is None
            &&& edp_idx_valid(edp_idx)
            &&& caller.edp_descriptors[edp_idx as int] == Some(edp_ptr)
            &&& pre.edp_mp.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& !endpoint.queue.contains(caller_ptr)
            &&& endpoint.queue.len() > 0
            &&& endpoint.queue[0] == callee_ptr
            &&& endpoint.queue_state is RECEIVE
            &&& callee_ptr != caller_ptr
            &&& pre.thrd_mp.dom().contains(callee_ptr)
            &&& callee.lock_state is Unlocked
            &&& !callee.being_killed
            &&& callee.state is RECEIVING_CALL
            &&& callee.caller is None
            &&& callee.callee is None
            &&& callee.blocking_edp_ptr == Some(edp_ptr)
            &&& callee.owning_ctn == caller.owning_ctn
            &&& pre.prc_mp.dom().contains(callee.owning_prc)
        },
    ensures
        ipc_call_handoff_step_pre(pre, cpu_id, edp_idx),
        ipc_call_handoff_step(pre, post, cpu_id, edp_idx, in_interrupt, flushed_pcid),
{ kernel_cpu_projection_at(&pre_k, cpu_id); reveal(ipc_call_handoff_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_call_handoff_step); }

/// The accept-call wrapper's user-view facts are exactly the accept step on `pre`/`post`.
pub(super) proof fn ipc_accept_call_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, caller_ptr: RwLockThreadPtr, pre_k: KernelK)
    requires
        pre == kernel_k_to_kernel_u(pre_k),
        !pre_k.cpu_arr.spec_index(cpu_id).value.being_killed(),
        kernel_u_ipc_accept_call_changed(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let callee = pre.thrd_mp.spec_index(callee_ptr);
            let caller = pre.thrd_mp.spec_index(caller_ptr);
            let endpoint = pre.edp_mp.spec_index(edp_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_thrd == Some(callee_ptr)
            &&& cpu.current_prc == Some(callee.owning_prc)
            &&& pre.prc_mp.dom().contains(callee.owning_prc)
            &&& pre.ctn_mp.dom().contains(callee.owning_ctn)
            &&& pre.thrd_mp.dom().contains(callee_ptr)
            &&& callee.lock_state is Unlocked
            &&& callee.syscall_progress is None
            &&& !callee.being_killed
            &&& callee.state == (ThreadState::RUNNING { cpu_id })
            &&& callee.caller is None
            &&& callee.callee is None
            &&& edp_idx_valid(edp_idx)
            &&& callee.edp_descriptors[edp_idx as int] == Some(edp_ptr)
            &&& pre.edp_mp.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& !endpoint.queue.contains(callee_ptr)
            &&& endpoint.queue.len() > 0
            &&& endpoint.queue[0] == caller_ptr
            &&& endpoint.queue_state is SEND
            &&& caller_ptr != callee_ptr
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& caller.lock_state is Unlocked
            &&& !caller.being_killed
            &&& caller.state is CALLING
            &&& caller.callee is None
            &&& caller.blocking_edp_ptr == Some(edp_ptr)
            &&& caller.owning_ctn == callee.owning_ctn
        },
    ensures
        ipc_accept_call_step_pre(pre, cpu_id, edp_idx),
        ipc_accept_call_step(pre, post, cpu_id, edp_idx),
{ kernel_cpu_projection_at(&pre_k, cpu_id); reveal(ipc_accept_call_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_accept_call_step); }

/// The reply-handoff wrapper's user-view facts are exactly the reply handoff step on `pre`/`post`.
pub(super) proof fn ipc_reply_handoff_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>, pre_k: KernelK)
    requires
        pre == kernel_k_to_kernel_u(pre_k),
        !pre_k.cpu_arr.spec_index(cpu_id).value.being_killed(),
        kernel_u_ipc_reply_handoff_changed(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let callee = pre.thrd_mp.spec_index(callee_ptr);
            let caller = pre.thrd_mp.spec_index(caller_ptr);
            let endpoint = pre.edp_mp.spec_index(edp_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_thrd == Some(callee_ptr)
            &&& cpu.current_prc == Some(callee.owning_prc)
            &&& pre.prc_mp.dom().contains(callee.owning_prc)
            &&& pre.ctn_mp.dom().contains(callee.owning_ctn)
            &&& pre.thrd_mp.dom().contains(callee_ptr)
            &&& callee.lock_state is Unlocked
            &&& callee.syscall_progress is None
            &&& !callee.being_killed
            &&& callee.state == (ThreadState::RUNNING { cpu_id })
            &&& callee.caller == Some(caller_ptr)
            &&& callee.callee is None
            &&& edp_idx_valid(edp_idx)
            &&& callee.edp_descriptors[edp_idx as int] == Some(edp_ptr)
            &&& pre.edp_mp.dom().contains(edp_ptr)
            &&& endpoint.lock_state is Unlocked
            &&& !endpoint.queue.contains(callee_ptr)
            &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
            &&& caller_ptr != callee_ptr
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& caller.lock_state is Unlocked
            &&& !caller.being_killed
            &&& caller.state is WAITING_REPLY
            &&& caller.callee == Some(callee_ptr)
            &&& caller.owning_ctn == callee.owning_ctn
            &&& pre.prc_mp.dom().contains(caller.owning_prc)
        },
    ensures
        ipc_reply_handoff_step_pre(pre, cpu_id, edp_idx),
        ipc_reply_handoff_step(pre, post, cpu_id, edp_idx, flushed_pcid),
{ kernel_cpu_projection_at(&pre_k, cpu_id); reveal(ipc_reply_handoff_step_pre); reveal(ipc_endpoint_at_entry); reveal(ipc_reply_handoff_step); }

/// A rejected ordinary call records no step and leaves the user view unchanged.
pub(super) proof fn ipc_entry_result_of_ret_trace_stutters(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, ret: RetValueType)
    requires
        ipc_ordinary_syscall_trace(trace, pre, post, cpu_id, edp_idx, waiting_state, payload, flushed_default_pcid, ret),
        !(ret is CpuIdle) || ipc_entry_result(pre, cpu_id, edp_idx, waiting_state, false) == Some(RetValueType::CpuIdle),
        !ipc_ret_from_rendezvous_step(ret),
    ensures
        trace.len() == 0,
        post == pre,
{ reveal(ipc_ordinary_syscall_trace); reveal(ipc_entry_result); }

/// The one block step pushed since `before` is the blocking call trace.
pub(super) proof fn ipc_call_trace_block_step(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, payload: IpcPayload,
    flushed_default_pcid: bool, flushed_pcid: Option<Pcid>,
)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ipc_ordinary_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload,
            flushed_default_pcid, RetValueType::CpuIdle),
    ensures
        ipc_call_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, in_interrupt, payload, flushed_default_pcid, flushed_pcid, RetValueType::CpuIdle),
{ reveal(ipc_call_syscall_trace); }

/// The one block step pushed since `before` is the blocking receive-call trace.
pub(super) proof fn ipc_receive_call_trace_block_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_default_pcid: bool)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ipc_ordinary_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, ThreadState::RECEIVING_CALL,
            IpcPayload::Empty, flushed_default_pcid, RetValueType::CpuIdle),
    ensures
        ipc_receive_call_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, flushed_default_pcid, RetValueType::CpuIdle),
{ reveal(ipc_receive_call_syscall_trace); }

/// The one rendezvous error step pushed since `before` is the rejected call trace.
pub(super) proof fn ipc_call_trace_error_step(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, payload: IpcPayload,
    flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers,
        ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload),
        ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload),
        ipc_rendezvous_step(pre, post, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, payload),
    ensures
        ipc_call_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, in_interrupt, payload, flushed_default_pcid, flushed_pcid, ret),
{ reveal(ipc_call_syscall_trace); }

/// The one rendezvous error step pushed since `before` is the rejected receive-call trace.
pub(super) proof fn ipc_receive_call_trace_error_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ret is ErrorIpcTypeMismatch || ret is ErrorCallAcrossContainers,
        ret == ipc_rendezvous_result(pre, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty),
        ipc_rendezvous_step_pre(pre, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty),
        ipc_rendezvous_step(pre, post, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, IpcPayload::Empty),
    ensures
        ipc_receive_call_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, flushed_default_pcid, ret),
{ reveal(ipc_receive_call_syscall_trace); }

/// The one handoff step pushed since `before` is the successful call trace.
pub(super) proof fn ipc_call_trace_handoff_step(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, payload: IpcPayload,
    flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType,
)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ret == ipc_call_result(payload),
        ipc_call_handoff_step_pre(pre, cpu_id, edp_idx),
        ipc_call_handoff_step(pre, post, cpu_id, edp_idx, in_interrupt, flushed_pcid),
    ensures
        ipc_call_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, in_interrupt, payload, flushed_default_pcid, flushed_pcid, ret),
{ reveal(ipc_call_syscall_trace); }

/// The one acceptance step pushed since `before` is the successful receive-call trace.
pub(super) proof fn ipc_receive_call_trace_accept_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        ret == ipc_accept_call_result(pre, cpu_id, edp_idx),
        ipc_accept_call_step_pre(pre, cpu_id, edp_idx),
        ipc_accept_call_step(pre, post, cpu_id, edp_idx),
    ensures
        ipc_receive_call_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, flushed_default_pcid, ret),
{ reveal(ipc_receive_call_syscall_trace); }

/// The one reply handoff step pushed since `before` is the successful reply_and_receive trace; `ret` is the reply result for the
/// recorded caller `caller_ptr` of the running thread on `pre_k`.
pub(super) proof fn ipc_reply_and_receive_trace_handoff_step(
    steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload, flushed_pcid: Option<Pcid>,
    ret: RetValueType, pre_k: KernelK, caller_ptr: RwLockThreadPtr,
)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        pre == kernel_k_to_kernel_u(pre_k),
        payload is Empty || payload is Usize,
        index_valid(NUM_CPUS, cpu_id),
        pre_k.thrd_mp.dom().contains(pre_k.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0),
        ipc_recorded_caller(pre_k, cpu_id) == caller_ptr,
        pre_k.thrd_mp.dom().contains(caller_ptr),
        ret == ipc_reply_result(pre_k.thrd_mp.spec_index(caller_ptr).view().state, payload),
        ipc_reply_handoff_step_pre(pre, cpu_id, edp_idx),
        ipc_reply_handoff_step(pre, post, cpu_id, edp_idx, flushed_pcid),
    ensures
        ipc_reply_and_receive_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, payload, flushed_pcid, ret),
{
    reveal(ipc_reply_and_receive_syscall_trace); kernel_cpu_projection_at(&pre_k, cpu_id);
    kernel_thread_projection_at(&pre_k, pre_k.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0); kernel_thread_projection_at(&pre_k, caller_ptr);
}

/// A call rejected before any visible change records no step.
pub(super) proof fn ipc_call_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, in_interrupt: bool, payload: IpcPayload, flushed_default_pcid: bool, flushed_pcid: Option<Pcid>, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is CpuIdle) || ipc_entry_result(pre, cpu_id, edp_idx, ThreadState::CALLING { in_interrupt }, false) == Some(RetValueType::CpuIdle),
        !(ret is Success) && !(ret is SuccessUsize) && !(ret is SuccessThreeUsize) && !(ret is ErrorIpcTypeMismatch) && !(ret is ErrorCallAcrossContainers),
    ensures
        ipc_call_syscall_trace(trace, pre, pre, cpu_id, edp_idx, in_interrupt, payload, flushed_default_pcid, flushed_pcid, ret),
{ reveal(ipc_call_syscall_trace); reveal(ipc_ordinary_syscall_trace); reveal(ipc_entry_result); }

/// A receive_call rejected before any visible change records no step.
pub(super) proof fn ipc_receive_call_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, flushed_default_pcid: bool, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is CpuIdle) || ipc_entry_result(pre, cpu_id, edp_idx, ThreadState::RECEIVING_CALL, false) == Some(RetValueType::CpuIdle),
        !(ret is Success) && !(ret is SuccessUsize) && !(ret is SuccessThreeUsize) && !(ret is ErrorIpcTypeMismatch) && !(ret is ErrorCallAcrossContainers),
    ensures
        ipc_receive_call_syscall_trace(trace, pre, pre, cpu_id, edp_idx, flushed_default_pcid, ret),
{ reveal(ipc_receive_call_syscall_trace); reveal(ipc_ordinary_syscall_trace); reveal(ipc_entry_result); }

/// A reply_and_receive rejected before any visible change records no step.
pub(super) proof fn ipc_reply_and_receive_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, payload: IpcPayload, flushed_pcid: Option<Pcid>, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success) && !(ret is SuccessUsize) && !(ret is ResumeUnchanged) && !(ret is EndThread) && !(ret is ErrorIpcCallerKilled),
    ensures
        ipc_reply_and_receive_syscall_trace(trace, pre, pre, cpu_id, edp_idx, payload, flushed_pcid, ret),
{ reveal(ipc_reply_and_receive_syscall_trace); }
}
