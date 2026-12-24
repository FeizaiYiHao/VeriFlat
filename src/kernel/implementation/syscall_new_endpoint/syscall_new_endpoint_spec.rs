use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `syscall_new_endpoint`, in the implementation's check order: from the state at entry `pre`, a cpu no longer
/// Running or marked by a killer, a killed container, and a container write-held by a live owner below the running process's
/// depth; from `mid`, the state the call's second section starts from once its container lock step holds the container, a
/// zombie container, a killed process or caller, an occupied descriptor, and a caller without 4K quota.
pub open spec fn new_endpoint_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let process = pre.prc_mp.spec_index(cpu.current_prc->Some_0);
    let held_container = mid.ctn_mp.spec_index(cpu.owning_ctn);
    let mid_process = mid.prc_mp.spec_index(cpu.current_prc->Some_0);
    let thread = mid.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if container.being_killed { RetValueType::ErrorContainerKilled }
    else if container.write_owner is Some && container.write_owner->Some_0 < LockOwnerId::Some(process.depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_container.zombie { RetValueType::ErrorContainerZombie }
    else if mid_process.being_killed { RetValueType::ErrorProcessKilled }
    else if thread.being_killed { RetValueType::ErrorThreadKilled }
    else if thread.edp_descriptors.spec_index(edp_idx as int) is Some { RetValueType::ErrorIpcEndpointTargetInUse }
    else if thread.quota_4k == 0 { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu and its container are held by the cpu since the container lock step; the cpu runs a live thread of a live
/// process inside its live container; the thread has no syscall in progress, an empty descriptor at `edp_idx`, and one 4K
/// quota to fund the endpoint's page. The process and the thread are unlocked.
#[verifier::opaque]
pub open spec fn new_endpoint_enter_step_pre(old_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& edp_idx_valid(edp_idx)
    &&& !container.being_killed
    &&& !container.zombie
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
    &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
    &&& thread.lock_state is Unlocked
    &&& thread.owning_ctn == ctn_ptr
    &&& thread.edp_descriptors.spec_index(edp_idx as int) is None
    &&& thread.quota_4k >= 1
}

/// Entering write-locks the process and the thread, which the cpu runs while it holds itself and its container, and records
/// `edp_idx` in the thread's progress.
#[verifier::opaque]
pub open spec fn new_endpoint_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let locked = KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.prc_mp.spec_index(prc_ptr) }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    };
    new_u == (KernelU { thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::NewEndpoint { edp_idx }), ..locked.thrd_mp.spec_index(thrd_ptr) }), ..locked })
}

/// Finishing runs while the running thread records an endpoint creation at a valid index and holds the
/// cpu, its container, its process, and itself.
#[verifier::opaque]
pub open spec fn new_endpoint_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& old_u.ctn_mp.spec_index(ctn_ptr).lock_state is WriteLocked
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is WriteLocked
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& thread.lock_state is WriteLocked
    &&& thread.syscall_progress is Some
    &&& thread.syscall_progress->Some_0 is NewEndpoint
    &&& edp_idx_valid(thread.syscall_progress->Some_0->NewEndpoint_edp_idx)
}

/// One 4K quota of the running thread funds a new empty, unlocked receive endpoint of its container,
/// installed at the recorded descriptor. The caller's progress is cleared and its process and thread are released; the cpu
/// and the container stay held for the release step.
#[verifier::opaque]
pub open spec fn new_endpoint_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let edp_idx = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0->NewEndpoint_edp_idx;
    kernel_u_new_endpoint_changed(KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..old_u.prc_mp.spec_index(prc_ptr) }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    }, new_u, ctn_ptr, thrd_ptr, edp_idx, new_u.thrd_mp.spec_index(thrd_ptr).edp_descriptors.spec_index(edp_idx as int)->Some_0)
}

/// The partial trace after entering: the container lock step from `pre`, then the enter step.
#[verifier::opaque]
pub open spec fn new_endpoint_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx) -> bool {
    &&& trace.len() == 2
    &&& trace.spec_index(0).old_u == pre
    &&& container_lock_step_pre(pre, cpu_id)
    &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
    &&& new_endpoint_enter_step_pre(trace.spec_index(1).old_u, cpu_id, edp_idx)
    &&& new_endpoint_enter_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, edp_idx)
}

/// Complete trace of the call: a rejection at the cpu or the container records no step and leaves the state unchanged; a
/// rejection after the container lock records the container lock and release steps; success records the container lock,
/// enter, exit, and release steps.
#[verifier::opaque]
pub open spec fn new_endpoint_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, ret: RetValueType) -> bool {
    if ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        let last = trace.last();
        &&& trace.len() == if ret is Success { 4int } else { 2int }
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& ret is Success ==> {
            &&& new_endpoint_enter_step_pre(trace.spec_index(1).old_u, cpu_id, edp_idx)
            &&& new_endpoint_enter_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id, edp_idx)
            &&& new_endpoint_exit_step_pre(trace.spec_index(2).old_u, cpu_id)
            &&& new_endpoint_exit_step(trace.spec_index(2).old_u, trace.spec_index(2).new_u, cpu_id)
        }
        &&& last.new_u == post
        &&& container_release_step_pre(last.old_u, cpu_id)
        &&& container_release_step(last.old_u, post, cpu_id)
    }
}

/// The result and the complete trace of `syscall_new_endpoint`.
pub open spec fn new_endpoint_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, edp_idx: EndpointIdx, ret: RetValueType) -> bool {
    &&& new_endpoint_syscall_trace(trace, pre, post, cpu_id, edp_idx, ret)
    &&& ret == new_endpoint_syscall_result(pre, second_section_state(trace, pre), cpu_id, edp_idx)
}
} // verus!
