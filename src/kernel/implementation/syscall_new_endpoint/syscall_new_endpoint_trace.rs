use vstd::prelude::*;
use crate::*;
use vstd::{assert_seqs_equal};
use super::syscall_new_endpoint_spec::*;
verus! {
/// Write-locking the caller's process and thread while the cpu holds itself and its container, and recording the progress,
/// is the enter step on `pre`/`post`.
pub proof fn new_endpoint_enter_step_from_u(
    pre: KernelU, locked: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    edp_idx: EndpointIdx,
)
    requires
        edp_idx_valid(edp_idx),
        cpu_and_container_held(pre, cpu_id),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& cpu.op is InStep
            &&& cpu.state is Running
            &&& !cpu.being_killed
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& cpu.owning_ctn == ctn_ptr
            &&& !pre.ctn_mp.spec_index(ctn_ptr).being_killed
            &&& !pre.ctn_mp.spec_index(ctn_ptr).zombie
            &&& pre.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& !pre.prc_mp.spec_index(prc_ptr).being_killed
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_prc == prc_ptr
            &&& thread.owning_ctn == ctn_ptr
            &&& thread.edp_descriptors[edp_idx as int] is None
            &&& thread.quota_4k >= 1
        },
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.prc_mp[prc_ptr] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            ..pre
        }),
        post == (KernelU { thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::NewEndpoint { edp_idx }), ..locked.thrd_mp[thrd_ptr] }), ..locked }),
    ensures
        new_endpoint_enter_step_pre(pre, cpu_id, edp_idx),
        new_endpoint_enter_step(pre, post, cpu_id, edp_idx),
{
    assert(locked.cpu_arr == pre.cpu_arr) by { assert_seqs_equal!(locked.cpu_arr == pre.cpu_arr); };
    reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step);
}

/// Each return path's K facts give its value as the user-view result: the cpu and container checks on the entry state `pre`,
/// the later checks on `mid`, the state the second section starts from (`pre` itself for a rejection at the container lock).
pub(super) proof fn new_endpoint_result_from_k(pre: &KernelK, mid: &KernelK, cpu_id: CpuId, edp_idx: EndpointIdx, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = pre.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let container = pre.ctn_mp.spec_index(c.owning_ctn);
            let process = pre.prc_mp.spec_index(c.current_prc->Some_0);
            let held_container = mid.ctn_mp.spec_index(c.owning_ctn);
            let mid_process = mid.prc_mp.spec_index(c.current_prc->Some_0);
            let thread = mid.thrd_mp.spec_index(c.current_thrd->Some_0);
            let owner = container.write_owner_u();
            let refused = !(c.state is Running) || cpu.being_killed() || container.being_killed()
                || owner is Some && owner->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth);
            &&& c.state is Running && !cpu.being_killed() ==> pre.ctn_mp.dom().contains(c.owning_ctn) && pre.prc_mp.dom().contains(c.current_prc->Some_0)
            &&& !refused ==> {
                &&& mid.ctn_mp.dom().contains(c.owning_ctn)
                &&& mid.prc_mp.dom().contains(c.current_prc->Some_0)
                &&& mid.thrd_mp.dom().contains(c.current_thrd->Some_0)
            }
            &&& ret == if !(c.state is Running) || cpu.being_killed() { RetValueType::CpuIdle }
                else if container.being_killed() { RetValueType::ErrorContainerKilled }
                else if owner is Some && owner->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth) { RetValueType::ErrorContainerLockOrderConflict }
                else if held_container.view().zombie { RetValueType::ErrorContainerZombie }
                else if mid_process.being_killed() { RetValueType::ErrorProcessKilled }
                else if thread.being_killed() { RetValueType::ErrorThreadKilled }
                else if thread.view().edp_descriptors.spec_index(edp_idx) is Some { RetValueType::ErrorIpcEndpointTargetInUse }
                else if thread.view().quota_4k == 0 { RetValueType::ErrorNoQuota }
                else { RetValueType::Success }
        },
    ensures
        new_endpoint_syscall_result(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*mid), cpu_id, edp_idx) == ret,
{
    let c = pre.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(pre, cpu_id);
    if pre.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(pre, c.owning_ctn); }
    if pre.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(pre, c.current_prc->Some_0); }
    if mid.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(mid, c.owning_ctn); }
    if mid.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(mid, c.current_prc->Some_0); }
    if mid.thrd_mp.dom().contains(c.current_thrd->Some_0) { kernel_thread_projection_at(mid, c.current_thrd->Some_0); }
}

/// The caller's write-held context and recorded progress at `krnl` give the exit step's precondition on its user view,
/// together with the objects that step binds.
pub(super) proof fn new_endpoint_exit_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    edp_idx: EndpointIdx,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        edp_idx_valid(edp_idx),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write), lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::NewEndpoint { edp_idx }),
    ensures
        new_endpoint_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& u.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr)
            &&& u.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& u.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr
            &&& u.cpu_arr[cpu_id as int].state == krnl.cpu_arr.spec_index(cpu_id).view().view().view().state
            &&& u.thrd_mp.spec_index(thrd_ptr).syscall_progress == Some(SyscallProgress::NewEndpoint { edp_idx })
        }),
{ write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); reveal(new_endpoint_exit_step_pre); }

/// Publishing the new endpoint while releasing the caller's process and thread is the exit step on `pre`/`post`.
pub(super) proof fn new_endpoint_exit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    edp_idx: EndpointIdx, new_edp_ptr: RwLockEndpointPtr,
)
    requires
        pre.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).syscall_progress == Some(SyscallProgress::NewEndpoint { edp_idx }),
        post.thrd_mp.spec_index(thrd_ptr).edp_descriptors[edp_idx as int] == Some(new_edp_ptr),
        kernel_u_new_endpoint_changed(KernelU {
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..pre.prc_mp[prc_ptr] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            ..pre
        }, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr),
    ensures
        new_endpoint_exit_step(pre, post, cpu_id),
{ reveal(new_endpoint_exit_step); }

/// The container lock step at `start` and the enter step pushed after it are the partial trace after entering.
pub proof fn new_endpoint_trace_enter_step(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, mid: KernelU, entered: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx,
)
    requires
        0 <= start,
        before.len() == start + 1,
        before[start].old_u == pre,
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, before[start].new_u, cpu_id),
        steps.view() == before.push(KernelStep { old_u: mid, new_u: entered }),
        new_endpoint_enter_step_pre(mid, cpu_id, edp_idx),
        new_endpoint_enter_step(mid, entered, cpu_id, edp_idx),
    ensures
        new_endpoint_trace_after_enter(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, edp_idx),
        steps.view()[start + 1].old_u == mid,
{ reveal(new_endpoint_trace_after_enter); }

/// The exit step and the release step pushed after the partial trace that starts at `start` complete the successful trace,
/// whose second section starts where the enter step does.
pub proof fn new_endpoint_trace_exit_step(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, exited: KernelU, release_pre: KernelU, post: KernelU,
    cpu_id: CpuId, edp_idx: EndpointIdx,
)
    requires
        0 <= start <= before.len(),
        new_endpoint_trace_after_enter(before.subrange(start, before.len() as int), pre, cpu_id, edp_idx),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: exited }).push(KernelStep { old_u: release_pre, new_u: post }),
        new_endpoint_exit_step_pre(finish_pre, cpu_id),
        new_endpoint_exit_step(finish_pre, exited, cpu_id),
        container_release_step_pre(release_pre, cpu_id),
        container_release_step(release_pre, post, cpu_id),
    ensures
        new_endpoint_syscall_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, edp_idx, RetValueType::Success),
        second_section_state(steps.view().subrange(start, steps.view().len() as int), pre) == before[start + 1].old_u,
{ reveal(new_endpoint_syscall_trace); reveal(new_endpoint_trace_after_enter); }

/// The container lock step from `pre` to `locked` and the release step from `mid` to `post`, pushed since `before`, are the
/// complete trace of a call rejected after the container lock; its second section starts from `mid`.
pub proof fn new_endpoint_trace_release(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, locked: KernelU, mid: KernelU, post: KernelU, cpu_id: CpuId,
    edp_idx: EndpointIdx, ret: RetValueType)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: locked }).push(KernelStep { old_u: mid, new_u: post }),
        !(ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict || ret is Success),
        container_lock_step_pre(pre, cpu_id),
        container_lock_step(pre, locked, cpu_id),
        container_release_step_pre(mid, cpu_id),
        container_release_step(mid, post, cpu_id),
    ensures
        new_endpoint_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, edp_idx, ret),
        second_section_state(steps.view().subrange(before.len() as int, steps.view().len() as int), pre) == mid,
{ reveal(new_endpoint_syscall_trace); }

/// A call rejected at the cpu or the container records no step.
pub proof fn new_endpoint_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, edp_idx: EndpointIdx, ret: RetValueType)
    requires
        trace.len() == 0,
        ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict,
    ensures
        new_endpoint_syscall_trace(trace, pre, pre, cpu_id, edp_idx, ret),
        second_section_state(trace, pre) == pre,
{ reveal(new_endpoint_syscall_trace); }
} // verus!
