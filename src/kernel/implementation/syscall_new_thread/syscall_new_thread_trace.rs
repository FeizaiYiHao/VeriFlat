use vstd::prelude::*;
use crate::*;
use super::syscall_new_thread_spec::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
verus! {
/// Acquiring the caller's context locks and recording the progress is the enter step on `pre`/`post`.
pub proof fn new_thread_enter_step_from_u(
    pre: KernelU, locked: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, edp_ptr: Option<RwLockEndpointPtr>, regs: Registers, edp_idx: Option<EndpointIdx>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = pre.cpu_array[cpu_id as int];
            let thread = pre.thread_map.spec_index(thrd_ptr);
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& !cpu.killed
            &&& cpu.current_process == Some(prc_ptr)
            &&& cpu.current_thread == Some(thrd_ptr)
            &&& cpu.owning_container == ctn_ptr
            &&& pre.container_map.dom().contains(ctn_ptr)
            &&& pre.process_map.dom().contains(prc_ptr)
            &&& pre.process_map.spec_index(prc_ptr).lock_state is Unlocked
            &&& !pre.process_map.spec_index(prc_ptr).killed
            &&& pre.thread_map.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& !thread.killed
            &&& thread.state == (ThreadState::RUNNING { cpu_id })
            &&& thread.owning_proc == prc_ptr
            &&& thread.owning_container == ctn_ptr
            &&& thread.quota_4k >= 1
            &&& (edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0) && edp_ptr is Some && thread.endpoint_descriptors[edp_idx->Some_0 as int] == edp_ptr)
            &&& (edp_idx is None ==> edp_ptr is None)
            &&& (edp_ptr is Some ==> pre.endpoint_map.dom().contains(edp_ptr->Some_0) && pre.endpoint_map.spec_index(edp_ptr->Some_0).lock_state is Unlocked)
        },
        locked == (KernelU {
            cpu_array: pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_array[cpu_id as int] }),
            process_map: pre.process_map.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.process_map[prc_ptr] }),
            thread_map: pre.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thread_map.spec_index(thrd_ptr) }),
            endpoint_map: match edp_ptr {
                Some(e) => pre.endpoint_map.insert(e, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.endpoint_map.spec_index(e) }),
                None => pre.endpoint_map,
            },
            ..pre
        }),
        post == (KernelU { thread_map: locked.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: Some(SyscallProgress::NewThread { regs, endpoint_index: edp_idx }), ..locked.thread_map[thrd_ptr] }), ..locked }),
    ensures
        new_thread_enter_step_pre(pre, cpu_id, edp_idx),
        new_thread_enter_step(pre, post, cpu_id, regs, edp_idx),
{ reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); }

/// Each return path's entry-state K facts give its value as the user-view result.
pub proof fn new_thread_result_from_k(krnl: &KernelK, cpu_id: CpuId, edp_idx: Option<EndpointIdx>, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let process = krnl.prc_mp.spec_index(cpu.view().view().current_process->Some_0);
            let thrd_ptr = cpu.view().view().current_thread->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let live = !thread.being_killed() && thread.view().quota_4k != 0;
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && krnl.prc_mp.dom().contains(cpu.view().view().current_process->Some_0)
            &&& ret is ErrorProcessKilled ==> process.being_killed()
            &&& !(ret is CpuIdle) && !(ret is ErrorProcessKilled) ==> !process.being_killed() && krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& ret is ErrorThreadKilled ==> thread.being_killed()
            &&& ret is ErrorNoQuota ==> !thread.being_killed() && thread.view().quota_4k == 0
            &&& ret is Error ==> live && edp_idx is Some && thread.view().endpoint_descriptors.spec_index(edp_idx->Some_0) is None
            &&& ret is Success ==> live && (edp_idx matches Some(i) ==> thread.view().endpoint_descriptors.spec_index(i) is Some)
            &&& ret is CpuIdle || ret is ErrorProcessKilled || ret is ErrorThreadKilled || ret is ErrorNoQuota || ret is Error || ret is Success
        },
    ensures
        new_thread_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.prc_mp.dom().contains(c.current_process->Some_0) { kernel_process_projection_at(krnl, c.current_process->Some_0); }
    if krnl.thrd_mp.dom().contains(c.current_thread->Some_0) { kernel_thread_projection_at(krnl, c.current_thread->Some_0); }
}

/// The caller's write-held context and recorded progress at `krnl` give the finish step's precondition on its user view,
/// together with the objects that step binds.
pub proof fn new_thread_exit_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    edp_ptr: Option<RwLockEndpointPtr>, regs: Registers, edp_idx: Option<EndpointIdx>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        edp_ptr matches Some(e) ==> krnl.ep_mp.dom().contains(e) && typed_lock_map_contains_mode(lctx.endpoint_lock_map(), e, TypedLockMode::Write),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container == ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::NewThread { regs, endpoint_index: edp_idx }),
        edp_idx matches Some(i) ==> edp_idx_valid(i) && edp_ptr is Some && krnl.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(i) == edp_ptr,
    ensures
        new_thread_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
{ write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, edp_ptr); kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, edp_ptr); reveal(new_thread_exit_step_pre); }

/// Publishing the new thread while releasing the caller's context locks is the finish step on `pre`/`post`.
pub proof fn new_thread_exit_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    new_thrd_ptr: RwLockThreadPtr, edp_ptr: Option<RwLockEndpointPtr>, regs: Registers, edp_idx: Option<EndpointIdx>,
)
    requires
        pre.cpu_array[cpu_id as int].current_process == Some(prc_ptr),
        pre.cpu_array[cpu_id as int].current_thread == Some(thrd_ptr),
        pre.cpu_array[cpu_id as int].owning_container == ctn_ptr,
        pre.thread_map.spec_index(thrd_ptr).syscall_progress == Some(SyscallProgress::NewThread { regs, endpoint_index: edp_idx }),
        edp_idx matches Some(i) ==> pre.thread_map.spec_index(thrd_ptr).endpoint_descriptors[i as int] == edp_ptr,
        edp_idx is None ==> edp_ptr is None,
        post.process_map.spec_index(prc_ptr).owned_threads.last() == new_thrd_ptr,
        kernel_u_new_thread_changed(KernelU {
            cpu_array: pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(pre.cpu_array[cpu_id as int].state), ..pre.cpu_array[cpu_id as int] }),
            process_map: pre.process_map.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..pre.process_map[prc_ptr] }),
            thread_map: pre.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thread_map.spec_index(thrd_ptr) }),
            endpoint_map: match edp_ptr {
                Some(e) => pre.endpoint_map.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..pre.endpoint_map.spec_index(e) }),
                None => pre.endpoint_map,
            },
            ..pre
        }, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, regs, edp_ptr, None),
    ensures
        new_thread_exit_step(pre, post, cpu_id),
{ reveal(new_thread_exit_step); }

/// The one step pushed since `before` is the partial trace after entering.
pub proof fn new_thread_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, regs: Registers, edp_idx: Option<EndpointIdx>)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        new_thread_enter_step_pre(pre, cpu_id, edp_idx),
        new_thread_enter_step(pre, post, cpu_id, regs, edp_idx),
    ensures
        new_thread_trace_after_enter(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, cpu_id, regs, edp_idx),
{ reveal(new_thread_trace_after_enter); }

/// The finish step pushed after the partial trace that starts at `start` completes the successful trace.
pub proof fn new_thread_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, finish_pre: KernelU, post: KernelU, cpu_id: CpuId, regs: Registers, edp_idx: Option<EndpointIdx>)
    requires
        0 <= start <= before.len(),
        new_thread_trace_after_enter(before.subrange(start, before.len() as int), pre, cpu_id, regs, edp_idx),
        steps.view() == before.push(KernelStep { old_u: finish_pre, new_u: post }),
        new_thread_exit_step_pre(finish_pre, cpu_id),
        new_thread_exit_step(finish_pre, post, cpu_id),
    ensures
        new_thread_syscall_trace(steps.view().subrange(start, steps.view().len() as int), pre, post, cpu_id, regs, edp_idx, true),
{ reveal(new_thread_syscall_trace); reveal(new_thread_trace_after_enter); }

/// A rejected call records no step.
pub proof fn new_thread_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, regs: Registers, edp_idx: Option<EndpointIdx>)
    requires
        trace.len() == 0,
    ensures
        new_thread_syscall_trace(trace, pre, pre, cpu_id, regs, edp_idx, false),
{ reveal(new_thread_syscall_trace); }
} // verus!
