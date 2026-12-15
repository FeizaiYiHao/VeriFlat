use vstd::prelude::*;
use crate::*;
use super::syscall_return_quota_spec::*;
verus! {
/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn return_quota_4k_result_from_k(krnl: &KernelK, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let ctn_ptr = cpu.view().view().owning_ctn;
            let prc_ptr = cpu.view().view().current_prc->Some_0;
            let container = krnl.ctn_mp.spec_index(ctn_ptr);
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let owner = container.write_owner_u();
            let conflict = owner is Some && owner->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth);
            let unblocked = !container.being_killed() && !conflict;
            let live = unblocked && !container.view().zombie && !process.being_killed();
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_prc is Some
            &&& !(ret is CpuIdle) ==> krnl.ctn_mp.dom().contains(ctn_ptr) && krnl.prc_mp.dom().contains(prc_ptr)
            &&& ret is ErrorContainerKilled ==> container.being_killed()
            &&& ret is ErrorContainerLockOrderConflict ==> !container.being_killed() && conflict
            &&& ret is ErrorContainerZombie ==> unblocked && container.view().zombie
            &&& ret is ErrorProcessKilled ==> unblocked && !container.view().zombie && process.being_killed()
            &&& ret is ErrorNoQuota ==> live && process.view().quota_4k < return_amount
            &&& ret is Success ==> live && process.view().quota_4k >= return_amount
            &&& ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict || ret is ErrorContainerZombie || ret is ErrorProcessKilled
                || ret is ErrorNoQuota || ret is Success
        },
    ensures
        return_quota_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, return_amount) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(krnl, c.owning_ctn); }
    if krnl.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(krnl, c.current_prc->Some_0); }
}

/// The quota wrapper's user-view facts are exactly the quota step on `pre`/`post`.
pub(super) proof fn return_quota_4k_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, return_amount: usize)
    requires
        kernel_u_process2container_quota_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, return_amount as int, PageSize::SZ4k),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.owning_ctn == ctn_ptr
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& pre.ctn_mp.spec_index(ctn_ptr).lock_state is Unlocked
            &&& !pre.ctn_mp.spec_index(ctn_ptr).being_killed
            &&& !pre.ctn_mp.spec_index(ctn_ptr).zombie
            &&& pre.ctn_mp.spec_index(ctn_ptr).quota_4k + return_amount as int <= usize::MAX
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& !pre.prc_mp.spec_index(prc_ptr).being_killed
            &&& pre.prc_mp.spec_index(prc_ptr).quota_4k >= return_amount as int
            &&& return_amount > 0
        },
    ensures
        return_quota_4k_step_pre(pre, cpu_id, return_amount),
        return_quota_4k_step(pre, post, cpu_id, return_amount),
{ kernel_u_process2container_quota_moved_implies_sized_quota_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, return_amount as int, PageSize::SZ4k); reveal(return_quota_4k_step_pre); }

/// The one step pushed since `before` is the complete successful trace.
pub(super) proof fn return_quota_4k_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        return_amount > 0,
        return_quota_4k_step_pre(pre, cpu_id, return_amount),
        return_quota_4k_step(pre, post, cpu_id, return_amount),
    ensures
        return_quota_4k_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, return_amount, RetValueType::Success),
{ reveal(return_quota_4k_syscall_trace); }

/// A rejected or zero-amount call records no step.
pub(super) proof fn return_quota_4k_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success && return_amount > 0),
    ensures
        return_quota_4k_syscall_trace(trace, pre, pre, cpu_id, return_amount, ret),
{ reveal(return_quota_4k_syscall_trace); }

/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn return_thread_quota_4k_result_from_k(krnl: &KernelK, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let prc_ptr = cpu.view().view().current_prc->Some_0;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let live = !process.being_killed() && krnl.thrd_mp.dom().contains(thrd_ptr) && !thread.being_killed();
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_prc is Some && cpu.view().view().current_thrd is Some
            &&& !(ret is CpuIdle) ==> krnl.prc_mp.dom().contains(prc_ptr)
            &&& ret is ErrorProcessKilled ==> process.being_killed()
            &&& ret is ErrorThreadKilled ==> !process.being_killed() && krnl.thrd_mp.dom().contains(thrd_ptr) && thread.being_killed()
            &&& ret is ErrorNoQuota ==> live && thread.view().quota_4k < return_amount
            &&& ret is Success ==> live && thread.view().quota_4k >= return_amount
            &&& ret is CpuIdle || ret is ErrorProcessKilled || ret is ErrorThreadKilled || ret is ErrorNoQuota || ret is Success
        },
    ensures
        return_thread_quota_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, return_amount) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(krnl, c.current_prc->Some_0); }
    if krnl.thrd_mp.dom().contains(c.current_thrd->Some_0) { kernel_thread_projection_at(krnl, c.current_thrd->Some_0); }
}

/// The thread quota wrapper's user-view facts are exactly the thread quota step on `pre`/`post`.
pub(super) proof fn return_thread_quota_4k_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, return_amount: usize)
    requires
        kernel_u_thread2process_quota_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, return_amount as int, PageSize::SZ4k),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& !pre.prc_mp.spec_index(prc_ptr).being_killed
            &&& pre.prc_mp.spec_index(prc_ptr).quota_4k + return_amount as int <= usize::MAX
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& pre.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
            &&& !pre.thrd_mp.spec_index(thrd_ptr).being_killed
            &&& pre.thrd_mp.spec_index(thrd_ptr).quota_4k >= return_amount as int
            &&& return_amount > 0
        },
    ensures
        return_thread_quota_4k_step_pre(pre, cpu_id, return_amount),
        return_thread_quota_4k_step(pre, post, cpu_id, return_amount),
{ kernel_u_thread2process_quota_moved_implies_sized_quota_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, return_amount as int, PageSize::SZ4k); reveal(return_thread_quota_4k_step_pre); }

/// The one step pushed since `before` is the complete successful trace.
pub(super) proof fn return_thread_quota_4k_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        return_amount > 0,
        return_thread_quota_4k_step_pre(pre, cpu_id, return_amount),
        return_thread_quota_4k_step(pre, post, cpu_id, return_amount),
    ensures
        return_thread_quota_4k_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, return_amount, RetValueType::Success),
{ reveal(return_thread_quota_4k_syscall_trace); }

/// A rejected or zero-amount call records no step.
pub(super) proof fn return_thread_quota_4k_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success && return_amount > 0),
    ensures
        return_thread_quota_4k_syscall_trace(trace, pre, pre, cpu_id, return_amount, ret),
{ reveal(return_thread_quota_4k_syscall_trace); }

/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn return_quota_2m_result_from_k(krnl: &KernelK, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let ctn_ptr = cpu.view().view().owning_ctn;
            let prc_ptr = cpu.view().view().current_prc->Some_0;
            let container = krnl.ctn_mp.spec_index(ctn_ptr);
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let owner = container.write_owner_u();
            let conflict = owner is Some && owner->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth);
            let unblocked = !container.being_killed() && !conflict;
            let live = unblocked && !container.view().zombie && !process.being_killed();
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_prc is Some
            &&& !(ret is CpuIdle) ==> krnl.ctn_mp.dom().contains(ctn_ptr) && krnl.prc_mp.dom().contains(prc_ptr)
            &&& ret is ErrorContainerKilled ==> container.being_killed()
            &&& ret is ErrorContainerLockOrderConflict ==> !container.being_killed() && conflict
            &&& ret is ErrorContainerZombie ==> unblocked && container.view().zombie
            &&& ret is ErrorProcessKilled ==> unblocked && !container.view().zombie && process.being_killed()
            &&& ret is ErrorNoQuota ==> live && process.view().quota_2m < return_amount
            &&& ret is Success ==> live && process.view().quota_2m >= return_amount
            &&& ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict || ret is ErrorContainerZombie || ret is ErrorProcessKilled
                || ret is ErrorNoQuota || ret is Success
        },
    ensures
        return_quota_2m_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, return_amount) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(krnl, c.owning_ctn); }
    if krnl.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(krnl, c.current_prc->Some_0); }
}

/// The quota wrapper's user-view facts are exactly the quota step on `pre`/`post`.
pub(super) proof fn return_quota_2m_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, return_amount: usize)
    requires
        kernel_u_process2container_quota_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, return_amount as int, PageSize::SZ2m),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.owning_ctn == ctn_ptr
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& pre.ctn_mp.spec_index(ctn_ptr).lock_state is Unlocked
            &&& !pre.ctn_mp.spec_index(ctn_ptr).being_killed
            &&& !pre.ctn_mp.spec_index(ctn_ptr).zombie
            &&& pre.ctn_mp.spec_index(ctn_ptr).quota_2m + return_amount as int <= usize::MAX
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& !pre.prc_mp.spec_index(prc_ptr).being_killed
            &&& pre.prc_mp.spec_index(prc_ptr).quota_2m >= return_amount as int
            &&& return_amount > 0
        },
    ensures
        return_quota_2m_step_pre(pre, cpu_id, return_amount),
        return_quota_2m_step(pre, post, cpu_id, return_amount),
{ kernel_u_process2container_quota_moved_implies_sized_quota_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, return_amount as int, PageSize::SZ2m); reveal(return_quota_2m_step_pre); }

/// The one step pushed since `before` is the complete successful trace.
pub(super) proof fn return_quota_2m_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        return_amount > 0,
        return_quota_2m_step_pre(pre, cpu_id, return_amount),
        return_quota_2m_step(pre, post, cpu_id, return_amount),
    ensures
        return_quota_2m_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, return_amount, RetValueType::Success),
{ reveal(return_quota_2m_syscall_trace); }

/// A rejected or zero-amount call records no step.
pub(super) proof fn return_quota_2m_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success && return_amount > 0),
    ensures
        return_quota_2m_syscall_trace(trace, pre, pre, cpu_id, return_amount, ret),
{ reveal(return_quota_2m_syscall_trace); }

/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn return_thread_quota_2m_result_from_k(krnl: &KernelK, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let prc_ptr = cpu.view().view().current_prc->Some_0;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let live = !process.being_killed() && krnl.thrd_mp.dom().contains(thrd_ptr) && !thread.being_killed();
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_prc is Some && cpu.view().view().current_thrd is Some
            &&& !(ret is CpuIdle) ==> krnl.prc_mp.dom().contains(prc_ptr)
            &&& ret is ErrorProcessKilled ==> process.being_killed()
            &&& ret is ErrorThreadKilled ==> !process.being_killed() && krnl.thrd_mp.dom().contains(thrd_ptr) && thread.being_killed()
            &&& ret is ErrorNoQuota ==> live && thread.view().quota_2m < return_amount
            &&& ret is Success ==> live && thread.view().quota_2m >= return_amount
            &&& ret is CpuIdle || ret is ErrorProcessKilled || ret is ErrorThreadKilled || ret is ErrorNoQuota || ret is Success
        },
    ensures
        return_thread_quota_2m_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, return_amount) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(krnl, c.current_prc->Some_0); }
    if krnl.thrd_mp.dom().contains(c.current_thrd->Some_0) { kernel_thread_projection_at(krnl, c.current_thrd->Some_0); }
}

/// The thread quota wrapper's user-view facts are exactly the thread quota step on `pre`/`post`.
pub(super) proof fn return_thread_quota_2m_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, return_amount: usize)
    requires
        kernel_u_thread2process_quota_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, return_amount as int, PageSize::SZ2m),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& !pre.prc_mp.spec_index(prc_ptr).being_killed
            &&& pre.prc_mp.spec_index(prc_ptr).quota_2m + return_amount as int <= usize::MAX
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& pre.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
            &&& !pre.thrd_mp.spec_index(thrd_ptr).being_killed
            &&& pre.thrd_mp.spec_index(thrd_ptr).quota_2m >= return_amount as int
            &&& return_amount > 0
        },
    ensures
        return_thread_quota_2m_step_pre(pre, cpu_id, return_amount),
        return_thread_quota_2m_step(pre, post, cpu_id, return_amount),
{ kernel_u_thread2process_quota_moved_implies_sized_quota_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, return_amount as int, PageSize::SZ2m); reveal(return_thread_quota_2m_step_pre); }

/// The one step pushed since `before` is the complete successful trace.
pub(super) proof fn return_thread_quota_2m_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        return_amount > 0,
        return_thread_quota_2m_step_pre(pre, cpu_id, return_amount),
        return_thread_quota_2m_step(pre, post, cpu_id, return_amount),
    ensures
        return_thread_quota_2m_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, return_amount, RetValueType::Success),
{ reveal(return_thread_quota_2m_syscall_trace); }

/// A rejected or zero-amount call records no step.
pub(super) proof fn return_thread_quota_2m_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success && return_amount > 0),
    ensures
        return_thread_quota_2m_syscall_trace(trace, pre, pre, cpu_id, return_amount, ret),
{ reveal(return_thread_quota_2m_syscall_trace); }
} // verus!
