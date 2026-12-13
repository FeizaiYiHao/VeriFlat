use vstd::prelude::*;
use crate::*;
use super::syscall_cpu_hotplug_spec::*;
verus! {
/// Each return path's entry-state K facts give its value as the user-view result, and a successful call's read request bit as its pending flag.
pub(super) proof fn cpu_offline_request_result_from_k(krnl: &KernelK, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType, pending: bool)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, target_cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let ctn_ptr = cpu.view().view().owning_ctn;
            let t = krnl.cpu_arr.spec_index(target_cpu_id).view().view().view();
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed()
            &&& ret is ErrorCpuOwnerMismatch ==> t.owning_ctn != ctn_ptr
            &&& ret is ErrorCpuAlreadyOff ==> t.owning_ctn == ctn_ptr && t.state is Off
            &&& ret is Success ==> t.owning_ctn == ctn_ptr && !(t.state is Off)
            &&& ret is Success ==> krnl.ctn_mp.dom().contains(ctn_ptr) && pending == krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr)).flags.spec_index(target_cpu_id).view().view().requested
            &&& ret is CpuIdle || ret is ErrorCpuOwnerMismatch || ret is ErrorCpuAlreadyOff || ret is Success
        },
    ensures
        cpu_offline_request_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id) == ret,
        ret is Success ==> cpu_offline_request_pending(kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id) == pending,
{
    let ctn_ptr = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn;
    kernel_cpu_projection_at(krnl, cpu_id); kernel_cpu_projection_at(krnl, target_cpu_id);
    if krnl.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(krnl, ctn_ptr); }
    reveal(cpu_offline_requests_of);
}

/// The request wrapper's user-view facts are exactly the request step on `pre`/`post`.
pub(super) proof fn cpu_offline_request_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId)
    requires
        kernel_u_cpu_offline_request_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr[cpu_id as int].lock_state is Unlocked,
        pre.cpu_arr[cpu_id as int].state is Running,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked,
        pre.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        index_valid(NUM_CPUS, target_cpu_id),
        pre.cpu_arr[target_cpu_id as int].owning_ctn == ctn_ptr,
        !(pre.cpu_arr[target_cpu_id as int].state is Off),
        !pre.ctn_mp[ctn_ptr].cpu_offline_requests[target_cpu_id as int],
    ensures
        cpu_offline_request_step_pre(pre, cpu_id, target_cpu_id),
        cpu_offline_request_step(pre, post, cpu_id, target_cpu_id),
{ reveal(cpu_offline_request_step_pre); }

/// The one step pushed since `before` is the complete successful request trace.
pub(super) proof fn cpu_offline_request_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        !cpu_offline_request_pending(pre, cpu_id, target_cpu_id),
        cpu_offline_request_step_pre(pre, cpu_id, target_cpu_id),
        cpu_offline_request_step(pre, post, cpu_id, target_cpu_id),
    ensures
        cpu_offline_request_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, target_cpu_id, RetValueType::Success),
{ reveal(cpu_offline_request_syscall_trace); }

/// A rejected or already pending request records no step.
pub(super) proof fn cpu_offline_request_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success && !cpu_offline_request_pending(pre, cpu_id, target_cpu_id)),
    ensures
        cpu_offline_request_syscall_trace(trace, pre, pre, cpu_id, target_cpu_id, ret),
{ reveal(cpu_offline_request_syscall_trace); }

/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn cpu_online_result_from_k(krnl: &KernelK, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, target_cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let ctn_ptr = cpu.view().view().owning_ctn;
            let t = krnl.cpu_arr.spec_index(target_cpu_id).view().view().view();
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed()
            &&& ret is ErrorCpuOwnerMismatch ==> t.owning_ctn != ctn_ptr
            &&& ret is ErrorCpuNotOff ==> t.owning_ctn == ctn_ptr && !(t.state is Off)
            &&& ret is Success ==> t.owning_ctn == ctn_ptr && t.state is Off
            &&& ret is CpuIdle || ret is ErrorCpuOwnerMismatch || ret is ErrorCpuNotOff || ret is Success
        },
    ensures
        cpu_online_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id) == ret,
{ kernel_cpu_projection_at(krnl, cpu_id); kernel_cpu_projection_at(krnl, target_cpu_id); }

/// The online wrapper's user-view facts are exactly the online step on `pre`/`post`.
pub(super) proof fn cpu_online_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId)
    requires
        kernel_u_cpu_online_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr[cpu_id as int].lock_state is Unlocked,
        pre.cpu_arr[cpu_id as int].state is Running,
        pre.cpu_arr[target_cpu_id as int].lock_state is Unlocked,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked,
        pre.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr,
        index_valid(NUM_CPUS, target_cpu_id),
        pre.cpu_arr[target_cpu_id as int].owning_ctn == ctn_ptr,
        pre.cpu_arr[target_cpu_id as int].state is Off,
    ensures
        cpu_online_step_pre(pre, cpu_id, target_cpu_id),
        cpu_online_step(pre, post, cpu_id, target_cpu_id),
{ reveal(cpu_online_step_pre); }

/// The one step pushed since `before` is the complete successful online trace.
pub(super) proof fn cpu_online_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        cpu_online_step_pre(pre, cpu_id, target_cpu_id),
        cpu_online_step(pre, post, cpu_id, target_cpu_id),
    ensures
        cpu_online_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, target_cpu_id, RetValueType::Success),
{ reveal(cpu_online_syscall_trace); }

/// A rejected online call records no step.
pub(super) proof fn cpu_online_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success),
    ensures
        cpu_online_syscall_trace(trace, pre, pre, cpu_id, target_cpu_id, ret),
{ reveal(cpu_online_syscall_trace); }

/// Each return path's entry-state K facts give its value as the user-view result, and a successful call's read request bit as its pending flag.
pub(super) proof fn cpu_offline_request_child_result_from_k(krnl: &KernelK, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId, ret: RetValueType, pending: bool)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, target_cpu_id),
        cpu_array_wf(krnl.cpu_arr, krnl.dflt_pt.view()),
        process_cpu_wf(krnl.prc_mp, krnl.cpu_arr),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let caller = krnl.ctn_mp.spec_index(cpu.view().view().owning_ctn);
            let children = caller.view().children.view();
            let t = krnl.cpu_arr.spec_index(target_cpu_id).view().view().view();
            let conflict = caller.write_owner_u() is Some && caller.write_owner_u()->Some_0 < LockOwnerId::Some(cpu.view().view().prc_depth);
            let live = !caller.being_killed() && !conflict && !caller.view().zombie;
            let owned = child_idx < children.len() && t.owning_ctn == children[child_idx as int];
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && krnl.ctn_mp.dom().contains(cpu.view().view().owning_ctn)
            &&& ret is ErrorContainerKilled ==> caller.being_killed()
            &&& ret is ErrorContainerLockOrderConflict ==> !caller.being_killed() && conflict
            &&& ret is ErrorContainerZombie ==> !caller.being_killed() && !conflict && caller.view().zombie
            &&& ret is ErrorCpuOwnerMismatch ==> live && !owned
            &&& ret is ErrorCpuAlreadyOff ==> live && owned && t.state is Off
            &&& ret is Success ==> live && owned && !(t.state is Off)
            &&& ret is Success ==> krnl.ctn_mp.dom().contains(t.owning_ctn) && pending == krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(t.owning_ctn)).flags.spec_index(target_cpu_id).view().view().requested
            &&& ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict || ret is ErrorContainerZombie || ret is ErrorCpuOwnerMismatch || ret is ErrorCpuAlreadyOff || ret is Success
        },
    ensures
        cpu_offline_request_child_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, child_idx, target_cpu_id) == ret,
        ret is Success ==> cpu_offline_request_child_pending(kernel_k_to_kernel_u(*krnl), target_cpu_id) == pending,
{
    let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    let ctn_ptr = cpu.owning_ctn;
    kernel_cpu_projection_at(krnl, cpu_id); kernel_cpu_projection_at(krnl, target_cpu_id);
    if krnl.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(krnl, ctn_ptr); }
    cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
    if cpu.current_prc is Some { kernel_process_projection_at(krnl, cpu.current_prc->Some_0); }
    let t = krnl.cpu_arr.spec_index(target_cpu_id).view().view().view();
    if krnl.ctn_mp.dom().contains(t.owning_ctn) { kernel_container_projection_at(krnl, t.owning_ctn); }
    reveal(cpu_offline_requests_of);
}

/// The request wrapper's user-view facts on the child path are exactly the child request step on `pre`/`post`.
pub(super) proof fn cpu_offline_request_child_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId)
    requires
        kernel_u_cpu_offline_request_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr[cpu_id as int].lock_state is Unlocked,
        pre.cpu_arr[cpu_id as int].state is Running,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked,
        pre.cpu_arr[cpu_id as int].owning_ctn != ctn_ptr,
        pre.ctn_mp[pre.cpu_arr[cpu_id as int].owning_ctn].lock_state is Unlocked,
        pre.cpu_arr[cpu_id as int].owning_ctn != ctn_ptr ==> pre.ctn_mp[ctn_ptr].parent == Some(pre.cpu_arr[cpu_id as int].owning_ctn)
            && pre.ctn_mp.dom().contains(pre.cpu_arr[cpu_id as int].owning_ctn) && !pre.ctn_mp[pre.cpu_arr[cpu_id as int].owning_ctn].being_killed && !pre.ctn_mp[pre.cpu_arr[cpu_id as int].owning_ctn].zombie,
        index_valid(NUM_CPUS, target_cpu_id),
        pre.cpu_arr[target_cpu_id as int].owning_ctn == ctn_ptr,
        !(pre.cpu_arr[target_cpu_id as int].state is Off),
        !pre.ctn_mp[ctn_ptr].cpu_offline_requests[target_cpu_id as int],
    ensures
        cpu_offline_request_child_step_pre(pre, cpu_id, target_cpu_id),
        cpu_offline_request_child_step(pre, post, cpu_id, target_cpu_id),
{ reveal(cpu_offline_request_child_step_pre); }

/// The one step pushed since `before` is the complete successful child request trace.
pub(super) proof fn cpu_offline_request_child_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        !cpu_offline_request_child_pending(pre, target_cpu_id),
        cpu_offline_request_child_step_pre(pre, cpu_id, target_cpu_id),
        cpu_offline_request_child_step(pre, post, cpu_id, target_cpu_id),
    ensures
        cpu_offline_request_child_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, target_cpu_id, RetValueType::Success),
{ reveal(cpu_offline_request_child_syscall_trace); }

/// A rejected or already pending child request records no step.
pub(super) proof fn cpu_offline_request_child_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success && !cpu_offline_request_child_pending(pre, target_cpu_id)),
    ensures
        cpu_offline_request_child_syscall_trace(trace, pre, pre, cpu_id, target_cpu_id, ret),
{ reveal(cpu_offline_request_child_syscall_trace); }

/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn cpu_online_child_result_from_k(krnl: &KernelK, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, target_cpu_id),
        container_cpu_wf(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr),
        cpu_array_wf(krnl.cpu_arr, krnl.dflt_pt.view()),
        process_cpu_wf(krnl.prc_mp, krnl.cpu_arr),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let caller = krnl.ctn_mp.spec_index(cpu.view().view().owning_ctn);
            let children = caller.view().children.view();
            let child_set = krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(children[child_idx as int]).view_rodata().view().cpu_set).view().owned_cpus;
            let conflict = caller.write_owner_u() is Some && caller.write_owner_u()->Some_0 < LockOwnerId::Some(cpu.view().view().prc_depth);
            let live = !caller.being_killed() && !conflict && !caller.view().zombie;
            let owned = child_idx < children.len() && krnl.ctn_mp.dom().contains(children[child_idx as int]) && child_set.view().contains(target_cpu_id);
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && krnl.ctn_mp.dom().contains(cpu.view().view().owning_ctn)
            &&& ret is ErrorContainerKilled ==> caller.being_killed()
            &&& ret is ErrorContainerLockOrderConflict ==> !caller.being_killed() && conflict
            &&& ret is ErrorContainerZombie ==> !caller.being_killed() && !conflict && caller.view().zombie
            &&& ret is ErrorCpuOwnerMismatch ==> live && !owned
            &&& ret is ErrorCpuNotOff ==> live && owned && !child_set.off_view().contains(target_cpu_id)
            &&& ret is Success ==> live && owned && child_set.off_view().contains(target_cpu_id)
            &&& ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict || ret is ErrorContainerZombie || ret is ErrorCpuOwnerMismatch || ret is ErrorCpuNotOff || ret is Success
        },
    ensures
        cpu_online_child_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, child_idx, target_cpu_id) == ret,
{
    let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    let ctn_ptr = cpu.owning_ctn;
    reveal(container_cpu_wf); kernel_cpu_projection_at(krnl, cpu_id); kernel_cpu_projection_at(krnl, target_cpu_id);
    if krnl.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(krnl, ctn_ptr); }
    cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
    if cpu.current_prc is Some { kernel_process_projection_at(krnl, cpu.current_prc->Some_0); }
}

/// The online wrapper's user-view facts on the child path are exactly the child online step on `pre`/`post`.
pub(super) proof fn cpu_online_child_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId)
    requires
        kernel_u_cpu_online_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr[cpu_id as int].lock_state is Unlocked,
        pre.cpu_arr[cpu_id as int].state is Running,
        pre.cpu_arr[target_cpu_id as int].lock_state is Unlocked,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked,
        pre.cpu_arr[cpu_id as int].owning_ctn != ctn_ptr,
        pre.ctn_mp[pre.cpu_arr[cpu_id as int].owning_ctn].lock_state is Unlocked,
        pre.cpu_arr[cpu_id as int].owning_ctn != ctn_ptr ==> pre.ctn_mp[ctn_ptr].parent == Some(pre.cpu_arr[cpu_id as int].owning_ctn)
            && pre.ctn_mp.dom().contains(pre.cpu_arr[cpu_id as int].owning_ctn) && !pre.ctn_mp[pre.cpu_arr[cpu_id as int].owning_ctn].being_killed && !pre.ctn_mp[pre.cpu_arr[cpu_id as int].owning_ctn].zombie,
        index_valid(NUM_CPUS, target_cpu_id),
        pre.cpu_arr[target_cpu_id as int].owning_ctn == ctn_ptr,
        pre.cpu_arr[target_cpu_id as int].state is Off,
    ensures
        cpu_online_child_step_pre(pre, cpu_id, target_cpu_id),
        cpu_online_child_step(pre, post, cpu_id, target_cpu_id),
{ reveal(cpu_online_child_step_pre); }

/// The one step pushed since `before` is the complete successful child online trace.
pub(super) proof fn cpu_online_child_trace_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        cpu_online_child_step_pre(pre, cpu_id, target_cpu_id),
        cpu_online_child_step(pre, post, cpu_id, target_cpu_id),
    ensures
        cpu_online_child_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, target_cpu_id, RetValueType::Success),
{ reveal(cpu_online_child_syscall_trace); }

/// A rejected child online call records no step.
pub(super) proof fn cpu_online_child_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is Success),
    ensures
        cpu_online_child_syscall_trace(trace, pre, pre, cpu_id, target_cpu_id, ret),
{ reveal(cpu_online_child_syscall_trace); }
} // verus!
