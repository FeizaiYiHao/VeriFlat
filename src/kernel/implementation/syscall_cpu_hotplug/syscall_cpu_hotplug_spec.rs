use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `syscall_cpu_offline_request` from the state at entry: `target_cpu_id` must be a cpu of the
/// caller's container that is not Off. A request already pending succeeds without a step.
/// A cpu no longer Running or marked by a killer returns CpuIdle after the argument checks.
pub open spec fn cpu_offline_request_syscall_result(pre: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    if !index_valid(NUM_CPUS, target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
    else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if pre.cpu_arr.spec_index(target_cpu_id as int).owning_ctn != cpu.owning_ctn { RetValueType::ErrorCpuOwnerMismatch }
    else if pre.cpu_arr.spec_index(target_cpu_id as int).state is Off { RetValueType::ErrorCpuAlreadyOff }
    else { RetValueType::Success }
}

/// The request bit of `target_cpu_id` in the caller's container is already set at entry, so a successful call records no step.
pub open spec fn cpu_offline_request_pending(u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    u.ctn_mp.spec_index(u.cpu_arr.spec_index(cpu_id as int).owning_ctn).cpu_offline_requests.spec_index(target_cpu_id as int)
}

/// The cpu and its container's cpu-set lock are unlocked; `target_cpu_id` is a non-Off cpu of that container
/// with no pending request.
#[verifier::opaque]
pub open spec fn cpu_offline_request_step_pre(old_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let container = old_u.ctn_mp.spec_index(ctn_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& cpu.state is Running
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& container.cpu_set_lock is Unlocked
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.cpu_arr.spec_index(target_cpu_id as int).owning_ctn == ctn_ptr
    &&& !(old_u.cpu_arr.spec_index(target_cpu_id as int).state is Off)
    &&& !container.cpu_offline_requests.spec_index(target_cpu_id as int)
}

/// The caller container's request bit for `target_cpu_id` is set.
pub open spec fn cpu_offline_request_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    kernel_u_cpu_offline_request_changed(old_u, new_u, cpu_id, old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn, target_cpu_id)
}

/// Complete trace of the call; rejections and an already pending request stutter.
#[verifier::opaque]
pub open spec fn cpu_offline_request_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    if ret is Success && !cpu_offline_request_pending(pre, cpu_id, target_cpu_id) {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& cpu_offline_request_step_pre(pre, cpu_id, target_cpu_id)
        &&& cpu_offline_request_step(pre, post, cpu_id, target_cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result of `syscall_cpu_online` from the state at entry: `target_cpu_id` must be an Off cpu of the
/// caller's container.
/// A cpu no longer Running or marked by a killer returns CpuIdle after the argument checks.
pub open spec fn cpu_online_syscall_result(pre: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    if !index_valid(NUM_CPUS, target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
    else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if pre.cpu_arr.spec_index(target_cpu_id as int).owning_ctn != cpu.owning_ctn { RetValueType::ErrorCpuOwnerMismatch }
    else if !(pre.cpu_arr.spec_index(target_cpu_id as int).state is Off) { RetValueType::ErrorCpuNotOff }
    else { RetValueType::Success }
}

/// The cpu, its container's cpu-set lock, and `target_cpu_id` are unlocked; `target_cpu_id` is an Off cpu of that container.
#[verifier::opaque]
pub open spec fn cpu_online_step_pre(old_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let ctn_ptr = cpu.owning_ctn;
    let target_cpu = old_u.cpu_arr.spec_index(target_cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& cpu.state is Running
    &&& old_u.ctn_mp.dom().contains(ctn_ptr)
    &&& old_u.ctn_mp.spec_index(ctn_ptr).cpu_set_lock is Unlocked
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& target_cpu.lock_state is Unlocked
    &&& target_cpu.owning_ctn == ctn_ptr
    &&& target_cpu.state is Off
}

/// `target_cpu_id` becomes Idle.
pub open spec fn cpu_online_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    kernel_u_cpu_online_changed(old_u, new_u, cpu_id, old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn, target_cpu_id)
}

/// Complete trace of the call; rejections stutter.
#[verifier::opaque]
pub open spec fn cpu_online_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    if ret is Success {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& cpu_online_step_pre(pre, cpu_id, target_cpu_id)
        &&& cpu_online_step(pre, post, cpu_id, target_cpu_id)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result of `syscall_cpu_offline_request_child`, in the implementation's check order: from the state at entry `pre`, an
/// out-of-range `target_cpu_id`, a cpu no longer Running or marked by a killer, a killed caller's container, and the caller's
/// container write-held under an owner ordered below the caller's process depth (a lock-order conflict); from `mid`, the state
/// the call's second section starts from once its container lock step holds the caller's container, a zombie caller's container,
/// and `target_cpu_id` not a cpu of its `child_idx`-th child or already Off. A request already pending succeeds without changing
/// the request bit.
pub open spec fn cpu_offline_request_child_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let caller_container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let held_caller = mid.ctn_mp.spec_index(cpu.owning_ctn);
    if !index_valid(NUM_CPUS, target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
    else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if caller_container.being_killed { RetValueType::ErrorContainerKilled }
    else if caller_container.write_owner is Some && caller_container.write_owner->Some_0 < LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_caller.zombie { RetValueType::ErrorContainerZombie }
    else if child_idx >= held_caller.children.len()
        || mid.cpu_arr.spec_index(target_cpu_id as int).owning_ctn != held_caller.children.spec_index(child_idx as int) { RetValueType::ErrorCpuOwnerMismatch }
    else if mid.cpu_arr.spec_index(target_cpu_id as int).state is Off { RetValueType::ErrorCpuAlreadyOff }
    else { RetValueType::Success }
}

/// The request bit of `target_cpu_id` in its owning container is set in `u`, so the child call records no request step.
pub open spec fn cpu_offline_request_child_pending(u: KernelU, target_cpu_id: CpuId) -> bool {
    u.ctn_mp.spec_index(u.cpu_arr.spec_index(target_cpu_id as int).owning_ctn).cpu_offline_requests.spec_index(target_cpu_id as int)
}

/// The cpu and the caller's container are held by the cpu since the container lock step, and not the thread it runs; the
/// caller's container is alive and not a zombie, the cpu-set lock of `target_cpu_id`'s container, a direct child of the caller's, is unlocked, and
/// `target_cpu_id` is a non-Off cpu with no pending request.
#[verifier::opaque]
pub open spec fn cpu_offline_request_child_step_pre(old_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let child_ctn_ptr = old_u.cpu_arr.spec_index(target_cpu_id as int).owning_ctn;
    let caller_container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    let child_container = old_u.ctn_mp.spec_index(child_ctn_ptr);
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu_thread_not_held(old_u, cpu_id)
    &&& cpu.state is Running
    &&& !caller_container.being_killed
    &&& !caller_container.zombie
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& child_container.parent == Some(cpu.owning_ctn)
    &&& child_container.cpu_set_lock is Unlocked
    &&& !(old_u.cpu_arr.spec_index(target_cpu_id as int).state is Off)
    &&& !child_container.cpu_offline_requests.spec_index(target_cpu_id as int)
}

/// The cpu and the caller's container are released and the request bit of `target_cpu_id` in its owning container, a direct
/// child of the caller's, is set.
pub open spec fn cpu_offline_request_child_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    kernel_u_cpu_offline_request_changed(cpu_and_container_unlocked(old_u, cpu_id), new_u, cpu_id, old_u.cpu_arr.spec_index(target_cpu_id as int).owning_ctn, target_cpu_id)
}

/// Complete trace of the child call: an out-of-range target or a rejection at the cpu or the caller's container records no step
/// and leaves the state unchanged; otherwise the container lock step, then the request step when the call succeeds and the
/// request is not already pending, or else the release step.
#[verifier::opaque]
pub open spec fn cpu_offline_request_child_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    if !index_valid(NUM_CPUS, target_cpu_id) || ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        let last = trace.spec_index(1);
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& last.new_u == post
        &&& if ret is Success && !cpu_offline_request_child_pending(last.old_u, target_cpu_id) {
            &&& cpu_offline_request_child_step_pre(last.old_u, cpu_id, target_cpu_id)
            &&& cpu_offline_request_child_step(last.old_u, post, cpu_id, target_cpu_id)
        } else {
            &&& container_release_step_pre(last.old_u, cpu_id)
            &&& container_release_step(last.old_u, post, cpu_id)
        }
    }
}

/// The result of `syscall_cpu_online_child`, in the implementation's check order: from the state at entry `pre`, an
/// out-of-range `target_cpu_id`, a cpu no longer Running or marked by a killer, a killed caller's container, and the caller's
/// container write-held under an owner ordered below the caller's process depth (a lock-order conflict); from `mid`, the state
/// the call's second section starts from once its container lock step holds the caller's container, a zombie caller's container,
/// and `target_cpu_id` not a cpu of its `child_idx`-th child or not Off.
pub open spec fn cpu_online_child_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let caller_container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let held_caller = mid.ctn_mp.spec_index(cpu.owning_ctn);
    if !index_valid(NUM_CPUS, target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
    else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if caller_container.being_killed { RetValueType::ErrorContainerKilled }
    else if caller_container.write_owner is Some && caller_container.write_owner->Some_0 < LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_caller.zombie { RetValueType::ErrorContainerZombie }
    else if child_idx >= held_caller.children.len()
        || mid.cpu_arr.spec_index(target_cpu_id as int).owning_ctn != held_caller.children.spec_index(child_idx as int) { RetValueType::ErrorCpuOwnerMismatch }
    else if !(mid.cpu_arr.spec_index(target_cpu_id as int).state is Off) { RetValueType::ErrorCpuNotOff }
    else { RetValueType::Success }
}

/// The cpu and the caller's container are held by the cpu since the container lock step, and not the thread it runs; the
/// caller's container is alive and not a zombie, the cpu-set lock of `target_cpu_id`'s container, a direct child of the caller's, and `target_cpu_id` are
/// unlocked, and `target_cpu_id` is Off.
#[verifier::opaque]
pub open spec fn cpu_online_child_step_pre(old_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let target_cpu = old_u.cpu_arr.spec_index(target_cpu_id as int);
    let child_ctn_ptr = target_cpu.owning_ctn;
    let caller_container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu_thread_not_held(old_u, cpu_id)
    &&& cpu.state is Running
    &&& !caller_container.being_killed
    &&& !caller_container.zombie
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& old_u.ctn_mp.spec_index(child_ctn_ptr).parent == Some(cpu.owning_ctn)
    &&& old_u.ctn_mp.spec_index(child_ctn_ptr).cpu_set_lock is Unlocked
    &&& target_cpu.lock_state is Unlocked
    &&& target_cpu.state is Off
}

/// The cpu and the caller's container are released and `target_cpu_id`, an Off cpu of a direct child of the caller's container,
/// becomes Idle.
pub open spec fn cpu_online_child_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target_cpu_id: CpuId) -> bool {
    kernel_u_cpu_online_changed(cpu_and_container_unlocked(old_u, cpu_id), new_u, cpu_id, old_u.cpu_arr.spec_index(target_cpu_id as int).owning_ctn, target_cpu_id)
}

/// Complete trace of the child call: an out-of-range target or a rejection at the cpu or the caller's container records no step
/// and leaves the state unchanged; otherwise the container lock step, then the online step when the call succeeds, or else the
/// release step.
#[verifier::opaque]
pub open spec fn cpu_online_child_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    if !index_valid(NUM_CPUS, target_cpu_id) || ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        let last = trace.spec_index(1);
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& last.new_u == post
        &&& if ret is Success {
            &&& cpu_online_child_step_pre(last.old_u, cpu_id, target_cpu_id)
            &&& cpu_online_child_step(last.old_u, post, cpu_id, target_cpu_id)
        } else {
            &&& container_release_step_pre(last.old_u, cpu_id)
            &&& container_release_step(last.old_u, post, cpu_id)
        }
    }
}

/// The result and the complete trace of `syscall_cpu_offline_request`.
pub open spec fn cpu_offline_request_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    &&& cpu_offline_request_syscall_trace(trace, pre, post, cpu_id, target_cpu_id, ret)
    &&& ret == cpu_offline_request_syscall_result(pre, cpu_id, target_cpu_id)
}

/// The result and the complete trace of `syscall_cpu_online`.
pub open spec fn cpu_online_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    &&& cpu_online_syscall_trace(trace, pre, post, cpu_id, target_cpu_id, ret)
    &&& ret == cpu_online_syscall_result(pre, cpu_id, target_cpu_id)
}

/// The result and the complete trace of `syscall_cpu_offline_request_child`.
pub open spec fn cpu_offline_request_child_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    &&& cpu_offline_request_child_syscall_trace(trace, pre, post, cpu_id, target_cpu_id, ret)
    &&& ret == cpu_offline_request_child_syscall_result(pre, second_section_state(trace, pre), cpu_id, child_idx, target_cpu_id)
}

/// The result and the complete trace of `syscall_cpu_online_child`.
pub open spec fn cpu_online_child_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId, ret: RetValueType) -> bool {
    &&& cpu_online_child_syscall_trace(trace, pre, post, cpu_id, target_cpu_id, ret)
    &&& ret == cpu_online_child_syscall_result(pre, second_section_state(trace, pre), cpu_id, child_idx, target_cpu_id)
}
} // verus!
