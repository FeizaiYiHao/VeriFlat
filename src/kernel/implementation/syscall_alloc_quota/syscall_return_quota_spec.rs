use vstd::prelude::*;
use crate::*;

verus! {
/// The result of `syscall_return_quota_4k`, in the implementation's check order: from the state at entry `pre`, a cpu no
/// longer Running or marked by a killer, a killed container, and a container write-held by a live owner below the running
/// process's depth; from `mid`, the state the call's second section starts from once its container lock step holds the
/// container, a zombie container, a killed process, and too little process 4K quota.
pub open spec fn return_quota_4k_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, return_amount: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let process = pre.prc_mp.spec_index(cpu.current_prc->Some_0);
    let held_container = mid.ctn_mp.spec_index(cpu.owning_ctn);
    let mid_process = mid.prc_mp.spec_index(cpu.current_prc->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if container.being_killed { RetValueType::ErrorContainerKilled }
    else if container.write_owner is Some && container.write_owner->Some_0 < LockOwnerId::Some(process.depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_container.zombie { RetValueType::ErrorContainerZombie }
    else if mid_process.being_killed { RetValueType::ErrorProcessKilled }
    else if mid_process.quota_4k < return_amount { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu and its container are held by the cpu since the container lock step, and not the thread it runs; the container is
/// alive, the running process is unlocked and alive, and `return_amount` 4K quota can move from the process back to the container without
/// overflow.
#[verifier::opaque]
pub open spec fn return_quota_4k_step_pre(old_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let ctn_ptr = cpu.owning_ctn;
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu_thread_not_held(old_u, cpu_id)
    &&& cpu.state is Running
    &&& !old_u.ctn_mp.spec_index(ctn_ptr).being_killed
    &&& !old_u.ctn_mp.spec_index(ctn_ptr).zombie
    &&& old_u.ctn_mp.spec_index(ctn_ptr).quota_4k + return_amount <= usize::MAX
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
    &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
    &&& old_u.prc_mp.spec_index(prc_ptr).quota_4k >= return_amount
    &&& return_amount > 0
}

/// The cpu and its container are released, the running process's 4K quota decreases by `return_amount`, and its container's
/// increases by it.
pub open spec fn return_quota_4k_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    kernel_u_process2container_quota_4k_moved(cpu_and_container_unlocked(old_u, cpu_id), new_u, cpu_id, cpu.current_prc->Some_0, cpu.owning_ctn, return_amount as int)
}
/// Complete trace of the call: a rejection at the cpu or the container records no step and leaves the state unchanged;
/// otherwise the container lock step, then the quota step when the call succeeds with a nonzero `return_amount`, or else the
/// release step.
#[verifier::opaque]
pub open spec fn return_quota_4k_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    if ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        let last = trace.spec_index(1);
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& last.new_u == post
        &&& if ret is Success && return_amount > 0 {
            &&& return_quota_4k_step_pre(last.old_u, cpu_id, return_amount)
            &&& return_quota_4k_step(last.old_u, post, cpu_id, return_amount)
        } else {
            &&& container_release_step_pre(last.old_u, cpu_id)
            &&& container_release_step(last.old_u, post, cpu_id)
        }
    }
}

/// The result of `syscall_return_thread_quota_4k` from the state at entry, in the implementation's check order:
/// a cpu no longer Running or marked by a killer, a killed process or thread, and too little thread 4K quota.
pub open spec fn return_thread_quota_4k_syscall_result(pre: KernelU, cpu_id: CpuId, return_amount: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let process = pre.prc_mp.spec_index(cpu.current_prc->Some_0);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if process.being_killed { RetValueType::ErrorProcessKilled }
    else if thread.being_killed { RetValueType::ErrorThreadKilled }
    else if thread.quota_4k < return_amount { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu, its running process, and its running thread are unlocked, exist, are alive, and can move
/// `return_amount` 4K quota from the thread back to the process without overflow.
#[verifier::opaque]
pub open spec fn return_thread_quota_4k_step_pre(old_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& cpu.state is Running
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
    &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
    &&& old_u.prc_mp.spec_index(prc_ptr).quota_4k + return_amount <= usize::MAX
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& old_u.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
    &&& !old_u.thrd_mp.spec_index(thrd_ptr).being_killed
    &&& old_u.thrd_mp.spec_index(thrd_ptr).quota_4k >= return_amount
    &&& return_amount > 0
}

/// The running thread's 4K quota decreases by `return_amount` and its process's increases by it.
pub open spec fn return_thread_quota_4k_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    kernel_u_thread2process_quota_4k_moved(old_u, new_u, cpu_id, cpu.current_prc->Some_0, cpu.current_thrd->Some_0, return_amount as int)
}
/// Complete trace of the call: one quota step when it succeeds with a nonzero `return_amount`; a rejection or a zero amount records
/// no step and leaves the state unchanged.
#[verifier::opaque]
pub open spec fn return_thread_quota_4k_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    if ret is Success && return_amount > 0 {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& return_thread_quota_4k_step_pre(pre, cpu_id, return_amount)
        &&& return_thread_quota_4k_step(pre, post, cpu_id, return_amount)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result of `syscall_return_quota_2m`, in the implementation's check order: from the state at entry `pre`, a cpu no
/// longer Running or marked by a killer, a killed container, and a container write-held by a live owner below the running
/// process's depth; from `mid`, the state the call's second section starts from once its container lock step holds the
/// container, a zombie container, a killed process, and too little process 2M quota.
pub open spec fn return_quota_2m_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, return_amount: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let process = pre.prc_mp.spec_index(cpu.current_prc->Some_0);
    let held_container = mid.ctn_mp.spec_index(cpu.owning_ctn);
    let mid_process = mid.prc_mp.spec_index(cpu.current_prc->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if container.being_killed { RetValueType::ErrorContainerKilled }
    else if container.write_owner is Some && container.write_owner->Some_0 < LockOwnerId::Some(process.depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if held_container.zombie { RetValueType::ErrorContainerZombie }
    else if mid_process.being_killed { RetValueType::ErrorProcessKilled }
    else if mid_process.quota_2m < return_amount { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu and its container are held by the cpu since the container lock step, and not the thread it runs; the container is
/// alive, the running process is unlocked and alive, and `return_amount` 2M quota can move from the process back to the container without
/// overflow.
#[verifier::opaque]
pub open spec fn return_quota_2m_step_pre(old_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let ctn_ptr = cpu.owning_ctn;
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& cpu_thread_not_held(old_u, cpu_id)
    &&& cpu.state is Running
    &&& !old_u.ctn_mp.spec_index(ctn_ptr).being_killed
    &&& !old_u.ctn_mp.spec_index(ctn_ptr).zombie
    &&& old_u.ctn_mp.spec_index(ctn_ptr).quota_2m + return_amount <= usize::MAX
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
    &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
    &&& old_u.prc_mp.spec_index(prc_ptr).quota_2m >= return_amount
    &&& return_amount > 0
}

/// The cpu and its container are released, the running process's 2M quota decreases by `return_amount`, and its container's
/// increases by it.
pub open spec fn return_quota_2m_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    kernel_u_process2container_quota_2m_moved(cpu_and_container_unlocked(old_u, cpu_id), new_u, cpu_id, cpu.current_prc->Some_0, cpu.owning_ctn, return_amount as int)
}
/// Complete trace of the call: a rejection at the cpu or the container records no step and leaves the state unchanged;
/// otherwise the container lock step, then the quota step when the call succeeds with a nonzero `return_amount`, or else the
/// release step.
#[verifier::opaque]
pub open spec fn return_quota_2m_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    if ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict {
        &&& trace.len() == 0
        &&& post == pre
    } else {
        let last = trace.spec_index(1);
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& last.new_u == post
        &&& if ret is Success && return_amount > 0 {
            &&& return_quota_2m_step_pre(last.old_u, cpu_id, return_amount)
            &&& return_quota_2m_step(last.old_u, post, cpu_id, return_amount)
        } else {
            &&& container_release_step_pre(last.old_u, cpu_id)
            &&& container_release_step(last.old_u, post, cpu_id)
        }
    }
}

/// The result of `syscall_return_thread_quota_2m` from the state at entry, in the implementation's check order:
/// a cpu no longer Running or marked by a killer, a killed process or thread, and too little thread 2M quota.
pub open spec fn return_thread_quota_2m_syscall_result(pre: KernelU, cpu_id: CpuId, return_amount: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let process = pre.prc_mp.spec_index(cpu.current_prc->Some_0);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if process.being_killed { RetValueType::ErrorProcessKilled }
    else if thread.being_killed { RetValueType::ErrorThreadKilled }
    else if thread.quota_2m < return_amount { RetValueType::ErrorNoQuota }
    else { RetValueType::Success }
}

/// The cpu, its running process, and its running thread are unlocked, exist, are alive, and can move
/// `return_amount` 2M quota from the thread back to the process without overflow.
#[verifier::opaque]
pub open spec fn return_thread_quota_2m_step_pre(old_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& cpu.state is Running
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
    &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
    &&& old_u.prc_mp.spec_index(prc_ptr).quota_2m + return_amount <= usize::MAX
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& old_u.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
    &&& !old_u.thrd_mp.spec_index(thrd_ptr).being_killed
    &&& old_u.thrd_mp.spec_index(thrd_ptr).quota_2m >= return_amount
    &&& return_amount > 0
}

/// The running thread's 2M quota decreases by `return_amount` and its process's increases by it.
pub open spec fn return_thread_quota_2m_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    kernel_u_thread2process_quota_2m_moved(old_u, new_u, cpu_id, cpu.current_prc->Some_0, cpu.current_thrd->Some_0, return_amount as int)
}
/// Complete trace of the call: one quota step when it succeeds with a nonzero `return_amount`; a rejection or a zero amount records
/// no step and leaves the state unchanged.
#[verifier::opaque]
pub open spec fn return_thread_quota_2m_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    if ret is Success && return_amount > 0 {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& return_thread_quota_2m_step_pre(pre, cpu_id, return_amount)
        &&& return_thread_quota_2m_step(pre, post, cpu_id, return_amount)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result and the complete trace of `syscall_return_quota_4k`.
pub open spec fn return_quota_4k_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    &&& return_quota_4k_syscall_trace(trace, pre, post, cpu_id, return_amount, ret)
    &&& ret == return_quota_4k_syscall_result(pre, second_section_state(trace, pre), cpu_id, return_amount)
}

/// The result and the complete trace of `syscall_return_thread_quota_4k`.
pub open spec fn return_thread_quota_4k_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    &&& return_thread_quota_4k_syscall_trace(trace, pre, post, cpu_id, return_amount, ret)
    &&& ret == return_thread_quota_4k_syscall_result(pre, cpu_id, return_amount)
}

/// The result and the complete trace of `syscall_return_quota_2m`.
pub open spec fn return_quota_2m_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    &&& return_quota_2m_syscall_trace(trace, pre, post, cpu_id, return_amount, ret)
    &&& ret == return_quota_2m_syscall_result(pre, second_section_state(trace, pre), cpu_id, return_amount)
}

/// The result and the complete trace of `syscall_return_thread_quota_2m`.
pub open spec fn return_thread_quota_2m_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, return_amount: usize, ret: RetValueType) -> bool {
    &&& return_thread_quota_2m_syscall_trace(trace, pre, post, cpu_id, return_amount, ret)
    &&& ret == return_thread_quota_2m_syscall_result(pre, cpu_id, return_amount)
}
} // verus!
