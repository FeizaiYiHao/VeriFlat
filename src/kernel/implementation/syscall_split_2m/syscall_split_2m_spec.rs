#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use crate::*;

verus! {
/// `ret` is the result of `syscall_split_2m` from the state at entry, in the implementation's check order: a `len` above
/// `usize::MAX / 512`, a cpu no longer Running or marked by a killer, a killed running thread, and less than `len` 2M quota;
/// otherwise `SuccessUsize` with value `len`.
pub open spec fn split_2m_ret_allowed(pre: KernelU, cpu_id: CpuId, len: usize, ret: RetValueType) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    if len > usize::MAX / 512 { ret == RetValueType::Error }
    else if !(cpu.state is Running) || cpu.being_killed { ret == RetValueType::CpuIdle }
    else {
        let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
        if thread.being_killed { ret == RetValueType::ErrorThreadKilled }
        else if thread.quota_2m < len { ret == RetValueType::ErrorNoQuota }
        else { ret == RetValueType::SuccessUsize { value: len } }
    }
}

/// The cpu runs a live thread that records no syscall progress, has at least one 2M quota and has room for 512 more 4K quota;
/// the first step starts from the trap path with the cpu and the thread unlocked, a later one with both write-held by the cpu
/// inside its kernel step.
pub open spec fn split_2m_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& !cpu.being_killed
    &&& cpu.current_thrd is Some
    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
    &&& !thread.being_killed
    &&& thread.syscall_progress is None
    &&& if cpu.lock_state is Unlocked { cpu.op is Trap && thread.lock_state is Unlocked }
        else { cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && cpu.op is InStep && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) }
    &&& thread.quota_2m > 0
    &&& thread.quota_4k <= usize::MAX - 512
}

/// One step turns one 2M quota of the running thread into 512 4K quota, and either leaves the cpu and the thread write-held by
/// the cpu inside its kernel step or unlocks both and returns the cpu to its trap path.
pub open spec fn split_2m_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let held = new_u.cpu_arr.spec_index(cpu_id as int).lock_state is WriteLocked;
    let lock = if held { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: lock, op: if held { CpuOpState::InStep } else { CpuOpState::Trap }, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: lock, quota_4k: (thread.quota_4k + 512) as usize, quota_2m: (thread.quota_2m - 1) as usize, ..thread }), ..old_u
    })
}

/// A successful call records exactly as many steps as the count it returns, at most `len`; each step exchanges one 2M quota,
/// and only the first starts with the cpu unlocked. Any other result records no step.
#[verifier::opaque]
pub open spec fn split_2m_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, len: usize, ret: RetValueType) -> bool {
    if ret is SuccessUsize {
        &&& ret->SuccessUsize_value <= len
        &&& trace.len() == ret->SuccessUsize_value
        &&& forall|i: int| #![trigger trace.spec_index(i)] 0 <= i < trace.len() ==> {
            &&& split_2m_step_pre(trace.spec_index(i).old_u, cpu_id)
            &&& split_2m_step(trace.spec_index(i).old_u, trace.spec_index(i).new_u, cpu_id)
            &&& (trace.spec_index(i).old_u.cpu_arr.spec_index(cpu_id as int).lock_state is Unlocked) == (i == 0)
        }
    } else { trace.len() == 0 }
}


/// The result and the complete trace of `syscall_split_2m`; on success it splits `n` blocks.
pub open spec fn split_2m_syscall_spec(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, n: usize, ret: RetValueType) -> bool {
    &&& ret is SuccessUsize ==> ret->SuccessUsize_value == n
    &&& split_2m_syscall_trace(trace, cpu_id, n, ret)
    &&& split_2m_ret_allowed(pre, cpu_id, n, ret)
}

/// What `syscall_split_2m` ensures: `split_2m_syscall_spec` on the projected entry state; on success the running thread and its
/// container exist at entry.
pub open spec fn split_2m_syscall_ensures(pre: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, n: usize, ret: RetValueType) -> bool {
    let thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    &&& split_2m_syscall_spec(kernel_k_to_kernel_u(*pre), trace, cpu_id, n, ret)
    &&& ret is SuccessUsize ==> pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
    &&& ret is SuccessUsize ==> pre.thrd_mp.dom().contains(thrd_ptr)
    &&& ret is SuccessUsize ==> pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn)
}
}
