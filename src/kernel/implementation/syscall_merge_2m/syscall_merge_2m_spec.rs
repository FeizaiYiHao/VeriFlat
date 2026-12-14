#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use crate::*;

verus! {
/// The results `syscall_merge_2m` may return from the state at entry, in the implementation's check order: Error for a `len`
/// whose 4K page count overflows, CpuIdle for a cpu that is not Running or that a killer has marked, a killed running thread, less
/// than 512 * `len` 4K quota of the thread, else `SuccessUsize` with any count up to `len`. The count is left open because it
/// depends on which free 4K pages form whole 2M pages, which U does not show.
pub open spec fn merge_2m_ret_allowed(pre: KernelU, cpu_id: CpuId, len: usize, ret: RetValueType) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    if len > usize::MAX / 512 { ret == RetValueType::Error }
    else if !(cpu.state is Running) || cpu.being_killed { ret == RetValueType::CpuIdle }
    else {
        let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
        if thread.being_killed { ret == RetValueType::ErrorThreadKilled }
        else if thread.quota_4k < 512 * len { ret == RetValueType::ErrorNoQuota }
        else { ret is SuccessUsize && ret->SuccessUsize_value <= len }
    }
}

/// The cpu runs a live thread that records no syscall progress, has at least 512 4K quota and has room for one more 2M quota;
/// the first step starts from the trap path with the cpu and the thread unlocked, a later one with both write-held by the cpu
/// inside its kernel step.
pub open spec fn merge_2m_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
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
    &&& thread.quota_4k >= 512
    &&& thread.quota_2m < usize::MAX
}

/// One merge step: the running thread trades 512 4K quota for one 2M quota; the step either leaves the cpu and the thread
/// write-held by this cpu inside its kernel step, or unlocks both and returns the cpu to its trap path.
pub open spec fn merge_2m_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let held = new_u.cpu_arr.spec_index(cpu_id as int).lock_state is WriteLocked;
    let lock = if held { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: lock, op: if held { CpuOpState::InStep } else { CpuOpState::Trap }, ..cpu }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: lock, quota_4k: (thread.quota_4k - 512) as usize, quota_2m: (thread.quota_2m + 1) as usize, ..thread }), ..old_u
    })
}

/// A successful merge records one merge step per merged 2M page, as many as the returned count (at most `len`); only the first
/// step starts with the cpu unlocked. Any other result records no step.
#[verifier::opaque]
pub open spec fn merge_2m_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, len: usize, ret: RetValueType) -> bool {
    if ret is SuccessUsize {
        &&& ret->SuccessUsize_value <= len
        &&& trace.len() == ret->SuccessUsize_value
        &&& forall|i: int| #![trigger trace.spec_index(i)] 0 <= i < trace.len() ==> {
            &&& merge_2m_step_pre(trace.spec_index(i).old_u, cpu_id)
            &&& merge_2m_step(trace.spec_index(i).old_u, trace.spec_index(i).new_u, cpu_id)
            &&& (trace.spec_index(i).old_u.cpu_arr.spec_index(cpu_id as int).lock_state is Unlocked) == (i == 0)
        }
    } else { trace.len() == 0 }
}


/// The result and the complete trace of `syscall_merge_2m`; it merges at most `n` blocks.
pub open spec fn merge_2m_syscall_spec(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, n: usize, ret: RetValueType) -> bool {
    &&& ret is SuccessUsize ==> ret->SuccessUsize_value <= n
    &&& merge_2m_syscall_trace(trace, cpu_id, n, ret)
    &&& merge_2m_ret_allowed(pre, cpu_id, n, ret)
}

/// What `syscall_merge_2m` ensures: `merge_2m_syscall_spec` on the projected entry state; on success the running thread and its
/// container exist at entry, the call returns the smaller of `n` and the complete 2M heads among `source_pages`, and for `n > 0`
/// the container's 4K allocator keeps that many fewer complete heads.
pub open spec fn merge_2m_syscall_ensures(pre: &KernelK, post: &KernelK, source_pages: Set<PagePtr>, trace: Seq<KernelStep>, cpu_id: CpuId, n: usize, ret: RetValueType) -> bool {
    let thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    &&& merge_2m_syscall_spec(kernel_k_to_kernel_u(*pre), trace, cpu_id, n, ret)
    &&& ret is SuccessUsize ==> pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
    &&& ret is SuccessUsize ==> pre.thrd_mp.dom().contains(thrd_ptr)
    &&& ret is SuccessUsize ==> pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn)
    &&& ret is SuccessUsize && n > 0 ==> {
        let ctn_ptr = pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
        let allc_ptr = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k;
        &&& post.allc_4k_mp.dom().contains(allc_ptr)
        &&& merge_2m_complete_heads(merge_2m_source_pages(post.allc_4k_mp.spec_index(allc_ptr))).len() + ret->SuccessUsize_value == merge_2m_complete_heads(source_pages).len()
    }
    &&& ret is SuccessUsize ==> ret->SuccessUsize_value == vstd::math::min(n as int, merge_2m_complete_heads(source_pages).len() as int)
}
}
