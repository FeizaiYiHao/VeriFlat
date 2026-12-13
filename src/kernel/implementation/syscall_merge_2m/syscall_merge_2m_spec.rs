#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use crate::*;

verus! {
/// Result relation: physical fragmentation is deliberately absent from U.
pub open spec fn merge_2m_ret_allowed(pre: KernelU, cpu_id: CpuId, len: usize, ret: RetValueType) -> bool {
    let cpu = pre.cpu_array.spec_index(cpu_id as int);
    if len > usize::MAX / 512 { ret == RetValueType::Error }
    else if !(cpu.state is Running) || cpu.killed { ret == RetValueType::CpuIdle }
    else {
        let thread = pre.thread_map.spec_index(cpu.current_thread->Some_0);
        if thread.killed { ret == RetValueType::ErrorThreadKilled }
        else if thread.quota_4k < 512 * len { ret == RetValueType::ErrorNoQuota }
        else { ret is SuccessUsize && ret->SuccessUsize_value <= len }
    }
}

/// A concrete quota exchange on the running thread, which records no progress: the first section starts from the trap
/// path with the cpu and thread unlocked, a later one with both write-held by the cpu.
pub open spec fn merge_2m_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let thread = old_u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& !cpu.killed
    &&& cpu.current_thread is Some
    &&& old_u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& !thread.killed
    &&& thread.syscall_progress is None
    &&& if cpu.lock_state is Unlocked { cpu.op is Trap && thread.lock_state is Unlocked }
        else { cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && cpu.op is InStep && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) }
    &&& thread.quota_4k >= 512
    &&& thread.quota_2m < usize::MAX
}

/// Each section keeps the cpu and thread write-held inside the kernel step, or releases both and returns the cpu to its
/// trap path.
pub open spec fn merge_2m_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0;
    let thread = old_u.thread_map.spec_index(thrd_ptr);
    let cpu = old_u.cpu_array.spec_index(cpu_id as int);
    let held = new_u.cpu_array.spec_index(cpu_id as int).lock_state is WriteLocked;
    let lock = if held { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
    new_u == (KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: lock, op: if held { CpuOpState::InStep } else { CpuOpState::Trap }, ..cpu }),
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: lock, quota_4k: (thread.quota_4k - 512) as usize, quota_2m: (thread.quota_2m + 1) as usize, ..thread }), ..old_u
    })
}

/// Every recorded section converts one block; only the first section starts with the cpu unlocked, so every section but
/// the last keeps the cpu write-held, and the final section also releases the sources, CPU, and thread.
#[verifier::opaque]
pub open spec fn merge_2m_syscall_trace(trace: Seq<KernelStep>, cpu_id: CpuId, len: usize, ret: RetValueType) -> bool {
    if ret is SuccessUsize {
        &&& ret->SuccessUsize_value <= len
        &&& trace.len() == ret->SuccessUsize_value
        &&& forall|i: int| #![trigger trace.spec_index(i)] 0 <= i < trace.len() ==> {
            &&& merge_2m_step_pre(trace.spec_index(i).old_u, cpu_id)
            &&& merge_2m_step(trace.spec_index(i).old_u, trace.spec_index(i).new_u, cpu_id)
            &&& (trace.spec_index(i).old_u.cpu_array.spec_index(cpu_id as int).lock_state is Unlocked) == (i == 0)
        }
    } else { trace.len() == 0 }
}


/// The syscall result and recorded user-visible steps.
pub open spec fn merge_2m_syscall_spec(pre: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, n: usize, ret: RetValueType) -> bool {
    &&& ret is SuccessUsize ==> ret->SuccessUsize_value <= n
    &&& merge_2m_syscall_trace(trace, cpu_id, n, ret)
    &&& merge_2m_ret_allowed(pre, cpu_id, n, ret)
}

/// The user-visible behavior and the concrete kernel guarantees.
pub open spec fn merge_2m_syscall_post(pre: &KernelK, post: &KernelK, source_pages: Set<PagePtr>, trace: Seq<KernelStep>, cpu_id: CpuId, n: usize, ret: RetValueType) -> bool {
    &&& merge_2m_syscall_spec(kernel_k_to_kernel_u(*pre), trace, cpu_id, n, ret)
    &&& ret is SuccessUsize ==> pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread is Some
    &&& ret is SuccessUsize ==> pre.thrd_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0)
    &&& ret is SuccessUsize ==> pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().owning_container)
    &&& ret is SuccessUsize && n > 0 ==> {
        let thread = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
        let owner = pre.thrd_mp.spec_index(thread).view().owning_container;
        let allocator = pre.ctn_mp.spec_index(owner).view_rodata().view().allocator_ptr_4k;
        &&& post.allc_4k_mp.dom().contains(allocator)
        &&& merge_2m_complete_heads(merge_2m_source_pages(post.allc_4k_mp.spec_index(allocator))).len() + ret->SuccessUsize_value == merge_2m_complete_heads(source_pages).len()
    }
    &&& ret is SuccessUsize ==> ret->SuccessUsize_value == vstd::math::min(n as int, merge_2m_complete_heads(source_pages).len() as int)
}
}
