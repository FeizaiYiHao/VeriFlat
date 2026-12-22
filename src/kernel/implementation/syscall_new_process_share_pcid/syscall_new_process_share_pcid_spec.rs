use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_new_process::syscall_new_process_spec::{new_process_exit_step, new_process_exit_step_pre, new_process_publish_step, new_process_publish_step_pre};

verus! {
/// The result of `syscall_new_process_share_pcid` from the state at entry, in the implementation's check order: malformed
/// arguments, a cpu no longer Running or marked by a killer, a killed process or caller, too little caller 4K quota, and a range
/// below the first user L4 index or with a page that has no present 4K RAM leaf. There is no `ErrorNoPcid` case: the child takes
/// the calling process's PCID. `Success` stands for the returned pair, whose fresh process and thread pointers the state does
/// not determine.
pub open spec fn new_process_share_pcid_syscall_result(pre: KernelU, cpu_id: CpuId, va: VAddr, len: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let thread = pre.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let mapping = pre.prc_mp.spec_index(thread.owning_prc).pt->Some_0.mapping_4k;
    let va_range = spec_va_range_4k(va, len);
    // The child's own 4K pages are its process, page-table object, L4 page, and first thread; every shared page may add three
    // directory pages (L3, L2, L1) to the child's table.
    if len == 0 || len > usize::MAX / 4096 || len > (usize::MAX - 4) / 3 || !spec_va_4k_valid(va) || va >= usize::MAX - len * 4096 || !spec_va_4k_range_valid(va, len) {
        RetValueType::Error
    } else if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if pre.prc_mp.spec_index(thread.owning_prc).being_killed { RetValueType::ErrorProcessKilled }
    else if thread.being_killed { RetValueType::ErrorThreadKilled }
    else if thread.quota_4k < 4 + 3 * len { RetValueType::ErrorNoQuota }
    else if user_va_range(pre, va_range) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < len ==> mapping.dom().contains(va_range.view().spec_index(j)) && !mapping.spec_index(va_range.view().spec_index(j)).is_io {
        RetValueType::Success
    } else { RetValueType::Error }
}

/// The cpu runs a live thread of a live process; the thread has no syscall in progress; `range` is a nonempty well-formed user
/// range whose every page the process maps as a 4K RAM leaf; the thread's 4K quota pays for the new process's pages and three
/// directory pages per shared page. The cpu, the process, and the thread are unlocked, the page table is not write-locked, and
/// its existing windows over `range` are unlocked. No free PCID is needed.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_enter_step_pre(old_u: KernelU, cpu_id: CpuId, range: VaRange4k) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thread = old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let pagetable = process.pt->Some_0;
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& thread.lock_state is Unlocked
    &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
    &&& process.lock_state is Unlocked
    &&& !process.being_killed
    &&& process.pt is Some
    &&& !(pagetable.lock_state is WriteLocked)
    &&& pagetable_range_windows_unlocked(pagetable.pt_window_locks, range)
    &&& range.wf()
    &&& 0 < range.len <= (usize::MAX - 4) / 3
    &&& user_va_range(old_u, range)
    &&& thread.quota_4k >= 4 + 3 * range.len
    &&& forall|i: int| #![trigger range.view().spec_index(i)] 0 <= i < range.len ==> pagetable.mapping_4k.dom().contains(range.view().spec_index(i)) && !pagetable.mapping_4k.spec_index(range.view().spec_index(i)).is_io
}

/// Entering write-locks the cpu, the process, and the thread, read-locks the process's page table and write-locks its existing
/// windows over `range`, and records the calling process's PCID, which the child will share, with the call's arguments in the
/// thread's progress.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = old_u.thrd_mp.spec_index(thrd_ptr);
    let process = old_u.prc_mp.spec_index(thread.owning_prc);
    let pagetable = process.pt->Some_0;
    let progress = SyscallProgress::NewProcess(NewProcessProgress { range, regs, uses_fp, edp_idx: None, with_iommu: false, pcid: process.pcid, child: None });
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        prc_mp: old_u.prc_mp.insert(thread.owning_prc, ProcessU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, pt: Some(PageTableU {
                lock_state: pagetable.lock_state.with_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_locking_range(pagetable.pt_window_locks, range, cpu_id),
                ..pagetable
            }), ..process
        }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread }),
        ..old_u
    })
}

/// The partial trace after entering: one enter step from `pre`.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_trace_after_enter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool) -> bool {
    &&& trace.len() == 1
    &&& trace.spec_index(0).old_u == pre
    &&& new_process_share_pcid_enter_step_pre(pre, cpu_id, range)
    &&& new_process_share_pcid_enter_step(pre, trace.spec_index(0).new_u, cpu_id, range, regs, uses_fp)
}

/// The partial trace after publishing: the partial trace after entering, then the publish step of `syscall_new_process`.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_trace_after_publish(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool) -> bool {
    &&& trace.len() == 2
    &&& new_process_share_pcid_trace_after_enter(trace.take(1), pre, cpu_id, range, regs, uses_fp)
    &&& new_process_publish_step_pre(trace.spec_index(1).old_u, cpu_id)
    &&& new_process_publish_step(trace.spec_index(1).old_u, trace.spec_index(1).new_u, cpu_id)
}

/// The steps from `start` after sharing: the partial trace after publishing at `start`, then only share steps.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_trace_after_share(trace: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool) -> bool {
    &&& 0 <= start
    // Enter, publish, and one to four share steps per page: the leaf and up to three new directories.
    &&& start + range.len + 2 <= trace.len() <= start + 4 * range.len + 2
    &&& new_process_share_pcid_trace_after_publish(trace.subrange(start, start + 2), pre, cpu_id, range, regs, uses_fp)
    &&& forall|j: int| #![trigger trace.spec_index(j)] start + 2 <= j < trace.len() ==> share_4k_middle_step(trace.spec_index(j), cpu_id)
}

/// The steps of a successful call: the partial trace after sharing, then the exit step of `syscall_new_process`.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_commit_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool) -> bool {
    // Enter, publish, one to four share steps per page, and finish.
    &&& range.len as int + 3 <= trace.len() as int <= 4 * range.len as int + 3
    &&& new_process_share_pcid_trace_after_share(trace.drop_last(), 0, pre, cpu_id, range, regs, uses_fp)
    &&& new_process_exit_step_pre(trace.last().old_u, cpu_id)
    &&& new_process_exit_step(trace.last().old_u, trace.last().new_u, cpu_id)
}

/// Complete trace of the call: the commit steps on success, a stutter otherwise.
#[verifier::opaque]
pub open spec fn new_process_share_pcid_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, len: usize, regs: Registers, uses_fp: bool, ret: RetValueType) -> bool {
    if ret is SuccessPairUsize {
        &&& new_process_share_pcid_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, len), regs, uses_fp)
        &&& trace.last().new_u == post
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// On success the returned child exists and has the PCID of the process that ran on `cpu_id` at entry.
pub open spec fn new_process_share_pcid_child_pcid(pre: KernelU, post: KernelU, cpu_id: CpuId, ret: RetValueType) -> bool {
    let parent_prc_ptr = pre.thrd_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0).owning_prc;
    ret is SuccessPairUsize ==> post.prc_mp.dom().contains(ret->SuccessPairUsize_value1) && post.prc_mp.spec_index(ret->SuccessPairUsize_value1).pcid == pre.prc_mp.spec_index(parent_prc_ptr).pcid
}

/// The result and the complete trace of the call. On success the child has the calling process's PCID. No container's free PCIDs
/// change during the call; this is not a conjunct here but follows from the step specs: the enter step keeps the container map,
/// and the publish, share, and exit steps change only other container fields.
pub open spec fn new_process_share_pcid_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize, regs: Registers, uses_fp: bool,
    ret: RetValueType,
) -> bool {
    let expected = new_process_share_pcid_syscall_result(pre, cpu_id, va, len);
    &&& new_process_share_pcid_syscall_trace(trace, pre, post, cpu_id, va, len, regs, uses_fp, ret)
    &&& (ret is SuccessPairUsize) == (expected is Success)
    &&& !(ret is SuccessPairUsize) ==> ret == expected
    &&& new_process_share_pcid_child_pcid(pre, post, cpu_id, ret)
}

/// What `syscall_new_process_share_pcid` ensures: its U-level spec on the projected states, and on success the returned thread
/// exists, is scheduled, and belongs to the returned child.
pub open spec fn new_process_share_pcid_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, va: VAddr, len: usize, regs: Registers, uses_fp: bool,
    ret: RetValueType,
) -> bool {
    &&& new_process_share_pcid_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, va, len, regs, uses_fp, ret)
    &&& ret is SuccessPairUsize ==> {
        let child_prc_ptr = ret->SuccessPairUsize_value1;
        let child_thrd_ptr = ret->SuccessPairUsize_value2;
        &&& len > 0
        &&& spec_va_range_4k(va, len).wf()
        &&& post.thrd_mp.dom().contains(child_thrd_ptr)
        &&& post.thrd_mp.spec_index(child_thrd_ptr).view().state is SCHEDULED
        &&& post.thrd_mp.spec_index(child_thrd_ptr).view().owning_prc == child_prc_ptr
    }
}
}
