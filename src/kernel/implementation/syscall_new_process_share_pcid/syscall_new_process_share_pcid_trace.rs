use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
use super::syscall_new_process_share_pcid_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_new_process::syscall_new_process_spec::{new_process_exit_step, new_process_exit_step_pre, new_process_publish_step, new_process_publish_step_pre};
verus! {
/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn new_process_share_pcid_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let args_bad = range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - 4) / 3 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range);
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let prc_ptr = thread.view().owning_prc;
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let ctn_ptr = thread.view().owning_ctn;
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pt_ptr);
            let va_range = spec_va_range_4k(va, range);
            let live = !args_bad && cpu.view().view().state is Running && !cpu.being_killed();
            let unkilled = live && !process.being_killed() && !thread.being_killed();
            let funded = unkilled && thread.view().quota_4k >= 4 + 3 * range;
            let mapped = table.kernel_l4_end() <= spec_v2l4index(va) && forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < range
                ==> table.mapping_4k().dom().contains(va_range.view().spec_index(j)) && table.mapping_4k().spec_index(va_range.view().spec_index(j)).present
                && !table.mapping_4k().spec_index(va_range.view().spec_index(j)).is_io;
            &&& live ==> cpu.view().view().current_thrd is Some && krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(prc_ptr)
            &&& unkilled ==> krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& funded ==> !process.view().zombie && krnl.pt_mp.dom().contains(process.view().pt_ptr)
            &&& ret is CpuIdle ==> !args_bad && !live
            &&& ret is ErrorProcessKilled ==> live && process.being_killed()
            &&& ret is ErrorThreadKilled ==> live && !process.being_killed() && thread.being_killed()
            &&& ret is Error ==> args_bad || (funded && !mapped)
            &&& ret is ErrorNoQuota ==> unkilled && thread.view().quota_4k < 4 + 3 * range
            &&& ret is Success ==> funded && mapped
            &&& ret is CpuIdle || ret is ErrorProcessKilled || ret is ErrorThreadKilled || ret is Error || ret is ErrorNoQuota || ret is Success
        },
    ensures new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) == ret,
{
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd->Some_0;
    let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
    let ctn_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(krnl, ctn_ptr); }
    if krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(prc_ptr) { kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); }
    if !krnl.prc_mp.spec_index(prc_ptr).view().zombie && krnl.prc_mp.dom().contains(prc_ptr) && krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr) {
        kernel_l4_end_projection_at(krnl, krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr); kernel_process_projection_at(krnl, prc_ptr);
    }
}

/// The entry state's K facts give the enter precondition on its user view.
pub(super) proof fn new_process_share_pcid_enter_step_pre_from_k(
    krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot, range: VaRange4k,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let process = krnl.prc_mp.spec_index(prc_ptr);
            let table = krnl.pt_mp.spec_index(pagetable_ptr);
            &&& cpu.locking_thread() is None
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.locking_thread() is None
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().owning_prc == prc_ptr
            &&& thread.view().owning_ctn == ctn_ptr
            &&& thread.view().quota_4k >= 4 + 3 * range.len
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& process.locking_thread() is None
            &&& !process.being_killed()
            &&& !process.view().zombie
            &&& process.view().pt_ptr == pagetable_ptr
            &&& krnl.pt_mp.dom().contains(pagetable_ptr)
            &&& !(table.locking_thread() is Write)
            &&& table.view().higher.kernel_l4_end <= spec_v2l4index(range.start)
            &&& forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < range.len ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(range.view().spec_index(j))
                && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(range.view().spec_index(j)).present
                && !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(range.view().spec_index(j)).is_io
            &&& range.wf()
            &&& 0 < range.len <= (usize::MAX - 4) / 3
        },
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range),
    ensures new_process_share_pcid_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range),
{
    reveal(new_process_share_pcid_enter_step_pre); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_l4_end_projection_at(krnl, pagetable_ptr); kernel_process_projection_at(krnl, prc_ptr);
    kernel_container_projection_at(krnl, ctn_ptr);
}

/// Acquiring the caller's context locks and the source windows over `range`, which turn `old_windows` into `windows`, and
/// recording the progress with the calling process's PCID `pcid` is the enter step on `pre`/`post`.
pub(super) proof fn new_process_share_pcid_enter_step_from_u(
    pre: KernelU, locked: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, range: VaRange4k, regs: Registers, uses_fp: bool,
    old_windows: Map<WindowVa, LockStateU>, windows: Map<WindowVa, LockStateU>, pcid: Pcid,
)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).owning_prc == prc_ptr,
        pre.prc_mp.spec_index(prc_ptr).pcid == pcid,
        pre.prc_mp[prc_ptr].pt->Some_0.pt_window_locks == old_windows,
        windows == pagetable_window_locks_after_locking_range(old_windows, range, cpu_id),
        locked == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id },
                pt: Some(PageTableU { lock_state: pre.prc_mp[prc_ptr].pt->Some_0.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..pre.prc_mp[prc_ptr].pt->Some_0 }),
                ..pre.prc_mp[prc_ptr]
            }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            ..pre
        }),
        post == (KernelU {
            thrd_mp: locked.thrd_mp.insert(thrd_ptr, ThreadU {
                syscall_progress: Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, uses_fp, edp_idx: None, with_iommu: false, pcid, child: None })),
                ..locked.thrd_mp[thrd_ptr]
            }),
            ..locked
        }),
    ensures new_process_share_pcid_enter_step(pre, post, cpu_id, range, regs, uses_fp),
{
    reveal(new_process_share_pcid_enter_step);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::NewProcess(NewProcessProgress { range, regs, uses_fp, edp_idx: None, with_iommu: false, pcid, child: None })),
        ..pre.thrd_mp.spec_index(thrd_ptr)
    }));
}

/// The one step pushed since `before` is the partial trace after entering.
pub(super) proof fn new_process_share_pcid_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        new_process_share_pcid_enter_step_pre(pre, cpu_id, range),
        new_process_share_pcid_enter_step(pre, post, cpu_id, range, regs, uses_fp),
    ensures new_process_share_pcid_trace_after_enter(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, cpu_id, range, regs, uses_fp),
{ reveal(new_process_share_pcid_trace_after_enter); }

/// The publish step pushed after the partial trace that starts at `start` is the partial trace after publishing.
pub(super) proof fn new_process_share_pcid_trace_publish_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId, range: VaRange4k, regs: Registers, uses_fp: bool)
    requires
        0 <= start <= before.len(),
        new_process_share_pcid_trace_after_enter(before.subrange(start, before.len() as int), pre, cpu_id, range, regs, uses_fp),
        steps.view() == before.push(steps.view().last()),
        new_process_publish_step_pre(steps.view().last().old_u, cpu_id),
        new_process_publish_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures new_process_share_pcid_trace_after_publish(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, range, regs, uses_fp),
{
    reveal(new_process_share_pcid_trace_after_enter); reveal(new_process_share_pcid_trace_after_publish);
    assert_seqs_equal!(steps.view().subrange(start, steps.view().len() as int).take(1), before.subrange(start, before.len() as int));
}

/// The share steps and the exit step recorded after the partial trace that starts at `start` complete the commit trace.
pub(super) proof fn new_process_share_pcid_commit_trace_from_share_and_exit(trace: Seq<KernelStep>, before: Seq<KernelStep>, start: int, pre: KernelU, cpu_id: CpuId,
    range: VaRange4k, regs: Registers, uses_fp: bool)
    requires
        0 <= start <= before.len(),
        new_process_share_pcid_trace_after_publish(before.subrange(start, before.len() as int), pre, cpu_id, range, regs, uses_fp),
        before.len() + range.len + 1 <= trace.len() <= before.len() + 4 * range.len + 1,
        forall|j: int| #![trigger trace[j]] 0 <= j < before.len() ==> trace[j] == before[j],
        forall|j: int| #![trigger trace[j]] before.len() <= j < trace.len() - 1 ==> share_4k_middle_step(trace[j], cpu_id),
        new_process_exit_step_pre(trace.last().old_u, cpu_id),
        new_process_exit_step(trace.last().old_u, trace.last().new_u, cpu_id),
    ensures new_process_share_pcid_commit_trace(trace.subrange(start, trace.len() as int), pre, cpu_id, range, regs, uses_fp),
{
    reveal(new_process_share_pcid_trace_after_publish); reveal(new_process_share_pcid_trace_after_share); reveal(new_process_share_pcid_commit_trace);
    assert_seqs_equal!(trace.subrange(start, trace.len() as int).drop_last(), trace.subrange(start, trace.len() - 1));
    assert_seqs_equal!(trace.subrange(start, start + 2), before.subrange(start, before.len() as int));
    assert_seqs_equal!(trace.subrange(start, trace.len() - 1).subrange(0, 2), trace.subrange(start, start + 2));
}

/// A rejected call records no step.
pub(super) proof fn new_process_share_pcid_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, va: VAddr, range: usize, regs: Registers, uses_fp: bool, ret: RetValueType)
    requires
        trace.len() == 0,
        !(ret is SuccessPairUsize),
    ensures new_process_share_pcid_syscall_trace(trace, pre, pre, cpu_id, va, range, regs, uses_fp, ret),
{ reveal(new_process_share_pcid_syscall_trace); }

/// A complete commit trace ending in `post` is the successful syscall trace.
pub(super) proof fn new_process_share_pcid_syscall_trace_from_commit(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize,
    regs: Registers, uses_fp: bool, ret: RetValueType)
    requires
        trace.len() > 0,
        new_process_share_pcid_commit_trace(trace, pre, cpu_id, spec_va_range_4k(va, range), regs, uses_fp),
        trace.last().new_u == post,
        ret is SuccessPairUsize,
    ensures new_process_share_pcid_syscall_trace(trace, pre, post, cpu_id, va, range, regs, uses_fp, ret),
{ reveal(new_process_share_pcid_syscall_trace); }

/// On success, the K facts that the returned child exists and carries the rodata PCID of the process that ran on `cpu_id` at
/// entry give the child-PCID clause of the call's user-view spec.
pub(super) proof fn new_process_share_pcid_child_pcid_from_k(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ret is SuccessPairUsize ==> {
            let thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
            let parent_ptr = pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& pre.prc_mp.dom().contains(parent_ptr)
            &&& post.prc_mp.dom().contains(ret->SuccessPairUsize_value1)
            &&& post.prc_mp.spec_index(ret->SuccessPairUsize_value1).view_rodata().view().pcid == pre.prc_mp.spec_index(parent_ptr).view_rodata().view().pcid
        },
    ensures new_process_share_pcid_child_pcid(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, ret),
{
    if ret is SuccessPairUsize {
        let thrd_ptr = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
        kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd_ptr);
        kernel_process_projection_at(pre, pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc); kernel_process_projection_at(post, ret->SuccessPairUsize_value1);
    }
}
} // verus!
