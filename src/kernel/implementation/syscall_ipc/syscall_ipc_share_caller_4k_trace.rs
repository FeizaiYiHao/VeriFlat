use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_share_caller_4k_spec::*;

verus! {
/// Share and downgrade steps appended after caller-share range steps that start at `start` are caller-share range steps.
pub(super) proof fn share_caller_4k_range_steps_from_share(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> share_caller_4k_range_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> share_4k_range_step(steps.view()[j], cpu_id)
            || share_caller_4k_downgrade_step_pre(steps.view()[j].old_u, cpu_id) && share_caller_4k_downgrade_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id),
    ensures forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> share_caller_4k_range_step(steps.view()[j], cpu_id),
{ reveal(share_caller_4k_range_step); }

/// The hold step recorded on an empty trace is the partial trace after holding.
pub(super) proof fn share_caller_4k_trace_hold_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K)
    requires
        before.len() == 0,
        steps.view() == record_user_view_change(before, pre, post),
        share_caller_4k_hold_step_pre(pre, cpu_id, source, target),
        share_caller_4k_hold_step(pre, post, cpu_id),
    ensures
        share_caller_4k_trace_after_hold(steps.view(), cpu_id, source, target),
        steps.view().len() == 1,
{ reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); reveal(share_caller_4k_trace_after_hold); }

/// The release step recorded after the partial trace after holding, when the fill-phase result of its state is a rejection, is the
/// failure trace.
pub(super) proof fn share_caller_4k_trace_release_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source_va: VAddr,
    target_va: VAddr, range: usize)
    requires
        share_caller_4k_trace_after_hold(before, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range)),
        steps.view() == record_user_view_change(before, pre, post),
        !(share_caller_4k_syscall_result(pre, cpu_id, source_va, target_va, range, Mmap4kPhase::Fill) is Success),
        share_caller_4k_release_step_pre(pre, cpu_id),
        share_caller_4k_release_step(pre, post, cpu_id),
    ensures
        share_caller_4k_syscall_failure_trace(steps.view(), cpu_id, source_va, target_va, range),
        steps.view()[1].old_u == pre,
{ reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(share_caller_4k_trace_after_hold); reveal(share_caller_4k_syscall_failure_trace); }

/// The enter step pushed onto an empty trace to read, or onto the partial trace after holding to fill, is the partial trace after
/// entering.
pub(super) proof fn share_caller_4k_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K,
    phase: Mmap4kPhase)
    requires
        phase is Read || phase is Fill,
        phase is Read ==> before.len() == 0,
        phase is Fill ==> share_caller_4k_trace_after_hold(before, cpu_id, source, target),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        share_caller_4k_enter_step_pre(pre, cpu_id, source, target, phase),
        share_caller_4k_enter_step(pre, post, cpu_id, source, target, phase),
    ensures share_caller_4k_trace_after_enter(steps.view(), cpu_id, source, target, phase),
{ reveal(share_caller_4k_trace_after_hold); reveal(share_caller_4k_trace_after_enter); }

/// The range steps appended after the enter step give the partial trace after sharing every page: when the fill loop ran, the caller
/// had three 4K quota per page at the fill attempt's start; when it was skipped, the first step after entering is the downgrade, which
/// installs no page-table page.
pub(super) proof fn share_caller_4k_trace_range_steps(steps: &KernelSteps, entered: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase,
    filled: bool)
    requires
        share_caller_4k_trace_after_enter(entered, cpu_id, source, target, phase),
        entered.len() + target.len <= steps.view().len() <= entered.len() + 4 * target.len + 1,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < entered.len() ==> steps.view()[j] == entered[j],
        forall|j: int| #![trigger steps.view()[j]] entered.len() <= j < steps.view().len() ==> share_caller_4k_range_step(steps.view()[j], cpu_id),
        phase is Fill && filled ==> entered.last().old_u.thread_map[entered.last().old_u.thread_map[entered.last().old_u.cpu_array[cpu_id as int].current_thread->Some_0].caller->Some_0].quota_4k
            >= 3 * target.len,
        phase is Fill && !filled ==> share_caller_4k_downgrade_step_pre(steps.view()[entered.len() as int].old_u, cpu_id)
            && share_caller_4k_downgrade_step(steps.view()[entered.len() as int].old_u, steps.view()[entered.len() as int].new_u, cpu_id),
    ensures share_caller_4k_trace_after_range(steps.view(), cpu_id, source, target, phase),
{
    reveal(share_caller_4k_trace_after_enter); reveal(share_caller_4k_trace_after_range);
    if phase is Fill && !filled {
        let step = steps.view()[entered.len() as int];
        assert(!share_4k_range_step(step, cpu_id)) by {
            reveal(share_4k_range_step); reveal(share_4k_directory_step); reveal(share_4k_leaf_step); reveal(share_caller_4k_downgrade_step);
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_pre_at); reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); reveal(share_4k_directory_at);
            reveal(share_4k_leaf_at);
        };
    }
}

/// The exit step pushed after the partial trace after sharing every page completes the syscall trace.
pub(super) proof fn share_caller_4k_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source_va: VAddr, target_va: VAddr,
    range: usize, phase: Mmap4kPhase)
    requires
        share_caller_4k_trace_after_range(before, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range), phase),
        phase is Read || phase is Fill,
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        share_caller_4k_exit_step_pre(pre, cpu_id),
        share_caller_4k_exit_step(pre, post, cpu_id),
    ensures share_caller_4k_syscall_trace(steps.view(), cpu_id, source_va, target_va, range, phase),
{ reveal(share_caller_4k_trace_after_range); reveal(share_caller_4k_syscall_trace); }
} // verus!
