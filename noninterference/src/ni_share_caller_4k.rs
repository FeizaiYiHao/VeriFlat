use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_share_caller_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn share_caller_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn share_caller_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Holding a caller share on a cpu of `a` locks the cpu, its running thread, and the thread's recorded caller, which shares its
/// container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_hold_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_hold_step_pre(old_u, cpu_id, source, target),
        share_caller_4k_hold_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `share_caller_4k_hold_step_lr` preserves isolation.
pub proof fn share_caller_4k_hold_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_hold_step_pre(old_u, cpu_id, source, target),
        share_caller_4k_hold_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Entering a caller share on a cpu of `a` locks the cpu, its running thread, the caller, and the page tables and range windows of
/// their two processes, all of the cpu's container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_enter_step_pre(old_u, cpu_id, source, target, phase),
        share_caller_4k_enter_step(old_u, new_u, cpu_id, source, target, phase),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `share_caller_4k_enter_step_lr` preserves isolation.
pub proof fn share_caller_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_enter_step_pre(old_u, cpu_id, source, target, phase),
        share_caller_4k_enter_step(old_u, new_u, cpu_id, source, target, phase),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Downgrading a caller share on a cpu of `a` changes only the lock mode of the caller's page table, whose process is in the running
/// thread's container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_downgrade_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_downgrade_step_pre(old_u, cpu_id),
        share_caller_4k_downgrade_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `share_caller_4k_downgrade_step_lr` preserves isolation.
pub proof fn share_caller_4k_downgrade_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_downgrade_step_pre(old_u, cpu_id),
        share_caller_4k_downgrade_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Exiting a caller share on a cpu of `a` unlocks the cpu, its running thread, the caller, and the page tables and range windows of
/// their two processes, all of the cpu's container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_exit_step_pre(old_u, cpu_id),
        share_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// The step of `share_caller_4k_exit_step_lr` preserves isolation.
pub proof fn share_caller_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_exit_step_pre(old_u, cpu_id),
        share_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Releasing a caller share on a cpu of `a` unlocks the cpu, its running thread, and the caller, which shares its container, so it
/// leaves the view of `b` unchanged.
pub proof fn share_caller_4k_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_release_step_pre(old_u, cpu_id),
        share_caller_4k_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// The step of `share_caller_4k_release_step_lr` preserves isolation.
pub proof fn share_caller_4k_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_release_step_pre(old_u, cpu_id),
        share_caller_4k_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(kernel_u_thread_caller_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}
} // verus!
