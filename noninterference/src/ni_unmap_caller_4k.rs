use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_unmap_caller_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn unmap_caller_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn unmap_caller_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering a caller unmap on a cpu of `a` locks the cpu, its running thread, the caller, and the page table and range windows of the
/// caller's process, all of the cpu's container, so it leaves the view of `b` unchanged.
pub proof fn unmap_caller_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_enter_step_pre(old_u, cpu_id, range),
        unmap_caller_4k_enter_step(old_u, new_u, cpu_id, range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `unmap_caller_4k_enter_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_enter_step_pre(old_u, cpu_id, range),
        unmap_caller_4k_enter_step(old_u, new_u, cpu_id, range),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A caller-unmap leaf on a cpu of `a` removes the next recorded mapping of the process of the running thread's caller, which waits for
/// the reply and so lies with its process in the thread's container, a container of `a`.
pub proof fn unmap_caller_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_leaf_step_pre(old_u, cpu_id),
        unmap_caller_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `unmap_caller_4k_leaf_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_leaf_step_pre(old_u, cpu_id),
        unmap_caller_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// A caller-unmap TLB flush on a cpu of `a` read-locks the cpu set of the cpu's container and changes only cpu TLBs, which no domain
/// view contains.
pub proof fn unmap_caller_4k_tlb_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_tlb_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_cpu_tlb_cleared); }

/// The step of `unmap_caller_4k_tlb_flush_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_tlb_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_tlb_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_tlb_flush_step); reveal(kernel_u_cpu_tlb_cleared);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A caller-unmap per-address TLB flush on a cpu of `a` read-locks the cpu set of the cpu's container and changes only cpu TLBs,
/// which no domain view contains.
pub proof fn unmap_caller_4k_tlb_va_flush_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, count: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_tlb_va_flush_step(old_u, new_u, cpu_id, va, count, false),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_tlb_va_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `unmap_caller_4k_tlb_va_flush_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_tlb_va_flush_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va: VAddr, count: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_tlb_va_flush_step(old_u, new_u, cpu_id, va, count, false),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_tlb_va_flush_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Recording a caller-unmap flush on a cpu of `a` changes only its running thread and the cpu-set lock mode of its container.
pub proof fn unmap_caller_4k_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_flushed_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `unmap_caller_4k_flushed_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_flush_step_pre(old_u, cpu_id),
        unmap_caller_4k_flushed_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_flushed_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// A caller-unmap quota refund on a cpu of `a` raises the quota of a container of `a`, of an ancestor of `a`, or of the running thread
/// of `a`, none of which lies in `b`.
pub proof fn unmap_caller_4k_refund_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_tree_wf); }

/// The step of `unmap_caller_4k_refund_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_refund_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_4k_refund_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Exiting a caller unmap on a cpu of `a` unlocks the cpu, its running thread, the caller, and the page table and range windows of the
/// caller's process, which waits for the reply and so lies with its process in the cpu's container, all of `a`.
pub proof fn unmap_caller_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `unmap_caller_4k_exit_step_lr` preserves isolation.
pub proof fn unmap_caller_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        unmap_caller_4k_refund_step_pre(old_u, cpu_id),
        unmap_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}
} // verus!
