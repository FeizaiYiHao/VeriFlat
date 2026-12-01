use vstd::prelude::*;
use crate::*;
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn iommu_map_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn iommu_map_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering IOMMU map on a cpu of `a` locks only objects of `a`.
pub proof fn iommu_map_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va_range: VaRange4K, iova_range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_enter_step_pre(old_u, cpu_id, va_range, iova_range),
        iommu_map_4k_enter_step(old_u, new_u, cpu_id, va_range, iova_range),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `iommu_map_4k_enter_step_lr` preserves isolation.
pub proof fn iommu_map_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, va_range: VaRange4K, iova_range: VaRange4K, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_enter_step_pre(old_u, cpu_id, va_range, iova_range),
        iommu_map_4k_enter_step(old_u, new_u, cpu_id, va_range, iova_range),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU directory step on a cpu of `a` changes only its running thread.
pub proof fn iommu_map_4k_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_directory_step_pre(old_u, cpu_id),
        iommu_map_4k_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); reveal(kernel_u_cpu_ownership_wf); }

/// The step of `iommu_map_4k_directory_step_lr` preserves isolation.
pub proof fn iommu_map_4k_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_directory_step_pre(old_u, cpu_id),
        iommu_map_4k_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU map leaf on a cpu of `a` adds one IOMMU mapping to a process of `a`.
pub proof fn iommu_map_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_leaf_step_pre(old_u, cpu_id),
        iommu_map_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `iommu_map_4k_leaf_step_lr` preserves isolation: the new IOMMU entry is the page-table entry of the same
/// process of `a` for the next va.
pub proof fn iommu_map_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_leaf_step_pre(old_u, cpu_id),
        iommu_map_4k_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let thread = old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0];
    let progress = thread.syscall_progress->Some_0;
    let va = progress->IommuMap4k_va_range.view()[progress->IommuMap4k_mapped as int];
    reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let entry = old_u.process_map[thread.owning_proc].pagetable->Some_0.mapping_4k[va];
    assert(memory_view(old_u, a).pt_4k.dom().contains((thread.owning_proc, va)) && memory_view(old_u, a).pt_4k[(thread.owning_proc, va)] == entry.addr);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Exiting IOMMU map on a cpu of `a` unlocks only objects of `a`.
pub proof fn iommu_map_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_exit_step_pre(old_u, cpu_id),
        iommu_map_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The step of `iommu_map_4k_exit_step_lr` preserves isolation.
pub proof fn iommu_map_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        iommu_map_4k_exit_step_pre(old_u, cpu_id),
        iommu_map_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K IOMMU map result of a running cpu of `b` reads only the view of `b`.
pub proof fn iommu_map_4k_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, va: VAddr, iova: VAddr, range: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures iommu_map_4k_syscall_result(u1, cpu_id, va, iova, range) == iommu_map_4k_syscall_result(u2, cpu_id, va, iova, range),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        let thread = u1.thread_map[cpu.current_thread->Some_0];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.threads.dom().contains(cpu.current_thread->Some_0) && v1.threads[cpu.current_thread->Some_0] == v2.threads[cpu.current_thread->Some_0]
        &&& v1.processes.dom().contains(thread.owning_proc) && v1.processes[thread.owning_proc] == v2.processes[thread.owning_proc]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
