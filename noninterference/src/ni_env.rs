use vstd::prelude::*;
use crate::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn env_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn env_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// A cpu TLB fill changes only `cpu_tlb`, which no domain view contains.
pub proof fn cpu_tlb_filled_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, b: RwLockContainerPtr)
    requires kernel_u_cpu_tlb_filled_step(old_u, new_u, cpu_id, pcid, added),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_cpu_tlb_filled_step); }

/// Equal views of `b` and the same cpu TLB fill, attributed to a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn cpu_tlb_filled_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    filled_cpu: CpuId, pcid: Pcid, added: SingleTLB, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_cpu_tlb_filled_step(u1, n1, filled_cpu, pcid, added),
        kernel_u_cpu_tlb_filled_step(u2, n2, filled_cpu, pcid, added),
        step_choice(StepLabel::CpuTlbFilled { cpu_id: filled_cpu, pcid, added }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::CpuTlbFilled { cpu_id: filled_cpu, pcid, added }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuTlbFilled { cpu_id: filled_cpu, pcid, added }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{ cpu_tlb_filled_step_lr(u1, n1, filled_cpu, pcid, added, b); cpu_tlb_filled_step_lr(u2, n2, filled_cpu, pcid, added, b); }

/// The step of `cpu_tlb_filled_step_lr` preserves isolation, which does not read `cpu_tlb`.
pub proof fn cpu_tlb_filled_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        isolated(old_u, a, b),
        kernel_u_cpu_tlb_filled_step(old_u, new_u, cpu_id, pcid, added),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_cpu_tlb_filled_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOTLB fill changes only `iommu_tlb`, which no domain view contains.
pub proof fn iommu_tlb_filled_step_lr(old_u: KernelU, new_u: KernelU, did: VtdDomainId, added: SingleTLB, b: RwLockContainerPtr)
    requires kernel_u_iommu_tlb_filled_step(old_u, new_u, did, added),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_iommu_tlb_filled_step); }

/// Equal views of `b` and the same IOTLB fill, attributed to a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn iommu_tlb_filled_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    did: VtdDomainId, added: SingleTLB, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_iommu_tlb_filled_step(u1, n1, did, added),
        kernel_u_iommu_tlb_filled_step(u2, n2, did, added),
        step_choice(StepLabel::IommuTlbFilled { did, added }, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuTlbFilled { did, added }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuTlbFilled { did, added }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{ iommu_tlb_filled_step_lr(u1, n1, did, added, b); iommu_tlb_filled_step_lr(u2, n2, did, added, b); }

/// The step of `iommu_tlb_filled_step_lr` preserves isolation, which does not read `iommu_tlb`.
pub proof fn iommu_tlb_filled_step_iso(old_u: KernelU, new_u: KernelU, did: VtdDomainId, added: SingleTLB, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        isolated(old_u, a, b),
        kernel_u_iommu_tlb_filled_step(old_u, new_u, did, added),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_iommu_tlb_filled_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// An IOMMU context-cache fill leaves the user state unchanged.
pub proof fn iommu_context_cache_filled_step_lr(old_u: KernelU, new_u: KernelU, b: RwLockContainerPtr)
    requires kernel_u_iommu_context_cache_filled_step(old_u, new_u),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_iommu_context_cache_filled_step); }

/// Equal views of `b` and an IOMMU context-cache fill, attributed to a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn iommu_context_cache_filled_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_iommu_context_cache_filled_step(u1, n1),
        kernel_u_iommu_context_cache_filled_step(u2, n2),
        step_choice(StepLabel::IommuContextCacheFilled, u1, n1, cpu_id, b) == step_choice(StepLabel::IommuContextCacheFilled, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::IommuContextCacheFilled, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{ iommu_context_cache_filled_step_lr(u1, n1, b); iommu_context_cache_filled_step_lr(u2, n2, b); }

/// The step of `iommu_context_cache_filled_step_lr` preserves isolation.
pub proof fn iommu_context_cache_filled_step_iso(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        isolated(old_u, a, b),
        kernel_u_iommu_context_cache_filled_step(old_u, new_u),
    ensures isolated(new_u, a, b),
{ reveal(kernel_u_iommu_context_cache_filled_step); }
} // verus!
