use vstd::prelude::*;
use crate::*;

verus! {
/// The open choice of a step of this family (`step_choice`): the container lock and release steps leave none.
pub open spec fn container_lock_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads (`peer_objects_agree`): none.
pub open spec fn container_lock_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Write-locking a cpu of `a` and its container, both of `a`, leaves the view of `b` unchanged.
pub proof fn container_lock_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        container_lock_step_pre(old_u, cpu_id),
        container_lock_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(container_lock_step_pre); reveal(container_lock_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same container lock step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn container_lock_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        container_lock_step_pre(u1, cpu_id), container_lock_step(u1, n1, cpu_id),
        container_lock_step_pre(u2, cpu_id), container_lock_step(u2, n2, cpu_id),
        step_choice(StepLabel::ContainerLock, u1, n1, cpu_id, b) == step_choice(StepLabel::ContainerLock, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ContainerLock, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU {
                lock_state: locked, write_owner: Some(LockOwnerId::Some(v.processes[cpu.current_prc->Some_0].depth)), ..v.containers[cpu.owning_ctn]
            }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(container_lock_step_pre); reveal(container_lock_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(container_lock_step_pre); reveal(container_lock_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `container_lock_step_lr` preserves isolation.
pub proof fn container_lock_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        container_lock_step_pre(old_u, cpu_id),
        container_lock_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(container_lock_step_pre); reveal(container_lock_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Releasing a cpu of `a` and its container, both of `a`, leaves the view of `b` unchanged.
pub proof fn container_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        container_release_step_pre(old_u, cpu_id),
        container_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(container_release_step_pre); reveal(container_release_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same container release step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn container_release_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        container_release_step_pre(u1, cpu_id), container_release_step(u1, n1, cpu_id),
        container_release_step_pre(u2, cpu_id), container_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::ContainerRelease, u1, n1, cpu_id, b) == step_choice(StepLabel::ContainerRelease, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ContainerRelease, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..v.containers[cpu.owning_ctn] }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(container_release_step_pre); reveal(container_release_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(container_release_step_pre); reveal(container_release_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `container_release_step_lr` preserves isolation.
pub proof fn container_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        container_release_step_pre(old_u, cpu_id),
        container_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(container_release_step_pre); reveal(container_release_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}
} // verus!
