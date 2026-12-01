use vstd::prelude::*;
use crate::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_set_pager_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn set_pager_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn set_pager_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Naming a pager endpoint on a cpu of `a` changes only the running thread, of the cpu's container, so it leaves the view of
/// `b` unchanged.
pub proof fn set_pager_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pager_endpoint: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        set_pager_step_pre(old_u, cpu_id),
        set_pager_step(old_u, new_u, cpu_id, pager_endpoint),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(set_pager_step_pre); reveal(set_pager_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same pager naming, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn set_pager_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    pager_endpoint: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        set_pager_step_pre(u1, cpu_id), set_pager_step(u1, n1, cpu_id, pager_endpoint),
        set_pager_step_pre(u2, cpu_id), set_pager_step(u2, n2, cpu_id, pager_endpoint),
        step_choice(StepLabel::SetPager { pager_endpoint }, u1, n1, cpu_id, b) == step_choice(StepLabel::SetPager { pager_endpoint }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::SetPager { pager_endpoint }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        DomainView { threads: v.threads.insert(thrd_ptr, ThreadU { pager_endpoint_index: pager_endpoint, ..v.threads[thrd_ptr] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(set_pager_step_pre); reveal(set_pager_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(set_pager_step_pre); reveal(set_pager_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `set_pager_step_lr` preserves isolation.
pub proof fn set_pager_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pager_endpoint: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        set_pager_step_pre(old_u, cpu_id),
        set_pager_step(old_u, new_u, cpu_id, pager_endpoint),
    ensures isolated(new_u, a, b),
{
    reveal(set_pager_step_pre); reveal(set_pager_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}
} // verus!
