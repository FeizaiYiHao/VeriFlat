use vstd::prelude::*;
use crate::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_set_pager_spec::*;

verus! {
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
