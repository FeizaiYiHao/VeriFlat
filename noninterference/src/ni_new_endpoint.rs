use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_thread::syscall_new_endpoint::syscall_new_endpoint_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn new_endpoint_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    match label {
        StepLabel::NewEndpointFinish => StepChoice::Endpoint(
            new_u.thread_map[thrd_ptr].endpoint_descriptors[old_u.thread_map[thrd_ptr].syscall_progress->Some_0->NewEndpoint_slot as int]->Some_0),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn new_endpoint_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering endpoint creation on a cpu of `a` locks only the running thread with its process and
/// container, all of `a`, so it leaves the view of `b` unchanged.
pub proof fn new_endpoint_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_enter_step_pre(old_u, cpu_id, ep_idx),
        new_endpoint_enter_step(old_u, new_u, cpu_id, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same endpoint creation entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn new_endpoint_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    slot: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_endpoint_enter_step_pre(u1, cpu_id, slot), new_endpoint_enter_step(u1, n1, cpu_id, slot),
        new_endpoint_enter_step_pre(u2, cpu_id, slot), new_endpoint_enter_step(u2, n2, cpu_id, slot),
        step_choice(StepLabel::NewEndpointEnter { slot }, u1, n1, cpu_id, b) == step_choice(StepLabel::NewEndpointEnter { slot }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewEndpointEnter { slot }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let (ctn_ptr, prc_ptr, thrd_ptr) = (cpu.owning_container, cpu.current_process->Some_0, cpu.current_thread->Some_0);
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            containers: v.containers.insert(ctn_ptr, ContainerU {
                lock_state: locked, lock_process_owner: Some(LockOwnerId::Some(v.processes[prc_ptr].depth)), ..v.containers[ctn_ptr]
            }),
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: locked, ..v.processes[prc_ptr] }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::NewEndpoint { slot }), ..v.threads[thrd_ptr] }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `new_endpoint_enter_step_lr` preserves isolation.
pub proof fn new_endpoint_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_enter_step_pre(old_u, cpu_id, ep_idx),
        new_endpoint_enter_step(old_u, new_u, cpu_id, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Finishing endpoint creation on a cpu of `a` adds a fresh endpoint of `a` held only by the running
/// thread, so it leaves the view of `b` unchanged.
pub proof fn new_endpoint_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_finish_step_pre(old_u, cpu_id),
        new_endpoint_finish_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_endpoint_finish_step_pre); reveal(new_endpoint_finish_step); reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same endpoint creation finish, taken by a cpu of `b` in both states and creating the same
/// endpoint, give equal views of `b` afterwards.
pub proof fn new_endpoint_finish_steps_from_equal_views_and_endpoint_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_endpoint_finish_step_pre(u1, cpu_id), new_endpoint_finish_step(u1, n1, cpu_id),
        new_endpoint_finish_step_pre(u2, cpu_id), new_endpoint_finish_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewEndpointFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewEndpointFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewEndpointFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let (ctn_ptr, prc_ptr, thrd_ptr, ep_ptr) = (cpu.owning_container, cpu.current_process->Some_0, cpu.current_thread->Some_0, choice->Endpoint_0);
        let thread = v.threads[thrd_ptr];
        let ep_idx = thread.syscall_progress->Some_0->NewEndpoint_slot;
        let endpoint = EndpointU {
            lock_state: LockStateU::Unlocked, queue: Seq::empty(), queue_state: EndpointState::RECEIVE, owning_threads: set![(thrd_ptr, ep_idx)],
            owning_container: ctn_ptr, killed: false,
        };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(ctn_ptr, ContainerU {
                lock_state: LockStateU::Unlocked, lock_process_owner: None, owned_endpoints: v.containers[ctn_ptr].owned_endpoints.insert(ep_ptr), ..v.containers[ctn_ptr]
            }),
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..v.processes[prc_ptr] }),
            threads: v.threads.insert(thrd_ptr, ThreadU {
                lock_state: LockStateU::Unlocked, quota_4k: (thread.quota_4k as int - 1) as usize, endpoint_descriptors: thread.endpoint_descriptors.update(ep_idx as int, Some(ep_ptr)),
                syscall_progress: None, ..thread
            }),
            endpoints: v.endpoints.insert(ep_ptr, endpoint),
            held_endpoints: v.held_endpoints.insert(thrd_ptr, Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
                if i == ep_idx { if thread.endpoint_descriptors.update(ep_idx as int, Some(ep_ptr))[i] is Some { Some(endpoint) } else { None } } else { v.held_endpoints[thrd_ptr][i] })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::NewEndpointFinish, u1, n1, cpu_id, b))) by {
        reveal(new_endpoint_finish_step_pre); reveal(new_endpoint_finish_step); reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::NewEndpointFinish, u2, n2, cpu_id, b))) by {
        reveal(new_endpoint_finish_step_pre); reveal(new_endpoint_finish_step); reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    };
}

/// The step of `new_endpoint_finish_step_lr` preserves isolation.
pub proof fn new_endpoint_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_finish_step_pre(old_u, cpu_id),
        new_endpoint_finish_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_endpoint_finish_step_pre); reveal(new_endpoint_finish_step); reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The endpoint creation result of a running cpu of `b` reads only the view of `b`.
pub proof fn new_endpoint_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_array[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures new_endpoint_syscall_result(u1, cpu_id, ep_idx) == new_endpoint_syscall_result(u2, cpu_id, ep_idx),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.containers.dom().contains(cpu.owning_container) && v1.containers[cpu.owning_container] == v2.containers[cpu.owning_container]
        &&& v1.processes.dom().contains(cpu.current_process->Some_0) && v1.processes[cpu.current_process->Some_0] == v2.processes[cpu.current_process->Some_0]
        &&& v1.threads.dom().contains(cpu.current_thread->Some_0) && v1.threads[cpu.current_thread->Some_0] == v2.threads[cpu.current_thread->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
