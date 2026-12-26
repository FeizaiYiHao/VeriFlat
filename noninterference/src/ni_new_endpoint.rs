use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_thread::syscall_new_endpoint::syscall_new_endpoint_spec::*;

use crate::ni_thread_exit::new_endpoint_of_domain_implies_endpoint_iso_preserved;
verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn new_endpoint_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    match label {
        StepLabel::NewEndpointFinish => StepChoice::Endpoint(
            new_u.thrd_mp[thrd_ptr].edp_descriptors[old_u.thrd_mp[thrd_ptr].syscall_progress->Some_0->NewEndpoint_edp_idx as int]->Some_0),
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

/// Entering endpoint creation on a cpu of `a`, which holds itself and its container, locks only the running thread with its
/// process, both of `a`, so it leaves the view of `b` unchanged.
pub proof fn new_endpoint_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_enter_step_pre(old_u, cpu_id, ep_idx),
        new_endpoint_enter_step(old_u, new_u, cpu_id, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `new_endpoint_enter` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn new_endpoint_enter_post_view(v: DomainView, cpu_id: CpuId, slot: EndpointIdx) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let (prc_ptr, thrd_ptr) = (cpu.current_prc->Some_0, cpu.current_thrd->Some_0);
    let locked = LockStateU::WriteLocked { writer: cpu_id };
    DomainView {
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: locked, ..v.processes[prc_ptr] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::NewEndpoint { edp_idx: slot }), ..v.threads[thrd_ptr] }), ..v
    }
}

/// The view of `b` after a `new_endpoint_enter` step on a cpu of `b` is `new_endpoint_enter_post_view` of its view before.
pub proof fn new_endpoint_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, slot: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_endpoint_enter_step_pre(u, cpu_id, slot), new_endpoint_enter_step(u, n, cpu_id, slot),
    ensures domain_view(n, b) == new_endpoint_enter_post_view(domain_view(u, b), cpu_id, slot),
{
    assert(domain_view(n, b) =~~= new_endpoint_enter_post_view(domain_view(u, b), cpu_id, slot)) by {
        reveal(new_endpoint_enter_post_view); reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same endpoint creation entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn new_endpoint_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    slot: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_endpoint_enter_step_pre(u1, cpu_id, slot), new_endpoint_enter_step(u1, n1, cpu_id, slot),
        new_endpoint_enter_step_pre(u2, cpu_id, slot), new_endpoint_enter_step(u2, n2, cpu_id, slot),
        step_choice(StepLabel::NewEndpointEnter { slot }, u1, n1, cpu_id, b) == step_choice(StepLabel::NewEndpointEnter { slot }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewEndpointEnter { slot }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    new_endpoint_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, slot, b);
    new_endpoint_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, slot, b);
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
/// thread and releases its process and thread, so it leaves the view of `b` unchanged.
pub proof fn new_endpoint_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_exit_step_pre(old_u, cpu_id),
        new_endpoint_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// The view of `b` after an endpoint creation finish on a cpu of `b` that creates the endpoint `choice`.
#[verifier::opaque]
pub open spec fn new_endpoint_finish_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let (ctn_ptr, prc_ptr, thrd_ptr, ep_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0, cpu.current_thrd->Some_0, choice->Endpoint_0);
    let thread = v.threads[thrd_ptr];
    let ep_idx = thread.syscall_progress->Some_0->NewEndpoint_edp_idx;
    let endpoint = EndpointU {
        lock_state: LockStateU::Unlocked, queue: Seq::empty(), queue_state: EndpointState::RECEIVE, owning_thrds: set![(thrd_ptr, ep_idx)],
        owning_ctn: ctn_ptr, being_killed: false,
    };
    DomainView {
        containers: v.containers.insert(ctn_ptr, ContainerU { owned_edps: v.containers[ctn_ptr].owned_edps.insert(ep_ptr), ..v.containers[ctn_ptr] }),
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..v.processes[prc_ptr] }),
        threads: v.threads.insert(thrd_ptr, ThreadU {
            lock_state: LockStateU::Unlocked, quota_4k: (thread.quota_4k as int - 1) as usize, edp_descriptors: thread.edp_descriptors.update(ep_idx as int, Some(ep_ptr)),
            syscall_progress: None, ..thread
        }),
        endpoints: v.endpoints.insert(ep_ptr, endpoint),
        held_endpoints: v.held_endpoints.insert(thrd_ptr, Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if i == ep_idx { if thread.edp_descriptors.update(ep_idx as int, Some(ep_ptr))[i] is Some { Some(endpoint) } else { None } } else { v.held_endpoints[thrd_ptr][i] })), ..v
    }
}

/// The view of `b` after an endpoint creation finish on a cpu of `b` is `new_endpoint_finish_post_view` of its view before.
pub proof fn new_endpoint_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_endpoint_exit_step_pre(u, cpu_id), new_endpoint_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_endpoint_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewEndpointFinish, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= new_endpoint_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewEndpointFinish, u, n, cpu_id, b))) by {
        reveal(new_endpoint_finish_post_view); reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step);
        reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    };
}

/// Equal views of `b` and the same endpoint creation finish, taken by a cpu of `b` in both states and creating the same
/// endpoint, give equal views of `b` afterwards.
pub proof fn new_endpoint_finish_steps_from_equal_views_and_endpoint_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_endpoint_exit_step_pre(u1, cpu_id), new_endpoint_exit_step(u1, n1, cpu_id),
        new_endpoint_exit_step_pre(u2, cpu_id), new_endpoint_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewEndpointFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewEndpointFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewEndpointFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    new_endpoint_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    new_endpoint_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `new_endpoint_finish_step_lr` preserves isolation.
pub proof fn new_endpoint_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_endpoint_exit_step_pre(old_u, cpu_id),
        new_endpoint_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let edp_idx = old_u.thrd_mp[thrd_ptr].syscall_progress->Some_0->NewEndpoint_edp_idx;
    new_endpoint_of_domain_implies_endpoint_iso_preserved(old_u, new_u, a, b, new_u.thrd_mp[thrd_ptr].edp_descriptors[edp_idx as int]->Some_0);
}

/// The endpoint creation result of a running cpu of `b` reads only the view of `b` at entry (`u1`) and in the state its second
/// section starts from (`m1`), where the cpu still runs the same thread of the same process and container.
pub proof fn new_endpoint_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, ep_idx: EndpointIdx, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
            &&& m1.cpu_arr[cpu_id as int].current_thrd == u1.cpu_arr[cpu_id as int].current_thrd
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures new_endpoint_syscall_result(u1, m1, cpu_id, ep_idx) == new_endpoint_syscall_result(u2, m2, cpu_id, ep_idx),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let cpu = u1.cpu_arr[cpu_id as int];
            &&& v1.cpus[cpu_id as int] == Some(cpu)
            &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
            &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
            &&& w1.containers.dom().contains(cpu.owning_ctn) && w1.containers[cpu.owning_ctn] == w2.containers[cpu.owning_ctn]
            &&& w1.processes.dom().contains(cpu.current_prc->Some_0) && w1.processes[cpu.current_prc->Some_0] == w2.processes[cpu.current_prc->Some_0]
            &&& w1.threads.dom().contains(cpu.current_thrd->Some_0) && w1.threads[cpu.current_thrd->Some_0] == w2.threads[cpu.current_thrd->Some_0]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
    }
}
} // verus!
