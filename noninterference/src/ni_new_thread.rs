use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_thread::syscall_new_thread::syscall_new_thread_spec::*;
use crate::ni_thread_exit::{thread_exit_holders_shrunk_implies_isolated_preserved, endpoint_holders_kept_implies_endpoint_iso_preserved,
    endpoint_gains_threads_of_holder_domain_implies_endpoint_iso_preserved};

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn new_thread_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::NewThreadFinish => StepChoice::Thread(new_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0].owned_thrds.last()),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn new_thread_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering thread creation on a cpu of `a` locks only objects of `a` and an endpoint its running
/// thread holds, so it leaves the view of `b` unchanged.
pub proof fn new_thread_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_thread_enter_step_pre(old_u, cpu_id, ep_idx),
        new_thread_enter_step(old_u, new_u, cpu_id, regs, uses_fp, ep_idx),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// Equal views of `b` and the same thread creation entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The endpoint it locks is one the running thread holds, so the view of `b` holds it.
pub proof fn new_thread_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_thread_enter_step_pre(u1, cpu_id, ep_idx), new_thread_enter_step(u1, n1, cpu_id, regs, uses_fp, ep_idx),
        new_thread_enter_step_pre(u2, cpu_id, ep_idx), new_thread_enter_step(u2, n2, cpu_id, regs, uses_fp, ep_idx),
        step_choice(StepLabel::NewThreadEnter { regs, uses_fp, endpoint_index: ep_idx }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::NewThreadEnter { regs, uses_fp, endpoint_index: ep_idx }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewThreadEnter { regs, uses_fp, endpoint_index: ep_idx }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let (prc_ptr, thrd_ptr) = (cpu.current_prc->Some_0, cpu.current_thrd->Some_0);
        let thread = v.threads[thrd_ptr];
        let locked = LockStateU::WriteLocked { writer: cpu_id };
        let ep_ptr = thread.edp_descriptors[ep_idx->Some_0 as int]->Some_0;
        let endpoint = EndpointU { lock_state: locked, ..v.held_endpoints[thrd_ptr][ep_idx->Some_0 as int]->Some_0 };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: locked, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: locked, ..v.processes[prc_ptr] }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: Some(SyscallProgress::NewThread { regs, uses_fp, edp_idx: ep_idx }), ..thread }),
            endpoints: if ep_idx is Some && v.endpoints.dom().contains(ep_ptr) { v.endpoints.insert(ep_ptr, endpoint) } else { v.endpoints },
            held_endpoints: if ep_idx is Some {
                Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat,
                    |i: int| if v.threads[t].edp_descriptors[i] == Some(ep_ptr) { Some(endpoint) } else { v.held_endpoints[t][i] }))
            } else { v.held_endpoints }, ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `new_thread_enter_step_lr` preserves isolation.
pub proof fn new_thread_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, regs: Registers, uses_fp: bool, ep_idx: Option<EndpointIdx>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_thread_enter_step_pre(old_u, cpu_id, ep_idx),
        new_thread_enter_step(old_u, new_u, cpu_id, regs, uses_fp, ep_idx),
    ensures isolated(new_u, a, b),
{
    reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom());
    thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
}

/// Finishing thread creation on a cpu of `a` adds a thread of `a` that holds only an endpoint the
/// running thread holds, so it leaves the view of `b` unchanged.
pub proof fn new_thread_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_thread_exit_step_pre(old_u, cpu_id),
        new_thread_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf); }

/// The view of `b` after a thread creation finish on a cpu of `b` that creates the thread `choice`.
#[verifier::opaque]
pub open spec fn new_thread_finish_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let (ctn_ptr, prc_ptr, thrd_ptr, new_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0, cpu.current_thrd->Some_0, choice->Thread_0);
    let thread = v.threads[thrd_ptr];
    let progress = thread.syscall_progress->Some_0;
    let ep = match progress->NewThread_edp_idx { Some(i) => thread.edp_descriptors[i as int], None => None };
    let held = v.held_endpoints[thrd_ptr][progress->NewThread_edp_idx->Some_0 as int]->Some_0;
    let endpoint = EndpointU { owning_thrds: held.owning_thrds.insert((new_ptr, 0usize)), lock_state: LockStateU::Unlocked, ..held };
    let container = v.containers[ctn_ptr];
    let new_thread = ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_ctn: ctn_ptr,
        owning_prc: prc_ptr, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        edp_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { ep } else { None }),
        blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pager_edp_idx: None, pending_ret: None, regs: progress->NewThread_regs,
        fp: if progress->NewThread_uses_fp { Some(fp_init_state()) } else { None }, syscall_progress: None, being_killed: false,
    };
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        containers: v.containers.insert(ctn_ptr, ContainerU {
            owned_thrds: container.owned_thrds.insert(new_ptr), run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(new_ptr)), ..container
        }),
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, owned_thrds: v.processes[prc_ptr].owned_thrds.push(new_ptr), ..v.processes[prc_ptr] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, quota_4k: (thread.quota_4k as int - 1) as usize, syscall_progress: None, ..thread })
            .insert(new_ptr, new_thread),
        endpoints: if ep is Some && v.endpoints.dom().contains(ep->Some_0) { v.endpoints.insert(ep->Some_0, endpoint) } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom().insert(new_ptr), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if t == new_ptr { if i == 0 && ep is Some { Some(endpoint) } else { None } }
            else if ep is Some && v.threads[t].edp_descriptors[i] == ep { Some(endpoint) } else { v.held_endpoints[t][i] })), ..v
    }
}

/// The view of `b` after a thread creation finish on a cpu of `b` is `new_thread_finish_post_view` of its view before.
pub proof fn new_thread_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        new_thread_exit_step_pre(u, cpu_id), new_thread_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == new_thread_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewThreadFinish, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= new_thread_finish_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::NewThreadFinish, u, n, cpu_id, b))) by {
        reveal(new_thread_finish_post_view); reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    };
}

/// Equal views of `b` and the same thread creation finish, taken by a cpu of `b` in both states and creating the same
/// thread, give equal views of `b` afterwards.
pub proof fn new_thread_finish_steps_from_equal_views_and_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        new_thread_exit_step_pre(u1, cpu_id), new_thread_exit_step(u1, n1, cpu_id),
        new_thread_exit_step_pre(u2, cpu_id), new_thread_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::NewThreadFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::NewThreadFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::NewThreadFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    new_thread_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    new_thread_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `new_thread_finish_step_lr` preserves isolation.
pub proof fn new_thread_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        new_thread_exit_step_pre(old_u, cpu_id),
        new_thread_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    reveal(kernel_u_ipc_transit_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let thread = old_u.thrd_mp[thrd_ptr];
    let ep_idx = thread.syscall_progress->Some_0->NewThread_edp_idx;
    if ep_idx is Some && thread.edp_descriptors[ep_idx->Some_0 as int] is Some {
        endpoint_gains_threads_of_holder_domain_implies_endpoint_iso_preserved(old_u, new_u, a, b, thread.edp_descriptors[ep_idx->Some_0 as int]->Some_0, thrd_ptr, ep_idx->Some_0);
    } else { endpoint_holders_kept_implies_endpoint_iso_preserved(old_u, new_u, a, b); }
}

/// The thread creation result of a running cpu of `b` reads only the view of `b`.
pub proof fn new_thread_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, ep_idx: Option<EndpointIdx>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures new_thread_syscall_result(u1, cpu_id, ep_idx) == new_thread_syscall_result(u2, cpu_id, ep_idx),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
