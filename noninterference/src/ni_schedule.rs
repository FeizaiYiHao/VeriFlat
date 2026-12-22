use vstd::prelude::*;
use crate::*;
use veriflat_syscall_schedule::syscall_schedule::syscall_schedule_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn schedule_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn schedule_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Switching a cpu of `a` to the head of its container's local scheduler shard leaves the view of `b` unchanged.
pub proof fn schedule_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_pcid: Option<Pcid>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        schedule_step_pre(old_u, cpu_id),
        schedule_step(old_u, new_u, cpu_id, flushed_pcid),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_context_switch_changed); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `schedule` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn schedule_post_view(v: DomainView, cpu_id: CpuId, flushed_pcid: Option<Pcid>) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let c = v.containers[cpu.owning_ctn];
    let queue = c.run_queues[cpu_id as int];
    let next = v.threads[queue[0]];
    let requeued = match cpu.current_thrd {
        Some(prev) => v.threads.insert(prev, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..v.threads[prev] }),
        None => v.threads,
    };
    DomainView {
        containers: v.containers.insert(cpu.owning_ctn, ContainerU {
            run_queues: c.run_queues.update(cpu_id as int, match cpu.current_thrd { Some(prev) => queue.skip(1).push(prev), None => queue.skip(1) }), ..c
        }),
        threads: requeued.insert(queue[0], ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, pending_ret: None, ..next }),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU {
            state: CpuState::Running, op: CpuOpState::Trap, current_prc: Some(next.owning_prc), current_thrd: Some(queue[0]), ..cpu
        })),
        ..v
    }
}

/// The view of `b` after a `schedule` step on a cpu of `b` is `schedule_post_view` of its view before.
pub proof fn schedule_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, flushed_pcid: Option<Pcid>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        schedule_step_pre(u, cpu_id), schedule_step(u, n, cpu_id, flushed_pcid),
    ensures domain_view(n, b) == schedule_post_view(domain_view(u, b), cpu_id, flushed_pcid),
{
    assert(domain_view(n, b) =~~= schedule_post_view(domain_view(u, b), cpu_id, flushed_pcid)) by {
        reveal(schedule_post_view); reveal(kernel_u_context_switch_changed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same switch, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the cpu, its
/// container's shard `cpu_id`, its head, and the thread it requeues all lie in `b`.
pub proof fn schedule_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    flushed_pcid: Option<Pcid>, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        schedule_step_pre(u1, cpu_id), schedule_step(u1, n1, cpu_id, flushed_pcid),
        schedule_step_pre(u2, cpu_id), schedule_step(u2, n2, cpu_id, flushed_pcid),
        step_choice(StepLabel::Schedule { flushed_pcid }, u1, n1, cpu_id, b) == step_choice(StepLabel::Schedule { flushed_pcid }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Schedule { flushed_pcid }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    schedule_step_implies_domain_view_is_post_view(u1, n1, cpu_id, flushed_pcid, b);
    schedule_step_implies_domain_view_is_post_view(u2, n2, cpu_id, flushed_pcid, b);
}

/// The step of `schedule_step_lr` preserves isolation.
pub proof fn schedule_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_pcid: Option<Pcid>, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        schedule_step_pre(old_u, cpu_id),
        schedule_step(old_u, new_u, cpu_id, flushed_pcid),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_context_switch_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The scheduling result of a cpu of `b` reads only the view of `b`: its current process and thread, its
/// container's scheduler shard `cpu_id`, and that shard's head, which that container owns.
pub proof fn schedule_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures schedule_syscall_result(u1, cpu_id) == schedule_syscall_result(u2, cpu_id),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
        &&& cpu.current_prc is Some ==> v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& cpu.current_prc is Some ==> v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_cpu_current_pair_wf); };
    assert({
        let queue = u1.ctn_mp[u1.cpu_arr[cpu_id as int].owning_ctn].run_queues[cpu_id as int];
        queue.len() > 0 ==> queue.contains(queue[0])
    }) by { reveal(kernel_u_cpu_ownership_wf); };
    assert({
        let queue = u1.ctn_mp[u1.cpu_arr[cpu_id as int].owning_ctn].run_queues[cpu_id as int];
        queue.len() > 0 ==> u1.thrd_mp.dom().contains(queue[0]) && u1.thrd_mp[queue[0]].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); };
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let queue = u1.ctn_mp[u1.cpu_arr[cpu_id as int].owning_ctn].run_queues[cpu_id as int];
        queue.len() > 0 ==> queue.contains(queue[0]) && v1.threads.dom().contains(queue[0]) && v1.threads[queue[0]] == v2.threads[queue[0]]
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); };
}
} // verus!
