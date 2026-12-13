use vstd::prelude::*;
use crate::*;
use veriflat_syscall_schedule::rebalance_pull::rebalance_pull_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn rebalance_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn rebalance_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Moving the head of another shard of the container of an Idle cpu of `a` onto that cpu's shard leaves the
/// view of `b` unchanged.
pub proof fn rebalance_pull_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        rebalance_pull_step_pre(old_u, cpu_id),
        rebalance_pull_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_rebalance_pull_changed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same pull, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the victim shard
/// is read from the cpu's container, and its head belongs to that container.
pub proof fn rebalance_pull_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        rebalance_pull_step_pre(u1, cpu_id), rebalance_pull_step(u1, n1, cpu_id),
        rebalance_pull_step_pre(u2, cpu_id), rebalance_pull_step(u2, n2, cpu_id),
        step_choice(StepLabel::RebalancePull, u1, n1, cpu_id, b) == step_choice(StepLabel::RebalancePull, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::RebalancePull, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let ctn_ptr = v.cpus[cpu_id as int]->Some_0.owning_container;
        let c = v.containers[ctn_ptr];
        let queues = c.scheduler;
        let victim = first_nonempty_shard(queues, 0, cpu_id)->Some_0;
        let thread = queues[victim as int][0];
        DomainView {
            containers: v.containers.insert(ctn_ptr, ContainerU {
                scheduler: queues.update(victim as int, queues[victim as int].skip(1)).update(cpu_id as int, queues[cpu_id as int].push(thread)), ..c
            }),
            threads: v.threads.insert(thread, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, ..v.threads[thread] }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_rebalance_pull_changed); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_rebalance_pull_changed); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `rebalance_pull_step_lr` preserves isolation.
pub proof fn rebalance_pull_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        rebalance_pull_step_pre(old_u, cpu_id),
        rebalance_pull_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_rebalance_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Moving the live head of an orphan shard of the container of a non-Off cpu of `a` onto that cpu's shard leaves the
/// view of `b` unchanged: the shards and the thread belong to that container.
pub proof fn orphan_pull_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, cursor: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        rebalance_orphan_pull_step_pre(old_u, cpu_id, cursor),
        rebalance_orphan_pull_step(old_u, new_u, cpu_id, cursor),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_rebalance_orphan_pull_changed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same orphan pull, taken by a cpu of `b` in both states, give equal views of `b` afterwards: the
/// victim shard is the same (`equal_views_implies_equal_first_orphan_shard`), and its head belongs to the cpu's container.
pub proof fn orphan_pull_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    cursor: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        rebalance_orphan_pull_step_pre(u1, cpu_id, cursor), rebalance_orphan_pull_step(u1, n1, cpu_id, cursor),
        rebalance_orphan_pull_step_pre(u2, cpu_id, cursor), rebalance_orphan_pull_step(u2, n2, cpu_id, cursor),
        step_choice(StepLabel::OrphanPull { cursor }, u1, n1, cpu_id, b) == step_choice(StepLabel::OrphanPull { cursor }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::OrphanPull { cursor }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, victim: CpuId| {
        let ctn_ptr = v.cpus[cpu_id as int]->Some_0.owning_container;
        let c = v.containers[ctn_ptr];
        let queues = c.scheduler;
        let thread = queues[victim as int][0];
        DomainView {
            containers: v.containers.insert(ctn_ptr, ContainerU {
                scheduler: queues.update(victim as int, queues[victim as int].skip(1)).update(cpu_id as int, queues[cpu_id as int].push(thread)), ..c
            }),
            threads: v.threads.insert(thread, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, ..v.threads[thread] }), ..v
        }
    };
    let ctn = u1.cpu_array[cpu_id as int].owning_container;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(orphan_victim(u1, ctn, cursor, cpu_id) == orphan_victim(u2, ctn, cursor, cpu_id)) by {
        equal_views_implies_equal_first_orphan_shard(u1, u2, b, ctn, cursor as int, cpu_id); equal_views_implies_equal_first_orphan_shard(u1, u2, b, ctn, 0, cpu_id);
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), orphan_victim(u1, ctn, cursor, cpu_id)->Some_0)) by {
        reveal(kernel_u_rebalance_orphan_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), orphan_victim(u2, ctn, cursor, cpu_id)->Some_0)) by {
        reveal(kernel_u_rebalance_orphan_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` give the same first orphan shard at or after `from` of a container `ctn` of `b`: a cpu serving `ctn` lies
/// in `b`, so whether a cpu serves `ctn` is read from the view.
pub proof fn equal_views_implies_equal_first_orphan_shard(u1: KernelU, u2: KernelU, b: RwLockContainerPtr, ctn: RwLockContainerPtr, from: int, own: CpuId)
    requires domain_view(u1, b) =~~= domain_view(u2, b), in_domain(u1, b, ctn), in_domain(u2, b, ctn),
    ensures first_orphan_shard(u1, ctn, from, own) == first_orphan_shard(u2, ctn, from, own),
    decreases NUM_CPUS - from,
{
    if 0 <= from < NUM_CPUS {
        assert(domain_view(u1, b).cpus[from] == domain_view(u2, b).cpus[from]);
        equal_views_implies_equal_first_orphan_shard(u1, u2, b, ctn, from + 1, own);
    }
}

/// The step of `orphan_pull_step_lr` preserves isolation.
pub proof fn orphan_pull_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, cursor: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        rebalance_orphan_pull_step_pre(old_u, cpu_id, cursor),
        rebalance_orphan_pull_step(old_u, new_u, cpu_id, cursor),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_rebalance_orphan_pull_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The pull result of a cpu of `b` reads only the view of `b`: the cpu, its container's shards, and the head
/// of the victim shard, which that container owns.
pub proof fn rebalance_pull_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures rebalance_pull_syscall_result(u1, cpu_id) == rebalance_pull_syscall_result(u2, cpu_id),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_array[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.containers.dom().contains(cpu.owning_container) && v1.containers[cpu.owning_container] == v2.containers[cpu.owning_container]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let queues = u1.container_map[u1.cpu_array[cpu_id as int].owning_container].scheduler;
        let victim = first_nonempty_shard(queues, 0, cpu_id)->Some_0;
        let head = queues[victim as int][0];
        index_valid(NUM_CPUS, victim) && queues[victim as int].len() > 0
            ==> queues[victim as int].contains(head) && v1.threads.dom().contains(head) && v1.threads[head] == v2.threads[head]
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); };
}
} // verus!
