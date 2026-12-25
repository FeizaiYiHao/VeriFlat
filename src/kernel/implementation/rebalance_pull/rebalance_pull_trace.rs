use vstd::prelude::*;
use crate::*;
use super::rebalance_pull_spec::*;
use super::rebalance_pull::RebalanceResult;
verus! {
/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn rebalance_pull_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: RebalanceResult)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
            let queues = scheduler_shards_of(krnl.sched_mp.spec_index(krnl.ctn_mp.spec_index(c.owning_ctn).view_rodata().view().sched_ptr));
            let victim_cpu_id = first_nonempty_shard(queues, 0, cpu_id);
            let head = queues[victim_cpu_id->Some_0 as int][0];
            let ready = c.state is Idle && queues[cpu_id as int].len() == 0 && victim_cpu_id is Some && index_valid(NUM_CPUS, victim_cpu_id->Some_0) && queues[victim_cpu_id->Some_0 as int].len() > 0;
            let marked = krnl.cpu_arr.spec_index(cpu_id).view().being_killed();
            &&& c.state is Idle ==> krnl.ctn_mp.dom().contains(c.owning_ctn)
            &&& ready ==> krnl.thrd_mp.dom().contains(head)
            &&& (ret is Pulled) == (!marked && ready && !krnl.thrd_mp.spec_index(head).being_killed())
            &&& (ret is Refused) == (marked || (ready && krnl.thrd_mp.spec_index(head).being_killed()))
            &&& ret is Pulled ==> ret->Pulled_thrd_ptr == head
        },
    ensures
        rebalance_pull_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    let queues = scheduler_shards_of(krnl.sched_mp.spec_index(krnl.ctn_mp.spec_index(c.owning_ctn).view_rodata().view().sched_ptr));
    let victim_cpu_id = first_nonempty_shard(queues, 0, cpu_id);
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(krnl, c.owning_ctn); }
    if victim_cpu_id is Some && index_valid(NUM_CPUS, victim_cpu_id->Some_0) && queues[victim_cpu_id->Some_0 as int].len() > 0 && krnl.thrd_mp.dom().contains(queues[victim_cpu_id->Some_0 as int][0]) {
        kernel_thread_projection_at(krnl, queues[victim_cpu_id->Some_0 as int][0]);
    }
}

/// The pull wrapper's user-view facts are exactly the pull step on `pre`/`post`.
pub(super) proof fn rebalance_pull_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        kernel_u_rebalance_pull_changed(pre, post, cpu_id, victim_cpu_id, thrd_ptr),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let queues = pre.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& index_valid(NUM_CPUS, victim_cpu_id)
            &&& victim_cpu_id != cpu_id
            &&& cpu.lock_state is Unlocked
            &&& cpu.state is Idle
            &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
            &&& queues[cpu_id as int].len() == 0
            &&& first_nonempty_shard(queues, 0, cpu_id) == Some(victim_cpu_id)
            &&& queues[victim_cpu_id as int].len() > 0
            &&& queues[victim_cpu_id as int][0] == thrd_ptr
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is Unlocked
            &&& !thread.being_killed
            &&& thread.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
            &&& thread.owning_ctn == cpu.owning_ctn
        },
    ensures
        rebalance_pull_step_pre(pre, cpu_id),
        rebalance_pull_step(pre, post, cpu_id),
{ reveal(rebalance_pull_step_pre); }

/// The one step pushed since `before` is the complete pulling trace.
pub(super) proof fn rebalance_pull_trace_pull_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        rebalance_pull_step_pre(pre, cpu_id),
        rebalance_pull_step(pre, post, cpu_id),
    ensures
        rebalance_pull_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, true),
{ reveal(rebalance_pull_syscall_trace); }

/// A call that pulls nothing records no step.
pub(super) proof fn rebalance_pull_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId)
    requires
        trace.len() == 0,
    ensures
        rebalance_pull_syscall_trace(trace, pre, pre, cpu_id, false),
{ reveal(rebalance_pull_syscall_trace); }
} // verus!
