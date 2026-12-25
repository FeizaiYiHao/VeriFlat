use vstd::prelude::*;
use crate::*;
use super::syscall_schedule_spec::*;
use super::syscall_schedule::ScheduleResult;
verus! {
/// Each return path's entry-state K facts give its value as the user-view result.
pub(super) proof fn schedule_result_from_k(krnl: &KernelK, cpu_id: CpuId, ret: ScheduleResult)
    requires
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let c = cpu.view().view();
            let prc_ptr = c.current_prc->Some_0;
            let thrd_ptr = c.current_thrd->Some_0;
            let queue = scheduler_shards_of(krnl.sched_mp.spec_index(krnl.ctn_mp.spec_index(c.owning_ctn).view_rodata().view().sched_ptr))[cpu_id as int];
            let dead = c.current_prc is Some && (krnl.prc_mp.spec_index(prc_ptr).being_killed() || krnl.thrd_mp.spec_index(thrd_ptr).being_killed());
            let empty = queue.len() == 0 || krnl.thrd_mp.spec_index(queue[0]).being_killed();
            &&& !cpu.being_killed() && c.current_prc is Some ==> c.current_thrd is Some && krnl.prc_mp.dom().contains(prc_ptr)
            &&& !cpu.being_killed() && c.current_prc is Some && !krnl.prc_mp.spec_index(prc_ptr).being_killed() ==> krnl.thrd_mp.dom().contains(thrd_ptr)
            &&& !cpu.being_killed() && !dead ==> krnl.ctn_mp.dom().contains(c.owning_ctn) && (queue.len() > 0 ==> krnl.thrd_mp.dom().contains(queue[0]))
            &&& !cpu.being_killed() && c.state is Idle ==> krnl.ctn_mp.dom().contains(c.owning_ctn) && (queue.len() > 0 ==> krnl.thrd_mp.dom().contains(queue[0]))
            &&& ret is Refused ==> cpu.being_killed() || (c.state is Idle && queue.len() > 0 && krnl.thrd_mp.spec_index(queue[0]).being_killed())
            &&& ret is Idle ==> !cpu.being_killed() && c.state is Idle && (dead || empty) && !(queue.len() > 0 && krnl.thrd_mp.spec_index(queue[0]).being_killed())
            &&& ret is Continue ==> !cpu.being_killed() && !(c.state is Idle) && (dead || empty)
            &&& ret is Switched ==> !cpu.being_killed() && !dead && !empty && ret == (ScheduleResult::Switched { thrd_ptr: queue[0], syscall_return: krnl.thrd_mp.spec_index(queue[0]).view().pending_ret })
        },
    ensures
        schedule_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id) == ret,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    let queue = scheduler_shards_of(krnl.sched_mp.spec_index(krnl.ctn_mp.spec_index(c.owning_ctn).view_rodata().view().sched_ptr))[cpu_id as int];
    kernel_cpu_projection_at(krnl, cpu_id);
    if krnl.ctn_mp.dom().contains(c.owning_ctn) { kernel_container_projection_at(krnl, c.owning_ctn); }
    if krnl.prc_mp.dom().contains(c.current_prc->Some_0) { kernel_process_projection_at(krnl, c.current_prc->Some_0); }
    if krnl.thrd_mp.dom().contains(c.current_thrd->Some_0) { kernel_thread_projection_at(krnl, c.current_thrd->Some_0); }
    if queue.len() > 0 && krnl.thrd_mp.dom().contains(queue[0]) { kernel_thread_projection_at(krnl, queue[0]); }
}

/// The context-switch wrapper's user-view facts are exactly the schedule step on `pre`/`post`.
pub(super) proof fn schedule_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires
        kernel_u_context_switch_changed(pre, post, cpu_id, next_thread, flushed_pcid),
        {
            let cpu = pre.cpu_arr[cpu_id as int];
            let container = pre.ctn_mp.spec_index(cpu.owning_ctn);
            let next = pre.thrd_mp.spec_index(next_thread);
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu.lock_state is Unlocked
            &&& !(cpu.state is Off)
            &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
            &&& container.run_queues[cpu_id as int].len() > 0
            &&& container.run_queues[cpu_id as int][0] == next_thread
            &&& pre.thrd_mp.dom().contains(next_thread)
            &&& next.lock_state is Unlocked
            &&& !next.being_killed
            &&& next.state is SCHEDULED
            &&& next.owning_ctn == cpu.owning_ctn
            &&& pre.prc_mp.dom().contains(next.owning_prc)
            &&& cpu.current_thrd != Some(next_thread)
            &&& cpu.current_prc is Some == cpu.current_thrd is Some
            &&& (cpu.current_thrd is Some ==> {
                let prev = pre.thrd_mp.spec_index(cpu.current_thrd.unwrap());
                &&& pre.thrd_mp.dom().contains(cpu.current_thrd.unwrap())
                &&& prev.lock_state is Unlocked
                &&& !prev.being_killed
                &&& prev.state == (ThreadState::RUNNING { cpu_id })
                &&& prev.owning_prc == cpu.current_prc.unwrap()
                &&& pre.prc_mp.dom().contains(cpu.current_prc.unwrap())
                &&& pre.prc_mp.spec_index(cpu.current_prc.unwrap()).lock_state is Unlocked
                &&& !pre.prc_mp.spec_index(cpu.current_prc.unwrap()).being_killed
            })
        },
    ensures
        schedule_step_pre(pre, cpu_id),
        schedule_step(pre, post, cpu_id, flushed_pcid),
{ reveal(schedule_step_pre); }

/// The one step pushed since `before` is the complete switching trace.
pub(super) proof fn schedule_trace_switch_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, flushed_pcid: Option<Pcid>)
    requires
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        schedule_step_pre(pre, cpu_id),
        schedule_step(pre, post, cpu_id, flushed_pcid),
    ensures
        schedule_syscall_trace(steps.view().subrange(before.len() as int, steps.view().len() as int), pre, post, cpu_id, true, flushed_pcid),
{ reveal(schedule_syscall_trace); }

/// A call that does not switch records no step.
pub(super) proof fn schedule_trace_stutter(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId)
    requires
        trace.len() == 0,
    ensures
        schedule_syscall_trace(trace, pre, pre, cpu_id, false, None),
{ reveal(schedule_syscall_trace); }
} // verus!
