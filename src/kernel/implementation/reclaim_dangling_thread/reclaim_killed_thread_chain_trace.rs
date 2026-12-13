use vstd::prelude::*;
use crate::*;

verus! {
/// Step `step` reclaims killed threads of `container` on cpu `cpu_id`, changing or removing no other thread, while that
/// cpu, its running thread, the lock modes, kill marks, and owning containers of the held `processes`, and the lock modes
/// and upper trees of the held `containers` keep their projection at `entry`.
pub open spec fn killed_thread_reclaim_step(
    step: KernelStep, entry: KernelU, cpu_id: CpuId, processes: Set<RwLockProcessPtr>, containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr,
) -> bool {
    let u = step.old_u;
    let current_thread = entry.cpu_arr[cpu_id as int].current_thrd->Some_0;
    &&& kernel_u_killed_thread_reclaim_step(u, step.new_u, cpu_id)
    &&& forall|t: RwLockThreadPtr| #![trigger u.thrd_mp[t]]
        u.thrd_mp.dom().contains(t) && (!step.new_u.thrd_mp.dom().contains(t) || step.new_u.thrd_mp[t] != u.thrd_mp[t]) ==> u.thrd_mp[t].owning_ctn == container
    &&& u.cpu_arr[cpu_id as int] == entry.cpu_arr[cpu_id as int]
    &&& u.thrd_mp.dom().contains(current_thread)
    &&& u.thrd_mp[current_thread] == entry.thrd_mp[current_thread]
    &&& u.ctn_mp.dom().contains(entry.thrd_mp[current_thread].owning_ctn)
    &&& forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] #![trigger u.prc_mp[p]] processes.contains(p) ==> {
        &&& u.prc_mp.dom().contains(p)
        &&& u.prc_mp[p].lock_state == entry.prc_mp[p].lock_state
        &&& u.prc_mp[p].being_killed == entry.prc_mp[p].being_killed
        &&& u.prc_mp[p].owning_ctn == entry.prc_mp[p].owning_ctn
        &&& u.prc_mp[p].depth == entry.prc_mp[p].depth
    }
    &&& forall|c: RwLockContainerPtr| #![trigger containers.contains(c)] #![trigger u.ctn_mp[c]] containers.contains(c) ==> {
        &&& u.ctn_mp.dom().contains(c)
        &&& u.ctn_mp[c].lock_state == entry.ctn_mp[c].lock_state
        &&& u.ctn_mp[c].uppertree_seq == entry.ctn_mp[c].uppertree_seq
    }
}

/// Every step of `steps` from `start` reclaims killed threads of `container` on cpu `cpu_id` while keeping its projection
/// at `entry`.
#[verifier::opaque]
pub open spec fn killed_thread_reclaim_partial_trace(
    steps: Seq<KernelStep>, start: int, entry: KernelU, cpu_id: CpuId, processes: Set<RwLockProcessPtr>, containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr,
) -> bool {
    forall|j: int| #![trigger steps[j]] start <= j < steps.len() ==> killed_thread_reclaim_step(steps[j], entry, cpu_id, processes, containers, container)
}

/// A trace from its own length on holds no step, so it is a partial killed thread reclaim trace.
pub(super) proof fn empty_steps_implies_killed_thread_reclaim_partial_trace(
    steps: Seq<KernelStep>, entry: KernelU, cpu_id: CpuId, processes: Set<RwLockProcessPtr>, containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr,
)
    ensures killed_thread_reclaim_partial_trace(steps, steps.len() as int, entry, cpu_id, processes, containers, container),
{ reveal(killed_thread_reclaim_partial_trace); }

/// A killed thread reclaim step `step` pushed after the partial trace of `before` from `start` extends it.
pub(super) proof fn reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(
    steps: Seq<KernelStep>, before: Seq<KernelStep>, start: int, step: KernelStep, entry: KernelU, cpu_id: CpuId, processes: Set<RwLockProcessPtr>,
    containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr,
)
    requires
        killed_thread_reclaim_partial_trace(before, start, entry, cpu_id, processes, containers, container),
        steps == before.push(step),
        killed_thread_reclaim_step(step, entry, cpu_id, processes, containers, container),
    ensures killed_thread_reclaim_partial_trace(steps, start, entry, cpu_id, processes, containers, container),
{ reveal(killed_thread_reclaim_partial_trace); }

/// A state that keeps the cpu `cpu_id` of `entry`, its trap-frame slot, and its running thread, the lock modes, kill marks, and owning
/// containers of the held `processes`, and the lock modes and upper trees of the held `containers` keeps the projection at
/// `entry` that a killed thread reclaim step from it needs.
pub(super) proof fn killed_thread_reclaim_step_pre_from_k(krnl: &KernelK, entry: &KernelK, cpu_id: CpuId, processes: Set<RwLockProcessPtr>, containers: Set<RwLockContainerPtr>)
    requires
        krnl.ctn_mp.dom().contains(entry.thrd_mp.spec_index(entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().owning_ctn),
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).view().view() == entry.cpu_arr.spec_index(cpu_id).view().view(),
        krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == entry.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == entry.cpu_arr.spec_index(cpu_id).view().being_killed(),
        krnl.cpu_op.view().view()[cpu_id as int] == entry.cpu_op.view().view()[cpu_id as int],
        !(entry.cpu_op.view().view()[cpu_id as int] is User),
        krnl.cpu_trap_frame.view().view()[cpu_id] == entry.cpu_trap_frame.view().view()[cpu_id],
        entry.thrd_mp.dom().contains(entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0),
        krnl.thrd_mp.dom().contains(entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0),
        ({
            let current_thread = entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
            &&& entry.thrd_mp.spec_index(current_thread).view().state == (ThreadState::RUNNING { cpu_id })
            &&& krnl.thrd_mp.spec_index(current_thread).view() == entry.thrd_mp.spec_index(current_thread).view()
            &&& krnl.thrd_mp.spec_index(current_thread).locking_thread() == entry.thrd_mp.spec_index(current_thread).locking_thread()
            &&& krnl.thrd_mp.spec_index(current_thread).being_killed() == entry.thrd_mp.spec_index(current_thread).being_killed()
        }),
        forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
            &&& krnl.prc_mp.dom().contains(p)
            &&& entry.prc_mp.dom().contains(p)
            &&& krnl.prc_mp.spec_index(p).locking_thread() == entry.prc_mp.spec_index(p).locking_thread()
            &&& krnl.prc_mp.spec_index(p).being_killed() == entry.prc_mp.spec_index(p).being_killed()
            &&& krnl.prc_mp.spec_index(p).view_rodata().view().owning_ctn == entry.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& krnl.prc_mp.spec_index(p).view_rodata().view().depth == entry.prc_mp.spec_index(p).view_rodata().view().depth
        },
        forall|c: RwLockContainerPtr| #![trigger containers.contains(c)] containers.contains(c) ==> {
            &&& krnl.ctn_mp.dom().contains(c)
            &&& entry.ctn_mp.dom().contains(c)
            &&& krnl.ctn_mp.spec_index(c).locking_thread() == entry.ctn_mp.spec_index(c).locking_thread()
            &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == entry.ctn_mp.spec_index(c).view().uppertree_seq
        },
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let e = kernel_k_to_kernel_u(*entry);
            let current_thread = e.cpu_arr[cpu_id as int].current_thrd->Some_0;
            &&& u.cpu_arr[cpu_id as int] == e.cpu_arr[cpu_id as int]
            &&& u.thrd_mp.dom().contains(current_thread)
            &&& u.thrd_mp[current_thread] == e.thrd_mp[current_thread]
            &&& u.ctn_mp.dom().contains(e.thrd_mp[current_thread].owning_ctn)
            &&& forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
                &&& u.prc_mp.dom().contains(p)
                &&& u.prc_mp[p].lock_state == e.prc_mp[p].lock_state
                &&& u.prc_mp[p].being_killed == e.prc_mp[p].being_killed
                &&& u.prc_mp[p].owning_ctn == e.prc_mp[p].owning_ctn
                &&& u.prc_mp[p].depth == e.prc_mp[p].depth
            }
            &&& forall|c: RwLockContainerPtr| #![trigger containers.contains(c)] containers.contains(c) ==> {
                &&& u.ctn_mp.dom().contains(c)
                &&& u.ctn_mp[c].lock_state == e.ctn_mp[c].lock_state
                &&& u.ctn_mp[c].uppertree_seq == e.ctn_mp[c].uppertree_seq
            }
        }),
{
    let current_thread = entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    kernel_process_container_lock_states_equal_implies_projected_lock_states_equal(krnl, entry, processes, containers);
    kernel_cpu_projection_at(krnl, cpu_id); kernel_cpu_projection_at(entry, cpu_id);
    kernel_thread_projection_at(krnl, current_thread); kernel_thread_projection_at(entry, current_thread);
    kernel_container_projection_at(krnl, entry.thrd_mp.spec_index(current_thread).view().owning_ctn);
}

/// One link of a killed thread reclaim chain of `container` recorded in `trace` extends the partial trace of `before`
/// from `start` at `entry`: the descriptor steps ending `desc` taken at `desc_entry`, the caller steps ending `caller`
/// taken at `caller_entry`, and the dangling thread step, once both entries agree with `entry`.
pub(super) proof fn killed_thread_reclaim_chain_trace(
    trace: Seq<KernelStep>, start: int, before: Seq<KernelStep>, desc: Seq<KernelStep>, caller: Seq<KernelStep>, entry: KernelU, desc_entry: KernelU,
    caller_entry: KernelU, cpu_id: CpuId, processes: Set<RwLockProcessPtr>, containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr,
)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, desc),
        kernel_steps_prefix_unchanged(desc, caller),
        kernel_steps_prefix_unchanged(caller, trace),
        trace.len() == caller.len() + 1,
        killed_thread_reclaim_partial_trace(before, start, entry, cpu_id, processes, containers, container),
        killed_thread_reclaim_partial_trace(desc, before.len() as int, desc_entry, cpu_id, processes, containers, container),
        killed_thread_reclaim_partial_trace(caller, desc.len() as int, caller_entry, cpu_id, processes, containers, container),
        killed_thread_reclaim_step(trace[caller.len() as int], entry, cpu_id, processes, containers, container),
        desc_entry.cpu_arr[cpu_id as int] == entry.cpu_arr[cpu_id as int],
        desc_entry.thrd_mp[entry.cpu_arr[cpu_id as int].current_thrd->Some_0] == entry.thrd_mp[entry.cpu_arr[cpu_id as int].current_thrd->Some_0],
        forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
            &&& desc_entry.prc_mp[p].lock_state == entry.prc_mp[p].lock_state
            &&& desc_entry.prc_mp[p].being_killed == entry.prc_mp[p].being_killed
            &&& desc_entry.prc_mp[p].owning_ctn == entry.prc_mp[p].owning_ctn
            &&& desc_entry.prc_mp[p].depth == entry.prc_mp[p].depth
        },
        forall|c: RwLockContainerPtr| #![trigger containers.contains(c)]
            containers.contains(c) ==> desc_entry.ctn_mp[c].lock_state == entry.ctn_mp[c].lock_state && desc_entry.ctn_mp[c].uppertree_seq == entry.ctn_mp[c].uppertree_seq,
        caller_entry.cpu_arr[cpu_id as int] == entry.cpu_arr[cpu_id as int],
        caller_entry.thrd_mp[entry.cpu_arr[cpu_id as int].current_thrd->Some_0] == entry.thrd_mp[entry.cpu_arr[cpu_id as int].current_thrd->Some_0],
        forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
            &&& caller_entry.prc_mp[p].lock_state == entry.prc_mp[p].lock_state
            &&& caller_entry.prc_mp[p].being_killed == entry.prc_mp[p].being_killed
            &&& caller_entry.prc_mp[p].owning_ctn == entry.prc_mp[p].owning_ctn
            &&& caller_entry.prc_mp[p].depth == entry.prc_mp[p].depth
        },
        forall|c: RwLockContainerPtr| #![trigger containers.contains(c)]
            containers.contains(c) ==> caller_entry.ctn_mp[c].lock_state == entry.ctn_mp[c].lock_state && caller_entry.ctn_mp[c].uppertree_seq == entry.ctn_mp[c].uppertree_seq,
    ensures
        killed_thread_reclaim_partial_trace(trace, start, entry, cpu_id, processes, containers, container),
{
    reveal(kernel_steps_prefix_unchanged); reveal(killed_thread_reclaim_partial_trace);
    assert(trace =~= (before + desc.subrange(before.len() as int, desc.len() as int) + caller.subrange(desc.len() as int, caller.len() as int)).push(trace[caller.len() as int]));
}

/// The steps of `trace` after `before`, recorded while keeping the projection at `link_entry`, extend the partial trace
/// of `before` from `start` at `entry`, once `link_entry` agrees with `entry`.
pub(super) proof fn killed_thread_reclaim_link_trace(
    trace: Seq<KernelStep>, start: int, before: Seq<KernelStep>, entry: KernelU, link_entry: KernelU, cpu_id: CpuId, processes: Set<RwLockProcessPtr>,
    containers: Set<RwLockContainerPtr>, container: RwLockContainerPtr,
)
    requires
        0 <= start <= before.len(),
        kernel_steps_prefix_unchanged(before, trace),
        killed_thread_reclaim_partial_trace(before, start, entry, cpu_id, processes, containers, container),
        killed_thread_reclaim_partial_trace(trace, before.len() as int, link_entry, cpu_id, processes, containers, container),
        link_entry.cpu_arr[cpu_id as int] == entry.cpu_arr[cpu_id as int],
        link_entry.thrd_mp[entry.cpu_arr[cpu_id as int].current_thrd->Some_0] == entry.thrd_mp[entry.cpu_arr[cpu_id as int].current_thrd->Some_0],
        forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
            &&& link_entry.prc_mp[p].lock_state == entry.prc_mp[p].lock_state
            &&& link_entry.prc_mp[p].being_killed == entry.prc_mp[p].being_killed
            &&& link_entry.prc_mp[p].owning_ctn == entry.prc_mp[p].owning_ctn
            &&& link_entry.prc_mp[p].depth == entry.prc_mp[p].depth
        },
        forall|c: RwLockContainerPtr| #![trigger containers.contains(c)]
            containers.contains(c) ==> link_entry.ctn_mp[c].lock_state == entry.ctn_mp[c].lock_state && link_entry.ctn_mp[c].uppertree_seq == entry.ctn_mp[c].uppertree_seq,
    ensures
        killed_thread_reclaim_partial_trace(trace, start, entry, cpu_id, processes, containers, container),
{
    reveal(kernel_steps_prefix_unchanged); reveal(killed_thread_reclaim_partial_trace);
    assert(trace =~= before + trace.subrange(before.len() as int, trace.len() as int));
}
} // verus!
