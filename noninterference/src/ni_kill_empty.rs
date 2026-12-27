//! Steps of the empty-tombstone kill and of the dead-caller free: the kill's descriptor drops of a waiting victim, its cut (a live
//! caller woken, a dead caller freed), the dead caller's lock step, the killed-thread reclaim's dead-caller lock and free, and the
//! dead-caller lock and free of `reply` / `reply_and_receive` and of `thread_exit`.
use vstd::prelude::*;
use crate::*;
use crate::ni_kill_process::*;
use crate::ni_thread_exit::thread_exit_holders_shrunk_implies_isolated_preserved;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*};
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;

verus! {
/// The first thread of the target of the process kill on cpu `cpu_id`.
pub open spec fn kill_process_victim(u: KernelU, cpu_id: CpuId) -> RwLockThreadPtr { u.prc_mp[kill_process_target(u, cpu_id)].owned_thrds[0] }

/// The caller of the first thread of the target of the process kill on cpu `cpu_id`.
pub open spec fn kill_process_victim_caller(u: KernelU, cpu_id: CpuId) -> RwLockThreadPtr { u.thrd_mp[kill_process_victim(u, cpu_id)].caller->Some_0 }

/// `u` with the kill's first thread of its target write-locked by `cpu_id`.
pub open spec fn kill_process_waiting_victim_held(u: KernelU, cpu_id: CpuId) -> KernelU {
    let v = kill_process_victim(u, cpu_id);
    KernelU { thrd_mp: u.thrd_mp.insert(v, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..u.thrd_mp[v] }), ..u }
}

/// A descriptor step of the kill's waiting first thread: the kill's precondition, the step's precondition, and a changed descriptor.
pub open spec fn kill_process_waiting_victim_descriptor_step_pre(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    &&& kill_process_middle_step_pre(old_u, cpu_id)
    &&& kill_process_waiting_victim_descriptor_dropped_step_pre(old_u, cpu_id, kill_process_target(old_u, cpu_id), kill_process_victim(old_u, cpu_id))
    &&& new_u.thrd_mp[kill_process_victim(old_u, cpu_id)].edp_descriptors != old_u.thrd_mp[kill_process_victim(old_u, cpu_id)].edp_descriptors
}

/// The target of a process kill on a cpu of `a`, isolated from `b`, belongs to a container of `a`, and so do its first thread and that
/// thread's caller.
proof fn kill_process_victim_and_caller_in_killer_domain(u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(a), steps_in_domain(u, cpu_id, a), kill_process_middle_step_pre(u, cpu_id), kill_process_target_has_thread(u, cpu_id),
    ensures
        ({
            let target = u.prc_mp[kill_process_target(u, cpu_id)];
            let victim_ptr = kill_process_victim(u, cpu_id);
            let caller_ptr = kill_process_victim_caller(u, cpu_id);
            &&& u.prc_mp.dom().contains(kill_process_target(u, cpu_id)) && in_domain(u, a, target.owning_ctn) && u.ctn_mp.dom().contains(target.owning_ctn)
            &&& target.owned_thrds.contains(victim_ptr) && u.thrd_mp.dom().contains(victim_ptr) && u.thrd_mp[victim_ptr].owning_ctn == target.owning_ctn
            &&& u.thrd_mp[victim_ptr].caller is Some ==> u.thrd_mp.dom().contains(caller_ptr) && u.thrd_mp[caller_ptr].owning_ctn == target.owning_ctn
        }),
{
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, a);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_process_threads_wf); reveal(kernel_u_thread_caller_wf);
    let target = u.prc_mp[kill_process_target(u, cpu_id)];
    assert(target.owned_thrds.contains(target.owned_thrds[0]));
}

// ---------------------------------------------------------------------------------------------------------------------
// The kill's cut: a live caller woken.

/// The view of `b` after the kill's waiting first thread leaves its target as a dangling thread and its live caller is woken.
pub open spec fn kill_process_dangling_caller_woken_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    let victim_ptr = target.owned_thrds[0];
    let victim = v.threads[victim_ptr];
    let caller_ptr = victim.caller->Some_0;
    let caller = v.threads[caller_ptr];
    let container = v.containers[caller.owning_ctn];
    DomainView {
        containers: v.containers.insert(caller.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
        }),
        processes: v.processes.insert(prc_ptr, kill_process_absorb_thread(target, victim_ptr, victim)),
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim })
            .insert(caller_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller }),
        ..v
    }
}

/// Cutting the kill's waiting first thread in `a` from its live caller, on a cpu of `a`, changes only the target, those two threads and
/// the scheduler of their container, the target's container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_dangling_caller_woken_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessDanglingCallerWoken, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_process_dangling_caller_woken_step); kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a); }

/// The step of `kill_process_dangling_caller_woken_step_lr` preserves isolation.
pub proof fn kill_process_dangling_caller_woken_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessDanglingCallerWoken, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_dangling_caller_woken_step); kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The view of `b` after a `kill_process_dangling_caller_woken` step on a cpu of `b` is `kill_process_dangling_caller_woken_post_view` of its view before.
pub proof fn kill_process_dangling_caller_woken_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        labeled_step(StepLabel::KillProcessDanglingCallerWoken, u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_dangling_caller_woken_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_dangling_caller_woken_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_dangling_caller_woken_step); kill_process_victim_and_caller_in_killer_domain(u, cpu_id, b);
        kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    };
}

/// Equal views of `b` and the same cut of a waiting first thread from its live caller, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_dangling_caller_woken_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessDanglingCallerWoken, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessDanglingCallerWoken, u2, n2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_dangling_caller_woken_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_dangling_caller_woken_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

// ---------------------------------------------------------------------------------------------------------------------
// The kill's lock of a dead caller.

/// The view of `b` after the kill write-locks its waiting first thread and that thread's dead caller.
pub open spec fn kill_process_lock_dead_caller_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
    let victim_ptr = v.processes[prc_ptr].owned_thrds[0];
    let caller_ptr = v.threads[victim_ptr].caller->Some_0;
    DomainView {
        threads: v.threads.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[victim_ptr] })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[caller_ptr] }),
        ..v
    }
}

/// Locking the kill's waiting first thread in `a` and its dead caller, on a cpu of `a`, leaves the view of `b` unchanged.
pub proof fn kill_process_lock_dead_caller_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessLockDeadCaller, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_process_lock_dead_caller_step); kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a); }

/// The step of `kill_process_lock_dead_caller_step_lr` preserves isolation.
pub proof fn kill_process_lock_dead_caller_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessLockDeadCaller, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_lock_dead_caller_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The view of `b` after a `kill_process_lock_dead_caller` step on a cpu of `b` is its post view.
pub proof fn kill_process_lock_dead_caller_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        labeled_step(StepLabel::KillProcessLockDeadCaller, u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_lock_dead_caller_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_lock_dead_caller_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_lock_dead_caller_step); kill_process_victim_and_caller_in_killer_domain(u, cpu_id, b); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); };
}

/// Equal views of `b` and the same lock of a dead caller by a process kill on a cpu of `b` give equal views of `b` afterwards.
pub proof fn kill_process_lock_dead_caller_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessLockDeadCaller, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessLockDeadCaller, u2, n2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_lock_dead_caller_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_lock_dead_caller_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

// ---------------------------------------------------------------------------------------------------------------------
// The kill's cut: a dead caller freed.

/// The view `v` with the dead thread `t` freed (`kernel_u_dead_thread_freed` read through a view): it leaves the threads and its
/// container's thread set, and the 4K quota of its page goes to `refund_prc` when that process's container owns the page, else to the
/// container that owns the page.
pub open spec fn view_dead_thread_freed(v: DomainView, t: RwLockThreadPtr, refund_prc: Option<RwLockProcessPtr>) -> DomainView {
    let dead = v.threads[t];
    let to_process = refund_prc is Some && v.containers[v.processes[refund_prc->Some_0].owning_ctn].owned_pgs.contains(t);
    DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
            owned_thrds: if c == dead.owning_ctn { v.containers[c].owned_thrds.remove(t) } else { v.containers[c].owned_thrds },
            quota_4k: if v.containers[c].owned_pgs.contains(t) && !to_process { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
            ..v.containers[c]
        }),
        processes: if to_process {
            v.processes.insert(refund_prc->Some_0, ProcessU { quota_4k: (v.processes[refund_prc->Some_0].quota_4k + 1) as usize, ..v.processes[refund_prc->Some_0] })
        } else { v.processes },
        threads: v.threads.remove(t), held_endpoints: v.held_endpoints.remove(t),
        ..v
    }
}

/// The process a kill on cpu `cpu_id` refunds a freed thread's page to, read through a view: the killer's process in a process kill.
pub open spec fn view_kill_refund_process(v: DomainView, cpu_id: CpuId) -> Option<RwLockProcessPtr> {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    if v.threads[cpu.current_thrd->Some_0].syscall_progress->Some_0 is KillProcess { cpu.current_prc } else { None }
}

/// The view of `b` after the kill's waiting first thread leaves its target as a dangling thread and its dead caller is freed.
pub open spec fn kill_process_dangling_caller_freed_post_view(v: DomainView, cpu_id: CpuId, refund_prc: Option<RwLockProcessPtr>) -> DomainView {
    let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    let victim_ptr = target.owned_thrds[0];
    let victim = v.threads[victim_ptr];
    let caller_ptr = victim.caller->Some_0;
    let cut = DomainView {
        processes: v.processes.insert(prc_ptr, kill_process_absorb_thread(target, victim_ptr, victim)),
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }),
        ..v
    };
    view_dead_thread_freed(cut, caller_ptr, refund_prc)
}

/// Cutting the kill's waiting first thread in `a` from its dead caller, which is freed, on a cpu of `a`, leaves the view of `b` unchanged:
/// the dead caller and its page belong to the target's container, and a refund to a process goes to the killer's process.
pub proof fn kill_process_dangling_caller_freed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessDanglingCallerFreed, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_dangling_caller_freed_step); reveal(kernel_u_object_page_owner_wf); reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf);
    kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a);
}

/// The step of `kill_process_dangling_caller_freed_step_lr` preserves isolation.
pub proof fn kill_process_dangling_caller_freed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), kernel_u_ownership_wf(new_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        labeled_step(StepLabel::KillProcessDanglingCallerFreed, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_dangling_caller_freed_step); reveal(kernel_u_endpoint_ownership_wf); reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf);
    kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a); reveal(kernel_u_thread_caller_wf);
    assert(old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom()).contains(kill_process_victim_caller(old_u, cpu_id)));
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The view of `b` after a `kill_process_dangling_caller_freed` step on a cpu of `b` is `kill_process_dangling_caller_freed_post_view` of its view before.
pub proof fn kill_process_dangling_caller_freed_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        labeled_step(StepLabel::KillProcessDanglingCallerFreed, u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_dangling_caller_freed_post_view(domain_view(u, b), cpu_id, view_kill_refund_process(domain_view(u, b), cpu_id)),
{
    assert(domain_view(n, b) =~~= kill_process_dangling_caller_freed_post_view(domain_view(u, b), cpu_id, view_kill_refund_process(domain_view(u, b), cpu_id))) by {
        reveal(kill_process_dangling_caller_freed_step); reveal(kill_process_middle_step_pre); kill_process_victim_and_caller_in_killer_domain(u, cpu_id, b);
        kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); reveal(kernel_u_object_page_owner_wf); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same cut of a waiting first thread from its dead caller, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_dangling_caller_freed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessDanglingCallerFreed, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessDanglingCallerFreed, u2, n2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_dangling_caller_freed_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_dangling_caller_freed_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

// ---------------------------------------------------------------------------------------------------------------------
// The killed-thread reclaim's dead caller: locked, freed.

/// The dead thread a killed-thread reclaim step write-locks.
pub open spec fn kill_process_dead_caller_locked_thread(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> RwLockThreadPtr {
    kill_process_least_usize(old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].lock_state is Unlocked && new_u.thrd_mp.dom().contains(t)
        && new_u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: cpu_id })))
}

/// Locking the dead caller of a killed thread of the target's container in `a`, on a cpu of `a`, leaves the view of `b` unchanged.
pub proof fn kill_process_dead_caller_locked_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessDeadCallerLocked, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_dead_caller_locked);
    kill_process_step_pre_implies_killer_and_target_in_domain(old_u, cpu_id, a);
    let locked = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].lock_state is Unlocked && new_u.thrd_mp.dom().contains(t)
        && new_u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: cpu_id }));
    assert forall|t: RwLockThreadPtr| #![trigger locked.contains(t)] locked.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(locked =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The step of `kill_process_dead_caller_locked_step_lr` preserves isolation.
pub proof fn kill_process_dead_caller_locked_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessDeadCallerLocked, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_dead_caller_locked);
    let locked = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].lock_state is Unlocked && new_u.thrd_mp.dom().contains(t)
        && new_u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: cpu_id }));
    assert forall|t: RwLockThreadPtr| #![trigger locked.contains(t)] locked.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(locked =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same lock of a dead caller by a killed-thread reclaim on a cpu of `b`, for the same dead thread, give equal
/// views of `b` afterwards.
pub proof fn kill_process_dead_caller_locked_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessDeadCallerLocked, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessDeadCallerLocked, u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDeadCallerLocked, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDeadCallerLocked, u2, n2, cpu_id, b),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, t: RwLockThreadPtr| DomainView {
        threads: v.threads.insert(t, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[t] }), ..v
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    let t = kill_process_dead_caller_locked_thread(u1, n1, cpu_id);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), t)) by {
        reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_dead_caller_locked); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u1.thrd_mp.dom().filter(|t: RwLockThreadPtr| u1.thrd_mp[t].lock_state is Unlocked && n1.thrd_mp.dom().contains(t)
            && n1.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: cpu_id })));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), t)) by {
        reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_dead_caller_locked); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u2.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t].lock_state is Unlocked && n2.thrd_mp.dom().contains(t)
            && n2.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: cpu_id })));
    };
}

/// The process a killed-thread reclaim on cpu `cpu_id` refunds a freed thread's page to: the killer's process during a process kill.
pub open spec fn killed_thread_reclaim_refund_process(u: KernelU, cpu_id: CpuId) -> Option<RwLockProcessPtr> {
    let cpu = u.cpu_arr[cpu_id as int];
    let killer = cpu.current_thrd;
    let process_kill = killer is Some && u.thrd_mp.dom().contains(killer->Some_0) && u.thrd_mp[killer->Some_0].syscall_progress is Some
        && u.thrd_mp[killer->Some_0].syscall_progress->Some_0 is KillProcess && cpu.current_prc is Some;
    if process_kill { cpu.current_prc } else { None }
}

/// The view of `b` after a killed thread drops its dead caller `t`, which is freed.
pub open spec fn kill_process_dead_caller_freed_post_view(v: DomainView, t: RwLockThreadPtr, refund_prc: Option<RwLockProcessPtr>) -> DomainView {
    let holder_ptr = v.threads[t].callee->Some_0;
    view_dead_thread_freed(DomainView { threads: v.threads.insert(holder_ptr, ThreadU { caller: None, ..v.threads[holder_ptr] }), ..v }, t, refund_prc)
}

/// A killed thread of the target's container in `a` dropping its dead caller, which is freed, on a cpu of `a`, leaves the view of `b`
/// unchanged.
pub proof fn kill_process_dead_caller_freed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessDeadCallerFreed, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kernel_u_object_page_owner_wf);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf);
    kill_process_step_pre_implies_killer_and_target_in_domain(old_u, cpu_id, a);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The step of `kill_process_dead_caller_freed_step_lr` preserves isolation.
pub proof fn kill_process_dead_caller_freed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), kernel_u_ownership_wf(new_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        labeled_step(StepLabel::KillProcessDeadCallerFreed, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kernel_u_endpoint_ownership_wf); reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same free of a dead caller by a killed-thread reclaim on a cpu of `b`, for the same dead thread, give equal
/// The view of `b` after a `KillProcessDeadCallerFreed` step on a cpu of `b` is `kill_process_dead_caller_freed_post_view` of its view
/// before, for the freed thread the step chooses.
proof fn kill_process_dead_caller_freed_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), labeled_step(StepLabel::KillProcessDeadCallerFreed, u, n, cpu_id),
    ensures
        domain_view(n, b) == kill_process_dead_caller_freed_post_view(domain_view(u, b), kill_process_least_usize(u.thrd_mp.dom().difference(n.thrd_mp.dom())),
            view_kill_refund_process(domain_view(u, b), cpu_id)),
{
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    assert(domain_view(n, b) =~~= kill_process_dead_caller_freed_post_view(domain_view(u, b), kill_process_least_usize(u.thrd_mp.dom().difference(n.thrd_mp.dom())),
        view_kill_refund_process(domain_view(u, b), cpu_id))) by {
        reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kill_process_middle_step_pre);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_object_page_owner_wf);
        kill_process_nonempty_implies_least_usize_member(u.thrd_mp.dom().difference(n.thrd_mp.dom()));
    };
}

/// views of `b` afterwards.
pub proof fn kill_process_dead_caller_freed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessDeadCallerFreed, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessDeadCallerFreed, u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDeadCallerFreed, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDeadCallerFreed, u2, n2, cpu_id, b),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_dead_caller_freed_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_dead_caller_freed_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

// ---------------------------------------------------------------------------------------------------------------------
// reply / reply_and_receive to a dead caller: locked, freed.

/// The view of `b` after a reply's cpu, its running thread, and that thread's dead caller become write-locked by `cpu_id`.
pub open spec fn ipc_reply_dangling_caller_locked_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let callee_ptr = cpu.current_thrd->Some_0;
    let dead_ptr = v.threads[callee_ptr].caller->Some_0;
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
        threads: v.threads.insert(callee_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[callee_ptr] })
            .insert(dead_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[dead_ptr] }),
        ..v
    }
}

/// A reply's lock step on a cpu of `a` changes only that cpu, its running thread and its dead caller, all of `a`.
pub proof fn ipc_reply_dangling_caller_locked_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::IpcReplyDanglingCallerLocked, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// The step of `ipc_reply_dangling_caller_locked_step_lr` preserves isolation.
pub proof fn ipc_reply_dangling_caller_locked_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::IpcReplyDanglingCallerLocked, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
}

/// Equal views of `b` and the same reply lock step on a cpu of `b` give equal views of `b` afterwards.
pub proof fn ipc_reply_dangling_caller_locked_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::IpcReplyDanglingCallerLocked, u1, n1, cpu_id), labeled_step(StepLabel::IpcReplyDanglingCallerLocked, u2, n2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= ipc_reply_dangling_caller_locked_post_view(domain_view(u1, b), cpu_id)) by {
        reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
    assert(domain_view(n2, b) =~~= ipc_reply_dangling_caller_locked_post_view(domain_view(u2, b), cpu_id)) by {
        reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    };
}

/// The view of `b` after a reply frees the dead caller of its cpu's running thread.
pub open spec fn ipc_reply_dangling_caller_freed_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let callee_ptr = cpu.current_thrd->Some_0;
    let dead_ptr = v.threads[callee_ptr].caller->Some_0;
    let cut = DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        threads: v.threads.insert(callee_ptr, ThreadU { caller: None, lock_state: LockStateU::Unlocked, ..v.threads[callee_ptr] }),
        ..v
    };
    view_dead_thread_freed(cut, dead_ptr, None)
}

/// A reply freeing the dead caller of the running thread of a cpu of `a` leaves the view of `b` unchanged: the dead caller and its
/// page belong to the running thread's container.
pub proof fn ipc_reply_dangling_caller_freed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::IpcReplyDanglingCallerFreed, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_freed_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reveal(kernel_u_object_page_owner_wf);
}

/// The step of `ipc_reply_dangling_caller_freed_step_lr` preserves isolation.
pub proof fn ipc_reply_dangling_caller_freed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), kernel_u_ownership_wf(new_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a),
        labeled_step(StepLabel::IpcReplyDanglingCallerFreed, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_freed_step); reveal(kernel_u_endpoint_ownership_wf);
    let dead = old_u.thrd_mp[old_u.cpu_arr[cpu_id as int].current_thrd->Some_0].caller->Some_0;
    assert(old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom()).contains(dead));
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same reply freeing a dead caller on a cpu of `b` give equal views of `b` afterwards.
pub proof fn ipc_reply_dangling_caller_freed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::IpcReplyDanglingCallerFreed, u1, n1, cpu_id), labeled_step(StepLabel::IpcReplyDanglingCallerFreed, u2, n2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= ipc_reply_dangling_caller_freed_post_view(domain_view(u1, b), cpu_id)) by {
        reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_freed_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
        reveal(kernel_u_object_page_owner_wf);
    };
    assert(domain_view(n2, b) =~~= ipc_reply_dangling_caller_freed_post_view(domain_view(u2, b), cpu_id)) by {
        reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_freed_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
        reveal(kernel_u_object_page_owner_wf);
    };
}

// ---------------------------------------------------------------------------------------------------------------------
// thread_exit's lock of a dead caller.

/// The view of `b` after an exiting cpu write-locks itself (a root process's cpu holds itself and its container since the container
/// lock step), the process, the running thread and its dead caller.
pub open spec fn thread_exit_dangling_caller_locked_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let process = v.processes[prc_ptr];
    let dead_ptr = v.threads[thrd_ptr].caller->Some_0;
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[thrd_ptr] })
            .insert(dead_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[dead_ptr] }),
        ..v
    }
}

/// An exiting cpu of `a` locking its objects and its running thread's dead caller, all of `a`, leaves the view of `b` unchanged.
pub proof fn thread_exit_dangling_caller_locked_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::ThreadExitDanglingCallerLocked, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(thread_exit_enter_step_pre); reveal(thread_exit_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reveal(kernel_u_process_threads_wf); reveal(kernel_u_process_ownership_wf);
}

/// The step of `thread_exit_dangling_caller_locked_step_lr` preserves isolation.
pub proof fn thread_exit_dangling_caller_locked_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::ThreadExitDanglingCallerLocked, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(thread_exit_enter_step_pre); reveal(thread_exit_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
}

/// The view of `b` after a `thread_exit_dangling_caller_locked` step on a cpu of `b` is its post view.
pub proof fn thread_exit_dangling_caller_locked_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        labeled_step(StepLabel::ThreadExitDanglingCallerLocked, u, n, cpu_id),
    ensures domain_view(n, b) == thread_exit_dangling_caller_locked_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= thread_exit_dangling_caller_locked_post_view(domain_view(u, b), cpu_id)) by {
        reveal(thread_exit_enter_step_pre); reveal(thread_exit_dangling_caller_locked_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf);
        reveal(kernel_u_process_threads_wf); reveal(kernel_u_process_ownership_wf);
    };
}

/// Equal views of `b` and the same exit lock step on a cpu of `b` give equal views of `b` afterwards.
pub proof fn thread_exit_dangling_caller_locked_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::ThreadExitDanglingCallerLocked, u1, n1, cpu_id), labeled_step(StepLabel::ThreadExitDanglingCallerLocked, u2, n2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    thread_exit_dangling_caller_locked_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    thread_exit_dangling_caller_locked_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

// ---------------------------------------------------------------------------------------------------------------------
// The kill's descriptor steps of its waiting first thread.

/// The view `v` with the kill's waiting first thread write-locked by `cpu_id`.
pub open spec fn view_waiting_victim_held(v: DomainView, cpu_id: CpuId) -> DomainView {
    let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
    let victim_ptr = v.processes[prc_ptr].owned_thrds[0];
    DomainView { threads: v.threads.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[victim_ptr] }), ..v }
}

/// For a kill on a cpu of `b`, the view of `b` of the state with the waiting first thread write-locked is `view_waiting_victim_held` of
/// its view.
proof fn kill_process_waiting_victim_held_view_in_domain(u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), kill_process_middle_step_pre(u, cpu_id), kill_process_target_has_thread(u, cpu_id),
    ensures domain_view(kill_process_waiting_victim_held(u, cpu_id), b) =~~= view_waiting_victim_held(domain_view(u, b), cpu_id),
{ kill_process_victim_and_caller_in_killer_domain(u, cpu_id, b); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); }

/// For a kill on a cpu of `a`, isolated from `b`, write-locking the waiting first thread leaves the view of `b` unchanged.
proof fn kill_process_waiting_victim_held_view_outside_domain(u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), isolated(u, a, b), steps_in_domain(u, cpu_id, a), kill_process_middle_step_pre(u, cpu_id), kill_process_target_has_thread(u, cpu_id),
    ensures domain_view(kill_process_waiting_victim_held(u, cpu_id), b) =~~= domain_view(u, b),
{ kill_process_victim_and_caller_in_killer_domain(u, cpu_id, a); }

/// Write-locking the kill's waiting first thread keeps the endpoint ownership facts.
proof fn kill_process_waiting_victim_held_implies_endpoint_ownership_wf(u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), kill_process_middle_step_pre(u, cpu_id), kill_process_target_has_thread(u, cpu_id),
    ensures kernel_u_endpoint_ownership_wf(kill_process_waiting_victim_held(u, cpu_id)),
{
    let h = kill_process_waiting_victim_held(u, cpu_id);
    kill_process_victim_and_caller_in_killer_domain(u, cpu_id, b); reveal(kernel_u_endpoint_ownership_wf);
    assert(h.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger h.thrd_mp[t]] h.thrd_mp[t].edp_descriptors == u.thrd_mp[t].edp_descriptors
        && h.thrd_mp[t].state == u.thrd_mp[t].state && h.thrd_mp[t].blocking_edp_ptr == u.thrd_mp[t].blocking_edp_ptr by {};
}

/// `kill_process_endpoint_released_implies_no_other_holder` for a release by the kill's waiting first thread, from the state with
/// that thread write-locked.
proof fn kill_process_waiting_victim_endpoint_released_implies_no_other_holder(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr, thrd_ptr: RwLockThreadPtr,
    index: int)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), kill_process_middle_step_pre(u, cpu_id), kill_process_target_has_thread(u, cpu_id),
        kernel_u_endpoint_released(kill_process_waiting_victim_held(u, cpu_id), n, thrd_ptr, index), 0 <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
    ensures ({
        let h = kill_process_waiting_victim_held(u, cpu_id);
        forall|t: RwLockThreadPtr, i: int| #![trigger h.thrd_mp[t].edp_descriptors[i]]
            h.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
            ==> h.thrd_mp[t].edp_descriptors[i] != h.thrd_mp[thrd_ptr].edp_descriptors[index]
    }),
{
    kill_process_waiting_victim_held_implies_endpoint_ownership_wf(u, cpu_id, b);
    kill_process_endpoint_released_implies_no_other_holder(kill_process_waiting_victim_held(u, cpu_id), n, thrd_ptr, index);
}

/// `kill_process_endpoint_released_to_killer_implies_no_other_holder` for a release by the kill's waiting first thread, from the state
/// with that thread write-locked.
proof fn kill_process_waiting_victim_endpoint_released_to_killer_implies_no_other_holder(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr,
    thrd_ptr: RwLockThreadPtr, index: int)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), kill_process_middle_step_pre(u, cpu_id), kill_process_target_has_thread(u, cpu_id),
        kernel_u_endpoint_released_refunding_killer_process(kill_process_waiting_victim_held(u, cpu_id), n, thrd_ptr, index, cpu_id), 0 <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
    ensures ({
        let h = kill_process_waiting_victim_held(u, cpu_id);
        forall|t: RwLockThreadPtr, i: int| #![trigger h.thrd_mp[t].edp_descriptors[i]]
            h.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
            ==> h.thrd_mp[t].edp_descriptors[i] != h.thrd_mp[thrd_ptr].edp_descriptors[index]
    }),
{
    kill_process_waiting_victim_held_implies_endpoint_ownership_wf(u, cpu_id, b);
    kill_process_endpoint_released_to_killer_implies_no_other_holder(kill_process_waiting_victim_held(u, cpu_id), n, thrd_ptr, index, cpu_id);
}

/// The descriptor step of the kill's waiting first thread changes, from the state with that thread write-locked, only that thread.
proof fn kill_process_waiting_victim_descriptor_changed_threads(u: KernelU, n: KernelU, cpu_id: CpuId)
    requires
        kill_process_waiting_victim_descriptor_step_pre(u, n, cpu_id),
        kernel_u_killed_thread_descriptor_dropped(kill_process_waiting_victim_held(u, cpu_id), n, cpu_id)
            || kernel_u_killed_thread_last_descriptor_released(kill_process_waiting_victim_held(u, cpu_id), n, cpu_id)
            || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(kill_process_waiting_victim_held(u, cpu_id), n, cpu_id),
    ensures
        u.thrd_mp.dom().filter(|t: RwLockThreadPtr| n.thrd_mp[t] != u.thrd_mp[t])
            =~= kill_process_waiting_victim_held(u, cpu_id).thrd_mp.dom().filter(|t: RwLockThreadPtr| n.thrd_mp[t] != kill_process_waiting_victim_held(u, cpu_id).thrd_mp[t]),
{}

/// `KillProcessWaitingDescriptorDropped` on a cpu of `a` changes only the waiting first thread, of `a`, and an endpoint that `b` neither owns nor holds, so it leaves the
/// view of `b` unchanged.
pub proof fn kill_process_waiting_descriptor_dropped_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessWaitingDescriptorDropped, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    let h = kill_process_waiting_victim_held(old_u, cpu_id);
    reveal(kill_process_middle_step_pre);
    kill_process_waiting_victim_held_view_outside_domain(old_u, cpu_id, a, b);
    kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a);
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_endpoint_ownership_wf);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != h.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(h, b) by {
        let thread = h.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(h, b) by {
            let ep_ptr = thread.edp_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger h.thrd_mp[t2].edp_descriptors[i]]
                h.thrd_mp.dom().contains(t2) && in_domain(h, b, h.thrd_mp[t2].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies h.thrd_mp[t2].edp_descriptors[i] != Some(ep_ptr) by {
                if h.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr) { assert(old_u.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr)); assert(h.edp_mp[ep_ptr].owning_thrds.contains((t2, i as EndpointIdx))); }
            };
        };
        if !(domain_view(new_u, b) =~~= domain_view(h, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(h, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The step of `kill_process_waiting_descriptor_dropped_step_lr` preserves isolation.
pub proof fn kill_process_waiting_descriptor_dropped_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessWaitingDescriptorDropped, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let h = kill_process_waiting_victim_held(old_u, cpu_id);
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != h.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = h.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// `KillProcessWaitingEndpointReleased` on a cpu of `a` changes only the waiting first thread, of `a`, and an endpoint that `b` neither owns nor holds, so it leaves the
/// view of `b` unchanged.
pub proof fn kill_process_waiting_endpoint_released_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessWaitingEndpointReleased, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    let h = kill_process_waiting_victim_held(old_u, cpu_id);
    reveal(kill_process_middle_step_pre);
    kill_process_waiting_victim_held_view_outside_domain(old_u, cpu_id, a, b);
    kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a);
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_object_page_owner_wf); reveal(kernel_u_endpoint_ownership_wf);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != h.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(h, b) by {
        let thread = h.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(h, b) by {
            let ep_ptr = thread.edp_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger h.thrd_mp[t2].edp_descriptors[i]]
                h.thrd_mp.dom().contains(t2) && in_domain(h, b, h.thrd_mp[t2].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies h.thrd_mp[t2].edp_descriptors[i] != Some(ep_ptr) by {
                if h.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr) { assert(old_u.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr)); assert(h.edp_mp[ep_ptr].owning_thrds.contains((t2, i as EndpointIdx))); }
            };
        };
        if !(domain_view(new_u, b) =~~= domain_view(h, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(h, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The step of `kill_process_waiting_endpoint_released_step_lr` preserves isolation.
pub proof fn kill_process_waiting_endpoint_released_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessWaitingEndpointReleased, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let h = kill_process_waiting_victim_held(old_u, cpu_id);
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != h.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = h.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// `KillProcessWaitingEndpointReleasedToKiller` on a cpu of `a` changes only the waiting first thread, of `a`, and an endpoint that `b` neither owns nor holds, so it leaves the
/// view of `b` unchanged.
pub proof fn kill_process_waiting_endpoint_released_to_killer_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessWaitingEndpointReleasedToKiller, old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    let h = kill_process_waiting_victim_held(old_u, cpu_id);
    reveal(kill_process_middle_step_pre);
    kill_process_waiting_victim_held_view_outside_domain(old_u, cpu_id, a, b);
    kill_process_victim_and_caller_in_killer_domain(old_u, cpu_id, a);
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process); reveal(kernel_u_object_page_owner_wf); reveal(kernel_u_endpoint_ownership_wf);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != h.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(h, b) by {
        let thread = h.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(h, b) by {
            let ep_ptr = thread.edp_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger h.thrd_mp[t2].edp_descriptors[i]]
                h.thrd_mp.dom().contains(t2) && in_domain(h, b, h.thrd_mp[t2].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies h.thrd_mp[t2].edp_descriptors[i] != Some(ep_ptr) by {
                if h.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr) { assert(old_u.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr)); assert(h.edp_mp[ep_ptr].owning_thrds.contains((t2, i as EndpointIdx))); }
            };
        };
        if !(domain_view(new_u, b) =~~= domain_view(h, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(h, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The step of `kill_process_waiting_endpoint_released_to_killer_step_lr` preserves isolation.
pub proof fn kill_process_waiting_endpoint_released_to_killer_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(old_u), isolated(old_u, a, b), steps_in_domain(old_u, cpu_id, a), labeled_step(StepLabel::KillProcessWaitingEndpointReleasedToKiller, old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    let h = kill_process_waiting_victim_held(old_u, cpu_id);
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != h.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = h.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The view of `b` after `KillProcessWaitingDescriptorDropped` on a cpu of `b`, from its view `v` before and the thread and descriptor `choice` the step takes.
pub open spec fn kill_process_waiting_descriptor_dropped_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView { kill_process_descriptor_dropped_post_view(view_waiting_victim_held(v, cpu_id), cpu_id, choice) }

/// The view of `b` after `KillProcessWaitingDescriptorDropped` on a cpu of `b` is `kill_process_waiting_descriptor_dropped_post_view` of its
/// view before.
proof fn kill_process_waiting_descriptor_dropped_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), labeled_step(StepLabel::KillProcessWaitingDescriptorDropped, u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_waiting_descriptor_dropped_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessWaitingDescriptorDropped, u, n, cpu_id, b)),
{
    let h = kill_process_waiting_victim_held(u, cpu_id);
    let choice = step_choice(StepLabel::KillProcessWaitingDescriptorDropped, u, n, cpu_id, b);
    let thrd_ptr = choice->Reclaim_0;
    let index = choice->Reclaim_1;
    let thread = h.thrd_mp[thrd_ptr];
    let ep_ptr = thread.edp_descriptors[index]->Some_0;
    let endpoint = h.edp_mp[ep_ptr];
    reveal(kill_process_middle_step_pre);
    kill_process_waiting_victim_descriptor_changed_threads(u, n, cpu_id);
    kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(h, n, cpu_id);
    kill_process_waiting_victim_held_view_in_domain(u, cpu_id, b); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    assert(h.edp_mp.dom().contains(ep_ptr) && n == (KernelU {
        thrd_mp: h.thrd_mp.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
        edp_mp: h.edp_mp.insert(ep_ptr, EndpointU { owning_thrds: endpoint.owning_thrds.remove((thrd_ptr, index as EndpointIdx)), ..endpoint }),
        ..h
    })) by { reveal(kernel_u_killed_thread_descriptor_dropped); };
    assert(domain_view(n, b) =~~= kill_process_descriptor_dropped_post_view(domain_view(h, b), cpu_id, choice)) by { reveal(kill_process_descriptor_dropped_post_view); };
}

/// Equal views of `b` and the same `KillProcessWaitingDescriptorDropped` on a cpu of `b`, for the same descriptor, give equal views of `b` afterwards.
pub proof fn kill_process_waiting_descriptor_dropped_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessWaitingDescriptorDropped, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessWaitingDescriptorDropped, u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessWaitingDescriptorDropped, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessWaitingDescriptorDropped, u2, n2, cpu_id, b),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_waiting_descriptor_dropped_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_waiting_descriptor_dropped_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The view of `b` after `KillProcessWaitingEndpointReleased` on a cpu of `b`, from its view `v` before and the thread and descriptor `choice` the step takes.
pub open spec fn kill_process_waiting_endpoint_released_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
        let w = view_waiting_victim_held(v, cpu_id);
        let thrd_ptr = choice->Reclaim_0;
        let index = choice->Reclaim_1;
        let thread = w.threads[thrd_ptr];
        let ep_ptr = thread.edp_descriptors[index]->Some_0;
        let endpoint = w.held_endpoints[thrd_ptr][index]->Some_0;
        DomainView {
            containers: Map::new(w.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_edps: if c == endpoint.owning_ctn { w.containers[c].owned_edps.remove(ep_ptr) } else { w.containers[c].owned_edps },
                quota_4k: if w.containers[c].owned_pgs.contains(ep_ptr) { (w.containers[c].quota_4k + 1) as usize } else { w.containers[c].quota_4k },
                ..w.containers[c]
            }),
            threads: w.threads.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
            endpoints: w.endpoints.remove(ep_ptr), held_endpoints: w.held_endpoints.insert(thrd_ptr, w.held_endpoints[thrd_ptr].update(index, None)), ..w
        }
    }

/// The view of `b` after a `kill_process_waiting_endpoint_released` step on a cpu of `b` is `kill_process_waiting_endpoint_released_post_view` of its view before.
pub proof fn kill_process_waiting_endpoint_released_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        labeled_step(StepLabel::KillProcessWaitingEndpointReleased, u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_waiting_endpoint_released_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessWaitingEndpointReleased, u, n, cpu_id, b)),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_endpoint_ownership_wf);
    assert(domain_view(n, b) =~~= kill_process_waiting_endpoint_released_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessWaitingEndpointReleased, u, n, cpu_id, b))) by {
        let choice = step_choice(StepLabel::KillProcessWaitingEndpointReleased, u, n, cpu_id, b);
        kill_process_waiting_victim_held_view_in_domain(u, cpu_id, b); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
        kill_process_waiting_victim_descriptor_changed_threads(u, n, cpu_id);
        reveal(kernel_u_killed_thread_last_descriptor_released); kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(kill_process_waiting_victim_held(u, cpu_id), n, cpu_id);
        kill_process_waiting_victim_endpoint_released_implies_no_other_holder(u, n, cpu_id, b, choice->Reclaim_0, choice->Reclaim_1);
        reveal(kernel_u_endpoint_released);
    };
}

/// Equal views of `b` and the same `KillProcessWaitingEndpointReleased` on a cpu of `b`, for the same descriptor, give equal views of `b` afterwards.
pub proof fn kill_process_waiting_endpoint_released_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessWaitingEndpointReleased, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessWaitingEndpointReleased, u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessWaitingEndpointReleased, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessWaitingEndpointReleased, u2, n2, cpu_id, b),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_waiting_endpoint_released_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_waiting_endpoint_released_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The view of `b` after `KillProcessWaitingEndpointReleasedToKiller` on a cpu of `b`, from its view `v` before and the thread and descriptor `choice` the step takes.
pub open spec fn kill_process_waiting_endpoint_released_to_killer_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
        let w = view_waiting_victim_held(v, cpu_id);
        let thrd_ptr = choice->Reclaim_0;
        let index = choice->Reclaim_1;
        let thread = w.threads[thrd_ptr];
        let ep_ptr = thread.edp_descriptors[index]->Some_0;
        let endpoint = w.held_endpoints[thrd_ptr][index]->Some_0;
        let killer_prc_ptr = w.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
        let killer_process = w.processes[killer_prc_ptr];
        DomainView {
            containers: Map::new(w.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_edps: if c == endpoint.owning_ctn { w.containers[c].owned_edps.remove(ep_ptr) } else { w.containers[c].owned_edps }, ..w.containers[c]
            }),
            processes: w.processes.insert(killer_prc_ptr, ProcessU { quota_4k: (killer_process.quota_4k + 1) as usize, ..killer_process }),
            threads: w.threads.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
            endpoints: w.endpoints.remove(ep_ptr), held_endpoints: w.held_endpoints.insert(thrd_ptr, w.held_endpoints[thrd_ptr].update(index, None)), ..w
        }
    }

/// The view of `b` after a `kill_process_waiting_endpoint_released_to_killer` step on a cpu of `b` is `kill_process_waiting_endpoint_released_to_killer_post_view` of its view before.
pub proof fn kill_process_waiting_endpoint_released_to_killer_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        labeled_step(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_waiting_endpoint_released_to_killer_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u, n, cpu_id, b)),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_endpoint_ownership_wf);
    assert(domain_view(n, b) =~~= kill_process_waiting_endpoint_released_to_killer_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u, n, cpu_id, b))) by {
        let choice = step_choice(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u, n, cpu_id, b);
        kill_process_waiting_victim_held_view_in_domain(u, cpu_id, b); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
        kill_process_waiting_victim_descriptor_changed_threads(u, n, cpu_id);
        reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process);
        kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(kill_process_waiting_victim_held(u, cpu_id), n, cpu_id);
        kill_process_waiting_victim_endpoint_released_to_killer_implies_no_other_holder(u, n, cpu_id, b, choice->Reclaim_0, choice->Reclaim_1);
        kill_process_step_pre_implies_killer_process_in_domain(u, cpu_id, b);
        reveal(kernel_u_endpoint_released_refunding_killer_process);
    };
}

/// Equal views of `b` and the same `KillProcessWaitingEndpointReleasedToKiller` on a cpu of `b`, for the same descriptor, give equal views of `b` afterwards.
pub proof fn kill_process_waiting_endpoint_released_to_killer_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u1, n1, cpu_id), labeled_step(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u2, n2, cpu_id, b),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_waiting_endpoint_released_to_killer_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_waiting_endpoint_released_to_killer_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}
}
