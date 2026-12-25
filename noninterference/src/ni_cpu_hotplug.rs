use vstd::prelude::*;
use crate::*;
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_offline_check_spec::*, syscall_cpu_hotplug_spec::*};

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn cpu_hotplug_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn cpu_hotplug_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Setting a request bit in the container of a cpu of `a` leaves the view of `b` unchanged.
pub proof fn cpu_offline_request_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_request_step_pre(old_u, cpu_id, target),
        cpu_offline_request_step(old_u, new_u, cpu_id, target),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same offline request, made by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn cpu_offline_request_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    target: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_offline_request_step_pre(u1, cpu_id, target), cpu_offline_request_step(u1, n1, cpu_id, target),
        cpu_offline_request_step_pre(u2, cpu_id, target), cpu_offline_request_step(u2, n2, cpu_id, target),
        step_choice(StepLabel::CpuOfflineRequest { target }, u1, n1, cpu_id, b) == step_choice(StepLabel::CpuOfflineRequest { target }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOfflineRequest { target }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let ctn_ptr = v.cpus[cpu_id as int]->Some_0.owning_ctn;
        let container = v.containers[ctn_ptr];
        DomainView { containers: v.containers.insert(ctn_ptr, ContainerU { cpu_offline_requests: container.cpu_offline_requests.update(target as int, true), ..container }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_cpu_offline_request_changed); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_cpu_offline_request_changed); };
}

/// The step of `cpu_offline_request_step_lr` preserves isolation.
pub proof fn cpu_offline_request_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_request_step_pre(old_u, cpu_id, target),
        cpu_offline_request_step(old_u, new_u, cpu_id, target),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Write-locking a cpu of `a` for the offline recheck changes only that cpu, which `a` owns.
pub proof fn cpu_offline_check_hold_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_check_hold_step_pre(old_u, cpu_id),
        cpu_offline_check_hold_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(cpu_offline_check_hold_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same offline-check hold, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn cpu_offline_check_hold_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_offline_check_hold_step_pre(u1, cpu_id), cpu_offline_check_hold_step(u1, n1, cpu_id),
        cpu_offline_check_hold_step_pre(u2, cpu_id), cpu_offline_check_hold_step(u2, n2, cpu_id),
        step_choice(StepLabel::CpuOfflineCheckHold, u1, n1, cpu_id, b) == step_choice(StepLabel::CpuOfflineCheckHold, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOfflineCheckHold, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..v.cpus[cpu_id as int]->Some_0 })), ..v
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(cpu_offline_check_hold_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(cpu_offline_check_hold_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `cpu_offline_check_hold_step_lr` preserves isolation.
pub proof fn cpu_offline_check_hold_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_check_hold_step_pre(old_u, cpu_id),
        cpu_offline_check_hold_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(cpu_offline_check_hold_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Unlocking a cpu of `a` after a recheck that continues changes only that cpu, which `a` owns.
pub proof fn cpu_offline_check_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_check_release_step_pre(old_u, cpu_id),
        cpu_offline_check_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(cpu_offline_check_release_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same offline-check release, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn cpu_offline_check_release_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_offline_check_release_step_pre(u1, cpu_id), cpu_offline_check_release_step(u1, n1, cpu_id),
        cpu_offline_check_release_step_pre(u2, cpu_id), cpu_offline_check_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::CpuOfflineCheckRelease, u1, n1, cpu_id, b) == step_choice(StepLabel::CpuOfflineCheckRelease, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOfflineCheckRelease, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        DomainView { cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(cpu_offline_check_release_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(cpu_offline_check_release_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `cpu_offline_check_release_step_lr` preserves isolation.
pub proof fn cpu_offline_check_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_check_release_step_pre(old_u, cpu_id),
        cpu_offline_check_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(cpu_offline_check_release_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A cpu of `a` going Off, requeueing its thread in its own container, leaves the view of `b` unchanged.
pub proof fn cpu_offline_check_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_default_pcid: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_check_go_off_step_pre(old_u, cpu_id),
        cpu_offline_check_go_off_step(old_u, new_u, cpu_id, flushed_default_pcid),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_went_off); reveal(kernel_u_cpu_ownership_wf);
}

/// Equal views of `b` and the same offline step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn cpu_offline_check_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    flushed_default_pcid: bool, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_offline_check_go_off_step_pre(u1, cpu_id), cpu_offline_check_go_off_step(u1, n1, cpu_id, flushed_default_pcid),
        cpu_offline_check_go_off_step_pre(u2, cpu_id), cpu_offline_check_go_off_step(u2, n2, cpu_id, flushed_default_pcid),
        step_choice(StepLabel::CpuOfflineCheck { flushed_default_pcid }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::CpuOfflineCheck { flushed_default_pcid }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOfflineCheck { flushed_default_pcid }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let container = v.containers[cpu.owning_ctn];
        let scheduler = match cpu.current_thrd {
            Some(prev) => container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(prev)),
            None => container.run_queues,
        };
        let threads = match cpu.current_thrd {
            Some(prev) => v.threads.insert(prev, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..v.threads[prev] }),
            None => v.threads,
        };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, state: CpuState::Off, op: CpuOpState::Off, current_prc: None, current_thrd: None, ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { run_queues: scheduler, cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false), ..container }),
            threads, ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_cpu_went_off); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_cpu_went_off); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `cpu_offline_check_step_lr` preserves isolation.
pub proof fn cpu_offline_check_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_default_pcid: bool, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_check_go_off_step_pre(old_u, cpu_id),
        cpu_offline_check_go_off_step(old_u, new_u, cpu_id, flushed_default_pcid),
    ensures isolated(new_u, a, b),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_went_off); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Publishing Idle on an Off cpu of the container of a cpu of `a` leaves the view of `b` unchanged.
pub proof fn cpu_online_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_online_step_pre(old_u, cpu_id, target),
        cpu_online_step(old_u, new_u, cpu_id, target),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_cpu_online_changed); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same online step, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn cpu_online_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    target: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_online_step_pre(u1, cpu_id, target), cpu_online_step(u1, n1, cpu_id, target),
        cpu_online_step_pre(u2, cpu_id, target), cpu_online_step(u2, n2, cpu_id, target),
        step_choice(StepLabel::CpuOnline { target }, u1, n1, cpu_id, b) == step_choice(StepLabel::CpuOnline { target }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOnline { target }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| DomainView {
        cpus: v.cpus.update(target as int, Some(CpuU { state: CpuState::Idle, op: CpuOpState::Idle, ..v.cpus[target as int]->Some_0 })), ..v
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_cpu_online_changed); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_cpu_online_changed); };
}

/// The step of `cpu_online_step_lr` preserves isolation.
pub proof fn cpu_online_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_online_step_pre(old_u, cpu_id, target),
        cpu_online_step(old_u, new_u, cpu_id, target),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_cpu_online_changed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Releasing a cpu of `a` and its container and setting a request bit in a direct child of that container, which lies in `a`,
/// leaves the view of `b` unchanged.
pub proof fn cpu_offline_request_child_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_request_child_step_pre(old_u, cpu_id, target),
        cpu_offline_request_child_step(old_u, new_u, cpu_id, target),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_u_cpu_ownership_wf);
    assert(in_domain(old_u, a, old_u.cpu_arr[target as int].owning_ctn)) by { reveal(kernel_u_container_tree_wf); };
}

/// Equal views of `b` and the same child offline request, made by a cpu of `b` in both states for a cpu of a direct child of its
/// container, which lies in `b`, with the cpu and its container released, give equal views of `b` afterwards.
pub proof fn cpu_offline_request_child_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, target: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_offline_request_child_step_pre(u1, cpu_id, target), cpu_offline_request_child_step(u1, n1, cpu_id, target),
        cpu_offline_request_child_step_pre(u2, cpu_id, target), cpu_offline_request_child_step(u2, n2, cpu_id, target),
        step_choice(StepLabel::CpuOfflineRequestChild { target }, u1, n1, cpu_id, b) == step_choice(StepLabel::CpuOfflineRequestChild { target }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOfflineRequestChild { target }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let released = DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..v.containers[cpu.owning_ctn] }), ..v
        };
        let ctn_ptr = v.cpus[target as int]->Some_0.owning_ctn;
        let container = released.containers[ctn_ptr];
        DomainView { containers: released.containers.insert(ctn_ptr, ContainerU { cpu_offline_requests: container.cpu_offline_requests.update(target as int, true), ..container }), ..released }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_u_cpu_ownership_wf);
        assert(in_domain(u1, b, u1.cpu_arr[target as int].owning_ctn)) by { reveal(kernel_u_container_tree_wf); };
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_u_cpu_ownership_wf);
        assert(in_domain(u2, b, u2.cpu_arr[target as int].owning_ctn)) by { reveal(kernel_u_container_tree_wf); };
    };
}

/// The step of `cpu_offline_request_child_step_lr` preserves isolation.
pub proof fn cpu_offline_request_child_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_offline_request_child_step_pre(old_u, cpu_id, target),
        cpu_offline_request_child_step(old_u, new_u, cpu_id, target),
    ensures isolated(new_u, a, b),
{
    reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Releasing a cpu of `a` and its container and publishing Idle on an Off cpu of a direct child of that container, which lies in
/// `a`, leaves the view of `b` unchanged.
pub proof fn cpu_online_child_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_online_child_step_pre(old_u, cpu_id, target),
        cpu_online_child_step(old_u, new_u, cpu_id, target),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); reveal(kernel_u_cpu_ownership_wf);
    assert(in_domain(old_u, a, old_u.cpu_arr[target as int].owning_ctn)) by { reveal(kernel_u_container_tree_wf); };
}

/// Equal views of `b` and the same child online step, taken by a cpu of `b` in both states for a cpu of a direct child of its
/// container, which lies in `b`, with the cpu and its container released, give equal views of `b` afterwards.
pub proof fn cpu_online_child_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    target: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        cpu_online_child_step_pre(u1, cpu_id, target), cpu_online_child_step(u1, n1, cpu_id, target),
        cpu_online_child_step_pre(u2, cpu_id, target), cpu_online_child_step(u2, n2, cpu_id, target),
        step_choice(StepLabel::CpuOnlineChild { target }, u1, n1, cpu_id, b) == step_choice(StepLabel::CpuOnlineChild { target }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::CpuOnlineChild { target }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let released = DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..v.containers[cpu.owning_ctn] }), ..v
        };
        DomainView { cpus: released.cpus.update(target as int, Some(CpuU { state: CpuState::Idle, op: CpuOpState::Idle, ..released.cpus[target as int]->Some_0 })), ..released }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); reveal(kernel_u_cpu_ownership_wf);
        assert(in_domain(u1, b, u1.cpu_arr[target as int].owning_ctn)) by { reveal(kernel_u_container_tree_wf); };
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); reveal(kernel_u_cpu_ownership_wf);
        assert(in_domain(u2, b, u2.cpu_arr[target as int].owning_ctn)) by { reveal(kernel_u_container_tree_wf); };
    };
}

/// The step of `cpu_online_child_step_lr` preserves isolation.
pub proof fn cpu_online_child_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, target: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        cpu_online_child_step_pre(old_u, cpu_id, target),
        cpu_online_child_step(old_u, new_u, cpu_id, target),
    ensures isolated(new_u, a, b),
{
    reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The offline-request result of a cpu of `b` reads only the view of `b`: its own cpu and, when `target`
/// belongs to its container, that cpu; a `target` outside the view is rejected in both states.
pub proof fn cpu_offline_request_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, target: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures cpu_offline_request_syscall_result(u1, cpu_id, target) == cpu_offline_request_syscall_result(u2, cpu_id, target),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        &&& v1.cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])
        &&& v1.cpus[cpu_id as int] == v2.cpus[cpu_id as int]
        &&& index_valid(NUM_CPUS, target) ==> v1.cpus[target as int] == v2.cpus[target as int]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The online result of a cpu of `b` reads only the view of `b`, as `cpu_offline_request_syscall_result_oc`.
pub proof fn cpu_online_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, target: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures cpu_online_syscall_result(u1, cpu_id, target) == cpu_online_syscall_result(u2, cpu_id, target),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        &&& v1.cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])
        &&& v1.cpus[cpu_id as int] == v2.cpus[cpu_id as int]
        &&& index_valid(NUM_CPUS, target) ==> v1.cpus[target as int] == v2.cpus[target as int]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// The child offline-request result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`, the
/// state its second section starts from, in which the cpu still runs the same process of the same container: its own cpu, its
/// container and process, and `target` when that cpu lies in the domain. Every child of the caller's container lies in the domain,
/// so a `target` outside the view is rejected in both states.
pub proof fn cpu_offline_request_child_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, child: usize, target: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        m1.ctn_mp.dom().contains(b),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures cpu_offline_request_child_syscall_result(u1, m1, cpu_id, child, target) == cpu_offline_request_child_syscall_result(u2, m2, cpu_id, child, target),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        let caller = u1.cpu_arr[cpu_id as int].owning_ctn;
        let children = m1.ctn_mp[caller].children;
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let p = u1.cpu_arr[cpu_id as int].current_prc->Some_0;
            &&& v1.cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])
            &&& v1.containers.dom().contains(caller) && v1.containers[caller] == v2.containers[caller]
            &&& v1.processes.dom().contains(p) && v1.processes[p] == v2.processes[p]
            &&& w1.containers.dom().contains(caller) && w1.containers[caller] == w2.containers[caller]
            &&& index_valid(NUM_CPUS, target) ==> w1.cpus[target as int] == w2.cpus[target as int]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
        if child < children.len() {
            assert(domain_view(m1, b).containers.dom().contains(children[child as int])) by {
                reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
            };
        }
    }
}

/// The child online result of a running cpu of `b` reads only the view of `b` in `u1` and `m1`, as
/// `cpu_offline_request_child_syscall_result_oc`.
pub proof fn cpu_online_child_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, child: usize, target: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        m1.ctn_mp.dom().contains(b),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures cpu_online_child_syscall_result(u1, m1, cpu_id, child, target) == cpu_online_child_syscall_result(u2, m2, cpu_id, child, target),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        let caller = u1.cpu_arr[cpu_id as int].owning_ctn;
        let children = m1.ctn_mp[caller].children;
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let p = u1.cpu_arr[cpu_id as int].current_prc->Some_0;
            &&& v1.cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])
            &&& v1.containers.dom().contains(caller) && v1.containers[caller] == v2.containers[caller]
            &&& v1.processes.dom().contains(p) && v1.processes[p] == v2.processes[p]
            &&& w1.containers.dom().contains(caller) && w1.containers[caller] == w2.containers[caller]
            &&& index_valid(NUM_CPUS, target) ==> w1.cpus[target as int] == w2.cpus[target as int]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
        if child < children.len() {
            assert(domain_view(m1, b).containers.dom().contains(children[child as int])) by {
                reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
            };
        }
    }
}

/// The offline-check result of a cpu of `b` reads only the view of `b`: the cpu, its container's request
/// bits, and its current process and thread, which that container owns.
pub proof fn cpu_offline_check_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures cpu_offline_check_syscall_result(u1, cpu_id) == cpu_offline_check_syscall_result(u2, cpu_id),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.containers.dom().contains(cpu.owning_ctn)
        &&& v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
        &&& cpu.current_prc is Some ==> {
            &&& v1.processes.dom().contains(cpu.current_prc->Some_0)
            &&& v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
            &&& v1.threads.dom().contains(cpu.current_thrd->Some_0)
            &&& v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
        }
    }) by { reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_cpu_current_pair_wf); };
}
} // verus!
