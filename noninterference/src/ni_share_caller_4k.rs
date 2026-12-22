use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_share_caller_4k_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn share_caller_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn share_caller_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Holding a caller share on a cpu of `a` locks the cpu, its running thread, and the thread's recorded caller, which shares its
/// container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_hold_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4k, target: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_hold_step_pre(old_u, cpu_id, source, target),
        share_caller_4k_hold_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same caller-share hold, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn share_caller_4k_hold_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_caller_4k_hold_step_pre(u1, cpu_id, source_range, target_range), share_caller_4k_hold_step(u1, n1, cpu_id),
        share_caller_4k_hold_step_pre(u2, cpu_id, source_range, target_range), share_caller_4k_hold_step(u2, n2, cpu_id),
        step_choice(StepLabel::ShareCaller4kHold { source_range, target_range }, u1, n1, cpu_id, b) == step_choice(StepLabel::ShareCaller4kHold { source_range, target_range }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ShareCaller4kHold { source_range, target_range }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let caller_ptr = v.threads[thrd_ptr].caller->Some_0;
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[thrd_ptr] })
                .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[caller_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `share_caller_4k_hold_step_lr` preserves isolation.
pub proof fn share_caller_4k_hold_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4k, target: VaRange4k, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_hold_step_pre(old_u, cpu_id, source, target),
        share_caller_4k_hold_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Entering a caller share on a cpu of `a` locks the cpu, its running thread, the caller, and the page tables and range windows of
/// their two processes, all of the cpu's container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4k, target: VaRange4k, phase: Map4kPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_enter_step_pre(old_u, cpu_id, source, target, phase),
        share_caller_4k_enter_step(old_u, new_u, cpu_id, source, target, phase),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); }

/// The view of `b` after a `share_caller_4k_enter` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn share_caller_4k_enter_post_view(v: DomainView, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k,
    phase: Map4kPhase) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let caller = v.threads[caller_ptr];
    let sp = v.processes[thread.owning_prc];
    let tp = v.processes[caller.owning_prc];
    let st = sp.pt->Some_0;
    let tt = tp.pt->Some_0;
    let progress = SyscallProgress::Share4k { source_range, target_range, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::ShareCaller4k };
    let target_lock = if phase is Read { tt.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } };
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(progress), ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..caller }),
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU {
            lock_state: st.lock_state.with_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_locking_range(st.pt_window_locks, source_range, cpu_id), ..st
        }), ..sp }).insert(caller.owning_prc, ProcessU { pt: Some(PageTableU {
            lock_state: target_lock, pt_window_locks: pagetable_window_locks_after_locking_range(tt.pt_window_locks, target_range, cpu_id), ..tt
        }), ..tp }),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })), ..v
    }
}

/// The view of `b` after a `share_caller_4k_enter` step on a cpu of `b` is `share_caller_4k_enter_post_view` of its view before.
pub proof fn share_caller_4k_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, source_range: VaRange4k,
    target_range: VaRange4k, phase: Map4kPhase, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        share_caller_4k_enter_step_pre(u, cpu_id, source_range, target_range, phase), share_caller_4k_enter_step(u, n, cpu_id, source_range, target_range, phase),
    ensures domain_view(n, b) == share_caller_4k_enter_post_view(domain_view(u, b), cpu_id, source_range, target_range, phase),
{
    assert(domain_view(n, b) =~~= share_caller_4k_enter_post_view(domain_view(u, b), cpu_id, source_range, target_range, phase)) by {
        reveal(share_caller_4k_enter_post_view); reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    };
}

/// Equal views of `b` and the same caller-share entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn share_caller_4k_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, source_range: VaRange4k, target_range: VaRange4k, phase: Map4kPhase, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_caller_4k_enter_step_pre(u1, cpu_id, source_range, target_range, phase), share_caller_4k_enter_step(u1, n1, cpu_id, source_range, target_range, phase),
        share_caller_4k_enter_step_pre(u2, cpu_id, source_range, target_range, phase), share_caller_4k_enter_step(u2, n2, cpu_id, source_range, target_range, phase),
        step_choice(StepLabel::ShareCaller4kEnter { source_range, target_range, phase }, u1, n1, cpu_id, b) == step_choice(StepLabel::ShareCaller4kEnter { source_range, target_range, phase }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ShareCaller4kEnter { source_range, target_range, phase }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    share_caller_4k_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, source_range, target_range, phase, b);
    share_caller_4k_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, source_range, target_range, phase, b);
}

/// The step of `share_caller_4k_enter_step_lr` preserves isolation.
pub proof fn share_caller_4k_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, source: VaRange4k, target: VaRange4k, phase: Map4kPhase, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_enter_step_pre(old_u, cpu_id, source, target, phase),
        share_caller_4k_enter_step(old_u, new_u, cpu_id, source, target, phase),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); reveal(kernel_u_thread_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Downgrading a caller share on a cpu of `a` changes only the lock mode of the caller's page table, whose process is in the running
/// thread's container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_downgrade_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_downgrade_step_pre(old_u, cpu_id),
        share_caller_4k_downgrade_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same caller-share downgrade, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn share_caller_4k_downgrade_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_caller_4k_downgrade_step_pre(u1, cpu_id), share_caller_4k_downgrade_step(u1, n1, cpu_id),
        share_caller_4k_downgrade_step_pre(u2, cpu_id), share_caller_4k_downgrade_step(u2, n2, cpu_id),
        step_choice(StepLabel::ShareCaller4kDowngrade, u1, n1, cpu_id, b) == step_choice(StepLabel::ShareCaller4kDowngrade, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ShareCaller4kDowngrade, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thread = v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0];
        let target = v.threads[thread.caller->Some_0].owning_prc;
        let process = v.processes[target];
        DomainView {
            processes: v.processes.insert(target, ProcessU { pt: Some(PageTableU { lock_state: process.pt->Some_0.lock_state.with_reader(cpu_id), ..process.pt->Some_0 }), ..process }),
            ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); };
}

/// The step of `share_caller_4k_downgrade_step_lr` preserves isolation.
pub proof fn share_caller_4k_downgrade_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_downgrade_step_pre(old_u, cpu_id),
        share_caller_4k_downgrade_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Exiting a caller share on a cpu of `a` unlocks the cpu, its running thread, the caller, and the page tables and range windows of
/// their two processes, all of the cpu's container, so it leaves the view of `b` unchanged.
pub proof fn share_caller_4k_exit_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_exit_step_pre(old_u, cpu_id),
        share_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// The view of `b` after a `share_caller_4k_exit` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn share_caller_4k_exit_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let thread = v.threads[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let progress = thread.syscall_progress->Some_0;
    let target = v.threads[caller_ptr].owning_prc;
    let sp = v.processes[thread.owning_prc];
    let tp = v.processes[target];
    let st = sp.pt->Some_0;
    let tt = tp.pt->Some_0;
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread })
            .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..v.threads[caller_ptr] }),
        processes: v.processes.insert(thread.owning_prc, ProcessU { pt: Some(PageTableU {
            lock_state: st.lock_state.without_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_unlocking_range(st.pt_window_locks, progress->Share4k_source_range), ..st
        }), ..sp }).insert(target, ProcessU { pt: Some(PageTableU {
            lock_state: tt.lock_state.without_reader(cpu_id), pt_window_locks: pagetable_window_locks_after_unlocking_range(tt.pt_window_locks, progress->Share4k_target_range), ..tt
        }), ..tp }),
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })), ..v
    }
}

/// The view of `b` after a `share_caller_4k_exit` step on a cpu of `b` is `share_caller_4k_exit_post_view` of its view before.
pub proof fn share_caller_4k_exit_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        share_caller_4k_exit_step_pre(u, cpu_id), share_caller_4k_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == share_caller_4k_exit_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= share_caller_4k_exit_post_view(domain_view(u, b), cpu_id)) by { reveal(share_caller_4k_exit_post_view); reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); };
}

/// Equal views of `b` and the same caller-share exit, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn share_caller_4k_exit_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_caller_4k_exit_step_pre(u1, cpu_id), share_caller_4k_exit_step(u1, n1, cpu_id),
        share_caller_4k_exit_step_pre(u2, cpu_id), share_caller_4k_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::ShareCaller4kExit, u1, n1, cpu_id, b) == step_choice(StepLabel::ShareCaller4kExit, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ShareCaller4kExit, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    share_caller_4k_exit_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    share_caller_4k_exit_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `share_caller_4k_exit_step_lr` preserves isolation.
pub proof fn share_caller_4k_exit_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_exit_step_pre(old_u, cpu_id),
        share_caller_4k_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Releasing a caller share on a cpu of `a` unlocks the cpu, its running thread, and the caller, which shares its container, so it
/// leaves the view of `b` unchanged.
pub proof fn share_caller_4k_release_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_release_step_pre(old_u, cpu_id),
        share_caller_4k_release_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); }

/// Equal views of `b` and the same caller-share release, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn share_caller_4k_release_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_caller_4k_release_step_pre(u1, cpu_id), share_caller_4k_release_step(u1, n1, cpu_id),
        share_caller_4k_release_step_pre(u2, cpu_id), share_caller_4k_release_step(u2, n2, cpu_id),
        step_choice(StepLabel::ShareCaller4kRelease, u1, n1, cpu_id, b) == step_choice(StepLabel::ShareCaller4kRelease, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ShareCaller4kRelease, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let caller_ptr = v.threads[thrd_ptr].caller->Some_0;
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..v.threads[thrd_ptr] })
                .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..v.threads[caller_ptr] }),
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu })), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_caller_wf); };
}

/// The step of `share_caller_4k_release_step_lr` preserves isolation.
pub proof fn share_caller_4k_release_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_caller_4k_release_step_pre(old_u, cpu_id),
        share_caller_4k_release_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); reveal(kernel_u_thread_caller_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}
} // verus!
