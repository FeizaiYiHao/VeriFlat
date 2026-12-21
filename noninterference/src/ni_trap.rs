use vstd::prelude::*;
use crate::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn trap_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn trap_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// A cpu of `a` entering its trap path from user mode changes only that cpu, which `a` owns.
pub proof fn trap_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_enter_step_pre(old_u, cpu_id),
        kernel_u_trap_enter_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_trap_enter_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same trap entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn trap_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_trap_enter_step_pre(u1, cpu_id), kernel_u_trap_enter_step(u1, n1, cpu_id),
        kernel_u_trap_enter_step_pre(u2, cpu_id), kernel_u_trap_enter_step(u2, n2, cpu_id),
        step_choice(StepLabel::TrapEnter, u1, n1, cpu_id, b) == step_choice(StepLabel::TrapEnter, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::TrapEnter, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| DomainView { cpus: v.cpus.update(cpu_id as int, Some(CpuU { op: CpuOpState::Trap, ..v.cpus[cpu_id as int]->Some_0 })), ..v };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_trap_enter_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_trap_enter_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `trap_enter_step_lr` preserves isolation.
pub proof fn trap_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_enter_step_pre(old_u, cpu_id),
        kernel_u_trap_enter_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_trap_enter_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A cpu of `a` returning from its trap path to user mode changes only that cpu, which `a` owns.
pub proof fn trap_return_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_return_step_pre(old_u, cpu_id),
        kernel_u_trap_return_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_trap_return_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same trap return, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn trap_return_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_trap_return_step_pre(u1, cpu_id), kernel_u_trap_return_step(u1, n1, cpu_id),
        kernel_u_trap_return_step_pre(u2, cpu_id), kernel_u_trap_return_step(u2, n2, cpu_id),
        step_choice(StepLabel::TrapReturn, u1, n1, cpu_id, b) == step_choice(StepLabel::TrapReturn, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::TrapReturn, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| DomainView { cpus: v.cpus.update(cpu_id as int, Some(CpuU { op: CpuOpState::User, ..v.cpus[cpu_id as int]->Some_0 })), ..v };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_trap_return_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_trap_return_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `trap_return_step_lr` preserves isolation.
pub proof fn trap_return_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_return_step_pre(old_u, cpu_id),
        kernel_u_trap_return_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_trap_return_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A marked cpu of `a` diverting from its trap path to its idle loop changes only that cpu, which `a` owns.
pub proof fn trap_divert_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_divert_step_pre(old_u, cpu_id),
        kernel_u_trap_divert_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_trap_divert_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same trap divert, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn trap_divert_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_trap_divert_step_pre(u1, cpu_id), kernel_u_trap_divert_step(u1, n1, cpu_id),
        kernel_u_trap_divert_step_pre(u2, cpu_id), kernel_u_trap_divert_step(u2, n2, cpu_id),
        step_choice(StepLabel::TrapDivert, u1, n1, cpu_id, b) == step_choice(StepLabel::TrapDivert, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::TrapDivert, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| DomainView { cpus: v.cpus.update(cpu_id as int, Some(CpuU { op: CpuOpState::Idle, ..v.cpus[cpu_id as int]->Some_0 })), ..v };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_trap_divert_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_trap_divert_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `trap_divert_step_lr` preserves isolation.
pub proof fn trap_divert_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_divert_step_pre(old_u, cpu_id),
        kernel_u_trap_divert_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_trap_divert_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// User code on a cpu of `a` changing the registers of its running thread, which `a` owns, leaves the view of `b` unchanged.
pub proof fn regs_changed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, regs: Registers, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_regs_written_step_pre(old_u, cpu_id),
        kernel_u_regs_written_step(old_u, new_u, cpu_id, regs),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same register change, made by user code on a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn regs_changed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    regs: Registers, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_regs_written_step_pre(u1, cpu_id), kernel_u_regs_written_step(u1, n1, cpu_id, regs),
        kernel_u_regs_written_step_pre(u2, cpu_id), kernel_u_regs_written_step(u2, n2, cpu_id, regs),
        step_choice(StepLabel::RegsChanged { regs }, u1, n1, cpu_id, b) == step_choice(StepLabel::RegsChanged { regs }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::RegsChanged { regs }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        DomainView { threads: v.threads.insert(thrd_ptr, ThreadU { regs, ..v.threads[thrd_ptr] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `regs_changed_step_lr` preserves isolation.
pub proof fn regs_changed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, regs: Registers, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_regs_written_step_pre(old_u, cpu_id),
        kernel_u_regs_written_step(old_u, new_u, cpu_id, regs),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// User code on a cpu of `a` changing the extended registers of its running thread, which `a` owns, leaves the view of `b` unchanged.
pub proof fn fp_regs_changed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, fp: FpState, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_fp_regs_written_step_pre(old_u, cpu_id),
        kernel_u_fp_regs_written_step(old_u, new_u, cpu_id, fp),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same extended-register change, made by user code on a cpu of `b` in both states, give equal views of
/// `b` afterwards.
pub proof fn fp_regs_changed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    fp: FpState, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_fp_regs_written_step_pre(u1, cpu_id), kernel_u_fp_regs_written_step(u1, n1, cpu_id, fp),
        kernel_u_fp_regs_written_step_pre(u2, cpu_id), kernel_u_fp_regs_written_step(u2, n2, cpu_id, fp),
        step_choice(StepLabel::FpRegsChanged { fp }, u1, n1, cpu_id, b) == step_choice(StepLabel::FpRegsChanged { fp }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::FpRegsChanged { fp }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        DomainView { threads: v.threads.insert(thrd_ptr, ThreadU { fp: Some(fp), ..v.threads[thrd_ptr] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `fp_regs_changed_step_lr` preserves isolation.
pub proof fn fp_regs_changed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, fp: FpState, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_fp_regs_written_step_pre(old_u, cpu_id),
        kernel_u_fp_regs_written_step(old_u, new_u, cpu_id, fp),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Writing the syscall return values into the registers of the thread a cpu of `a` runs, which `a` owns, leaves the view of `b` unchanged.
pub proof fn trap_return_values_written_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_return_values_written_step_pre(old_u, cpu_id),
        kernel_u_trap_return_values_written_step(old_u, new_u, cpu_id, rax, rdx, rsi),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same return values written into the thread a cpu of `b` runs in both states give equal views of
/// `b` afterwards.
pub proof fn trap_return_values_written_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kernel_u_trap_return_values_written_step_pre(u1, cpu_id), kernel_u_trap_return_values_written_step(u1, n1, cpu_id, rax, rdx, rsi),
        kernel_u_trap_return_values_written_step_pre(u2, cpu_id), kernel_u_trap_return_values_written_step(u2, n2, cpu_id, rax, rdx, rsi),
        step_choice(StepLabel::TrapReturnValuesWritten { rax, rdx, rsi }, u1, n1, cpu_id, b)
            == step_choice(StepLabel::TrapReturnValuesWritten { rax, rdx, rsi }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::TrapReturnValuesWritten { rax, rdx, rsi }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        DomainView { threads: v.threads.insert(thrd_ptr, ThreadU { regs: Registers { rax, rdx, rsi, ..thread.regs }, ..thread }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step); reveal(kernel_u_cpu_ownership_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// The step of `trap_return_values_written_step_lr` preserves isolation.
pub proof fn trap_return_values_written_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kernel_u_trap_return_values_written_step_pre(old_u, cpu_id),
        kernel_u_trap_return_values_written_step(old_u, new_u, cpu_id, rax, rdx, rsi),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}
} // verus!
