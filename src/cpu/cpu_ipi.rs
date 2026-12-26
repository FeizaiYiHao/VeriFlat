use vstd::prelude::*;
use crate::*;

// Platform implementation: send a wake-up IPI to `target`; enable interrupts and halt as one event.
unsafe extern "C" {
    fn veriflat_send_ipi(target: usize);
    fn veriflat_sti_hlt();
}

verus! {
/// Platform wake-up IPI: releases remote cpu `target` from `wait_until_online` into its idle loop. Sending it uses
/// the target's kernel-call permission; the target moves to `Idle`, and the wake-up vector joins its pending vectors.
// TCB: the platform wake-up IPI sent through the boot glue (an ICR write); the model moves the target to `Idle` and raises
// the wake-up vector on it.
#[verifier::external_body]
pub fn ipi_wake(target: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, perm: Tracked<&KernelCallPerm>, Tracked(lctx): Tracked<&LocalContext>)
    requires
        index_valid(NUM_CPUS, target),
        target != lctx.cpu_id(),
        perm.view().cpu_id() == target,
        lctx.lock_phase() is Release,
    ensures
        final(cpu_op).view() == old(cpu_op).view().update(target as int, CpuOpState::Idle),
        final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
        final(cpu_op).irq() == old(cpu_op).irq().update(target as int, CpuIrqState { pending: old(cpu_op).irq()[target as int].pending.insert(IrqVector::Wake), ..old(cpu_op).irq()[target as int] }),
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.mark_idle_after_wake(target); }
}

/// Wake-up IPI to cpu `target`, which this thread does not hold: an ICR write (`veriflat_send_ipi`) whose effect is that the
/// wake-up vector joins the target's pending vectors; nothing else changes. Requires the Release phase: the vector belongs to
/// the sender's committed section (a delivery acts on it).
// TCB: the platform wake-up IPI sent through the boot glue; the model raises the wake-up vector on the target.
#[verifier::external_body]
pub fn ipi_raise_wake(target: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>)
    requires
        index_valid(NUM_CPUS, target),
        target != lctx.cpu_id(),
        lctx.lock_phase() is Release,
    ensures
        final(cpu_op).view() == old(cpu_op).view(),
        final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
        final(cpu_op).irq() == old(cpu_op).irq().update(target as int, CpuIrqState { pending: old(cpu_op).irq()[target as int].pending.insert(IrqVector::Wake), ..old(cpu_op).irq()[target as int] }),
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.wake_raised(target); }
}

/// Halt cpu `cpu_id` until an interrupt arrives: `sti; hlt` (`veriflat_sti_hlt`), which enables interrupts and halts as one
/// event, the environment event `kernel_k_sti_hlt`: the cpu halts when no vector is pending at that instant, and a vector
/// pending then is delivered at once instead. It returns after the delivery that ends the halt (`kernel_k_interrupt_taken`,
/// or an NMI). Called by the trap layer only, right after a kernel step of `cpu_id` that left its interrupt flag clear
/// (`CpuLockedArray::exit_step_wunlock_own_cpu_interrupts_off`), with no instruction in between that sets the flag; the
/// `requires` state that and are assumed by that caller. It changes no kernel object, and verified code does not call it.
// TCB: `sti; hlt` in the boot glue.
#[verifier::external_body]
pub fn halt_until_interrupt(cpu_id: CpuId, Tracked(cpu_op): Tracked<&CpuOpArray>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_op.view()[cpu_id as int] is Idle || cpu_op.view()[cpu_id as int] is Off,
        !cpu_op.irq()[cpu_id as int].interrupts_on,
        !cpu_op.irq()[cpu_id as int].halted,
{
    unsafe { veriflat_sti_hlt(); }
}
}
