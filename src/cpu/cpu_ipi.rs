use vstd::prelude::*;
use crate::*;

// Platform implementation: send a wake-up IPI to `target`; enable interrupts and halt as one event.
unsafe extern "C" {
    fn veriflat_send_ipi(target: usize);
    fn veriflat_enable_interrupts_and_halt();
}

verus! {
/// Platform wake-up IPI: releases remote cpu `target`, which exists, from `wait_until_online` into its idle loop. Sending
/// it uses the target's kernel-call permission; the target moves to `Idle`, and the wake-up vector joins its pending
/// vectors.
// TCB: the platform wake-up IPI sent through the boot glue (an ICR write); the model moves the target to `Idle` and raises
// the wake-up vector on it. The glue refuses `cpu_online` and `cpu_online_child` for a cpu id without a processor before it
// calls verified code, which the callers' `requires cpu_present(..)` state.
#[verifier::external_body]
pub fn ipi_wake(target: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, perm: Tracked<&KernelCallPerm>, Tracked(lctx): Tracked<&LocalContext>)
    requires
        index_valid(NUM_CPUS, target),
        target != lctx.cpu_id(),
        perm.view().cpu_id() == target,
        cpu_present(target),
        lctx.lock_phase() is Release,
    ensures
        final(cpu_op).view() == old(cpu_op).view().update(target as int, CpuOpState::Idle),
        final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
        final(cpu_op).interrupts() == old(cpu_op).interrupts().update(target as int, CpuInterruptState { pending: old(cpu_op).interrupts()[target as int].pending.insert(InterruptVector::Wake), ..old(cpu_op).interrupts()[target as int] }),
        final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.mark_idle_after_wake(target); }
}

/// Wake-up IPI to cpu `target`: an ICR write (`veriflat_send_ipi`). If a processor with that id exists, the wake-up vector
/// joins the vectors pending for `target` (it is on its way to the target's local APIC, or accepted there); otherwise the
/// glue sends nothing. Nothing else changes. The target's hardware reads its pending vectors without any lock (a delivery,
/// the `sti; hlt` of a halt), so a section sends after its last acquisition: the Release phase is required, as for
/// `ipi_wake` and `mark_kill`. A section that gives `target` work (a thread on its own shard, its offline request bit, a
/// new owning container whose shard for it may hold threads) sends in the same section, while it holds the lock under
/// which it writes the work; the two halting invariants of `KernelK::inv` are what force that, not this contract.
// TCB: the platform wake-up IPI sent through the boot glue; the model raises the wake-up vector on the target.
#[verifier::external_body]
pub fn ipi_wake_for_work(target: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>)
    requires
        index_valid(NUM_CPUS, target),
        lctx.lock_phase() is Release,
    ensures
        final(cpu_op).view() == old(cpu_op).view(),
        final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
        final(cpu_op).interrupts() == if cpu_present(target) {
            old(cpu_op).interrupts().update(target as int, CpuInterruptState { pending: old(cpu_op).interrupts()[target as int].pending.insert(InterruptVector::Wake), ..old(cpu_op).interrupts()[target as int] })
        } else { old(cpu_op).interrupts() },
        final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.ipi_wake_for_work(target); }
}

/// Halt cpu `cpu_id`, whose last kernel step decided to halt: `sti; hlt` (`veriflat_enable_interrupts_and_halt`), the
/// environment event `kernel_k_sti_hlt_executed`. It returns after the event that ends the halt, or at once when the cpu
/// does not halt: a delivery (`kernel_k_interrupt_delivered`), an NMI from any source (a flush NMI in the sender's step
/// when the cpu was halted at that step, as `kernel_k_halt_ended` when the halt began after it, since the remote flushes
/// run in the sender's Release phase; any other NMI as `kernel_k_halt_ended`; one between the `sti` and the `hlt` makes
/// the handler skip the `hlt`), an SMI whose handler does not restart the halt, a vector outside the model
/// (`unexpected_irq`, the spurious vector), or a further instance of a modelled vector that was on its way while an
/// earlier one was delivered (these three `kernel_k_halt_ended`). At the return the cpu's interrupt flag is set, it is not halted and no halt is decided; what
/// else changed meanwhile is what those events and other cpus' steps did. Called by the trap layer only, right after a
/// kernel step of `cpu_id` that decided to halt (`CpuLockedArray::exit_step_wunlock_own_cpu_for_halt`), with no
/// instruction in between that sets the interrupt flag. Verified code does not call it.
// TCB: `sti; hlt` in the boot glue. The glue passes a token it creates with `Tracked::assume_new()`: the `requires` are
// statements about the kernel's own `cpu_op` at the call, which the glue guarantees (TrustedBase §6.1).
#[verifier::external_body]
pub fn halt_until_interrupt(cpu_id: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        old(cpu_op).halt_decided()[cpu_id as int],
    ensures
        final(cpu_op).interrupts()[cpu_id as int].interrupt_flag,
        !final(cpu_op).interrupts()[cpu_id as int].halted,
        !final(cpu_op).halt_decided()[cpu_id as int],
{
    unsafe { veriflat_enable_interrupts_and_halt(); }
}
}
