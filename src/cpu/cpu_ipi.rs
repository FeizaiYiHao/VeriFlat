use vstd::prelude::*;
use crate::*;

// Platform implementation: send a wake-up IPI to `target`; enable interrupts and halt as one event.
unsafe extern "C" {
    fn veriflat_send_ipi(target: usize);
    fn veriflat_enable_interrupts_and_halt();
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
        final(cpu_op).interrupts() == old(cpu_op).interrupts().update(target as int, CpuInterruptState { pending: old(cpu_op).interrupts()[target as int].pending.insert(InterruptVector::Wake), ..old(cpu_op).interrupts()[target as int] }),
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.mark_idle_after_wake(target); }
}

/// Wake-up IPI to cpu `target`, which this thread does not hold: an ICR write (`veriflat_send_ipi`) whose effect is
/// that the wake-up vector joins the target's pending vectors (it is on its way to the target's local APIC, or accepted
/// there); nothing else changes. A section sends it when it gives `target` work (a run queue entry on `target`'s shard,
/// or `target`'s offline request bit), before the write that makes the work visible, while it write-holds `work_lock`:
/// that shard or that request cell, which the target's look (`cpu_halt_check`) also takes. So the target's look either
/// ends before this section takes the lock, and the vector then reaches a target that has kept its interrupts off since
/// the look, or starts after the section released it and sees the work. No lock phase is required: the vector changes
/// no kernel object, and an extra one only makes the target look again.
// TCB: the platform wake-up IPI sent through the boot glue; the model raises the wake-up vector on the target.
#[verifier::external_body]
pub fn ipi_wake_under_work_lock(target: CpuId, Ghost(work_lock): Ghost<KernelObjId>, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>)
    requires
        index_valid(NUM_CPUS, target),
        match work_lock {
            KernelObjId::SchedulerShard(sched_ptr, shard) => shard == target && typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, shard), TypedLockMode::Write),
            KernelObjId::CpuOfflineFlag(flags_ptr, cell) => cell == target && typed_lock_map_contains_mode(lctx.cpu_offline_flag_lock_map(), (flags_ptr, cell), TypedLockMode::Write),
            _ => false,
        },
    ensures
        final(cpu_op).view() == old(cpu_op).view(),
        final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
        final(cpu_op).interrupts() == old(cpu_op).interrupts().update(target as int, CpuInterruptState { pending: old(cpu_op).interrupts()[target as int].pending.insert(InterruptVector::Wake), ..old(cpu_op).interrupts()[target as int] }),
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.ipi_wake_under_work_lock(target); }
}

/// Halt cpu `cpu_id` until an interrupt arrives: `sti; hlt` (`veriflat_enable_interrupts_and_halt`), which enables
/// interrupts and halts as one event, the environment event `kernel_k_halt_issued`: the cpu halts when no vector is
/// pending at that instant, and a vector pending then is delivered at once instead. It returns after any event that
/// ends the `hlt` or keeps it from halting: a delivery (`kernel_k_interrupt_delivered`), an NMI from any source (also
/// one between the `sti` and the `hlt`, whose handler skips the `hlt`), an SMI whose handler does not restart the halt,
/// or a vector outside the model (`unexpected_irq`); all but the first change no model state, and the cpu's next step
/// entry clears `halted`. Called by the trap layer only, right after a kernel step of `cpu_id` that left its interrupt
/// flag clear (`CpuLockedArray::exit_step_wunlock_own_cpu_for_halt`), with no instruction in between that sets the
/// flag; the `requires` state that and are assumed by that caller. It changes no kernel object, and verified code does
/// not call it.
// TCB: `sti; hlt` in the boot glue.
#[verifier::external_body]
pub fn halt_until_interrupt(cpu_id: CpuId, Tracked(cpu_op): Tracked<&CpuOpArray>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_op.view()[cpu_id as int] is Idle || cpu_op.view()[cpu_id as int] is Off,
        !cpu_op.interrupts()[cpu_id as int].interrupts_on,
        !cpu_op.interrupts()[cpu_id as int].halted,
{
    unsafe { veriflat_enable_interrupts_and_halt(); }
}
}
