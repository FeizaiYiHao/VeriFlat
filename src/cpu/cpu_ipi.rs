use vstd::prelude::*;
use crate::*;

// Platform implementation: send a wake-up IPI to `target`.
unsafe extern "C" {
    fn veriflat_send_ipi(target: usize);
}

verus! {
/// Platform wake-up IPI: releases remote cpu `target` from `wait_until_online` into its idle loop. Sending it uses
/// the target's kernel-call permission; the target moves to `Idle`.
// TCB: the platform wake-up IPI sent through the boot glue; the model moves the target to `Idle`.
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
{
    unsafe { veriflat_send_ipi(target); }
    proof { cpu_op.mark_idle_after_wake(target); }
}
}
