//! The hardware register state of every cpu.
//!
//! TCB model of `CpuRegsArray`. Entry `cpu_id` is the general-purpose and interrupt-frame register state of cpu `cpu_id`.
//! Only the unverified boot glue creates it, as the `Tracked::assume_new()` argument of `finish_init_from_boot`, whose
//! `requires` the glue guarantees: every entry is the root thread's first frame. The kernel never writes it: after init only
//! the trap-handler env events change it, user code through `kernel_k_regs_changed`, trap entry, which leaves it
//! unconstrained, through `kernel_k_trap_enter`, and trap return, which loads the frame of the thread the cpu runs, through
//! `kernel_k_trap_return`.
use vstd::prelude::*;
use crate::*;

verus! {
/// Hardware registers of every cpu, created only by the boot glue and written only by the trap-handler env events.
pub tracked struct CpuRegsArray {
    ghost regs: Seq<Registers>,
}

impl CpuRegsArray {
    pub closed spec fn view(&self) -> Seq<Registers> { self.regs }
}
}
