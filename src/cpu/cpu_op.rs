//! Per-cpu running state and the per-cpu kernel-call permission.
//!
//! TCB model of `CpuOpState`. A cpu runs with its interrupt flag clear while it is `InStep`, and outside a step only on
//! its way from a step that left the flag clear to the `sti; hlt` of its idle loop or Off wait (the flag itself is in
//! `CpuInterruptState`, and `cpu_interrupt_state_wf` states the relation). `Off` is the hardware Off state: the cpu
//! halts in `wait_until_online`; it is written at the step exit that published Off and left by the wake IPI of
//! `ipi_wake`. `Idle` is the idle loop, which halts with `sti; hlt`; `User` is ring 3; `Trap` is the IF=1 kernel
//! segment running without the own cpu lock (User to Trap at `syscall` and the interrupt gates, Trap to User at
//! `sysretq`/`iretq`, Trap to Idle when the trap exit diverts after a running-to-idle IPI or a syscall returns
//! CpuIdle); `InStep` is a cpu that write-holds its own cpu lock with its own `KernelCallPerm` in its `LocalContext`.
//! `CpuLockedArray::wlock_own_cpu_enter_step` enters it, clearing IF when the lock is granted, and
//! `CpuLockedArray::exit_step_wunlock_own_cpu` leaves it, setting IF after the release; they are called by
//! `KernelK::wlock_own_cpu` and `KernelK::wunlock_own_cpu`. The only writers are that enter and that exit,
//! `ipi_remote_running_to_idle_raw` (to Idle), `ipi_wake` (to Idle), and the boot trampolines; the trap U steps and the
//! step-boundary havoc account for the trampolines' writes.
//!
//! TCB model of each cpu's interrupt hardware (`CpuInterruptState`, field `interrupts`): the vectors pending for it
//! (accepted by its local APIC, or sent and on their way there), its interrupt flag, and whether it is halted. The only
//! writers are the primitives that execute `cli` / `sti` (the own-cpu enter and exits), the IPI senders (`ipi_wake`,
//! `ipi_wake_under_work_lock`) and the environment events of `kernel_env_step_spec.rs` (the timer raising its vector, a
//! delivery, the `sti; hlt` of the trusted halt `halt_until_interrupt`). Abstracted: the local APIC's in-service
//! register, priorities and EOI. The model lets any pending vector be delivered whenever the flag is set; the real
//! deliveries are among those because every source is edge-triggered, the glue keeps TPR at 0, and every handler of a
//! vector that sets an in-service bit signals EOI before anything that may run long or reach the `sti; hlt` of the idle
//! loop, so in-service vectors only order deliveries (TrustedBase §6.7). Also abstracted: the short stretches of the
//! trap layer outside kernel steps where the flag is clear (a delivery the model allows there happens at the next `sti`
//! or `iretq`), and the timer's count (the model lets the timer raise its vector at any time; `kernel_k_timer_raised`
//! says when the glue's timer does).
//!
//! NMIs are outside this model. They are not maskable, so one can arrive at any instruction, also inside a kernel step.
//! The remote flushes (`flush_remote_pcid`, `flush_remote_va_range`) send them, and their contracts state their effect
//! within the sender's step; the platform may send others (firmware or a hypervisor; the glue masks LINT1). An NMI that
//! ends a `hlt` is recorded at the cpu's next step entry (`CpuOpArray::enter_step`). This is sound only because the
//! trap layer's NMI handler (`handle_nmi`) serves the flush requests posted to its cpu, does nothing for any other NMI,
//! returns with `iretq`, and does nothing else: it takes no lock, logs nothing, sends no interrupt, executes no `cli`,
//! `sti` or EOI (so the interrupt flag, the pending vectors and the halt state are as the interrupted code left them),
//! and touches no kernel object and no state of the interrupted code but one: when it interrupted ring 0 at the `hlt`
//! of `veriflat_enable_interrupts_and_halt`, which it can only have done between that `sti` and that `hlt` (a processor
//! need not hold NMIs back in the STI shadow), it moves the saved `rip` past the `hlt`, so that `halt_until_interrupt`
//! returns without halting and a vector pending then is delivered at once. In the model that is `kernel_k_halt_issued`
//! followed by that delivery, or, with no vector pending, a halt that the NMI ended.
use vstd::prelude::*;
use crate::*;

verus! {
pub ghost enum CpuOpState {
    Off,
    Idle,
    User,
    Trap,
    InStep,
}

/// The resting state a cpu returns to when it leaves a kernel step: Running to Trap, Idle to Idle, Off to Off.
pub open spec fn cpu_op_after_step(state: CpuState) -> CpuOpState {
    match state {
        CpuState::Running => CpuOpState::Trap,
        CpuState::Idle => CpuOpState::Idle,
        CpuState::Off => CpuOpState::Off,
    }
}

/// A user store a cpu has issued and not yet written to memory: translated through the TLB entry `(pcid, size, base_va)`,
/// it will write into the frame at `frame`.
pub ghost struct PendingStore {
    pub pcid: Pcid,
    pub size: PageSize,
    pub base_va: VAddr,
    pub frame: PAddr,
}

/// The maskable interrupt vectors of this system that can be pending: the scheduling tick and the wake-up IPI. The
/// running-to-idle IPI has a vector too, but it is one synchronous trusted step outside the pending set: its sender
/// (`ipi_remote_running_to_idle_raw`) waits until the target took it and acknowledged, and the target, which runs its victim
/// thread, is neither inside a kernel step nor halted, so its other deliveries meanwhile can be ordered after the sender's
/// step (`CpuOpArray::ipi_running_to_idle`). No other vector is programmed: the glue masks the PICs (after moving their
/// vectors out of the exception range) and every local interrupt but the timer, never programs the I/O APIC, blocks every
/// MSI by interrupt remapping (an empty table, compatibility format off), and masks the remapping units' own event
/// interrupts (TrustedBase §6.7). A vector that arrives anyway, and the local APIC's spurious vector, change no model state:
/// their handlers (`unexpected_irq`, `spurious_interrupt`) touch nothing the model sees.
pub ghost enum InterruptVector {
    Timer,
    Wake,
}

/// The interrupt hardware of one cpu: the vectors pending for it, each accepted by its local APIC (in its IRR) or sent and
/// on its way there, at most one instance each (the IRR has one bit per vector: a vector raised again while pending
/// merges with it; once one is delivered, one more instance can be accepted while the first is in service, which the model
/// shows as a new raise); its interrupt flag; and whether it executed `hlt` and waits for an interrupt.
pub ghost struct CpuInterruptState {
    pub pending: Set<InterruptVector>,
    pub interrupts_on: bool,
    pub halted: bool,
}

/// Running state of every cpu, the user stores in its store buffer and its interrupt hardware, written only by the TCB
/// primitives of this module and by the hardware primitives that take it (the remote flushes of `cpu_tlb_flush.rs`, the
/// IPI senders, the trusted halt). Only the unverified boot glue creates it, as the `Tracked::assume_new()` argument of
/// `finish_init_from_boot`, whose `requires` the glue guarantees: cpu 0 Idle, every other cpu Off (not yet started), every
/// store buffer empty, no vector pending and no cpu halted.
pub tracked struct CpuOpArray {
    ghost ops: Seq<CpuOpState>,
    ghost store_buffers: Map<CpuId, Set<PendingStore>>,
    ghost interrupts: Seq<CpuInterruptState>,
}

impl CpuOpArray {
    pub closed spec fn view(&self) -> Seq<CpuOpState> { self.ops }

    /// The store buffer of every cpu: the user stores it has issued and not yet written to memory.
    pub closed spec fn store_buffers(&self) -> Map<CpuId, Set<PendingStore>> { self.store_buffers }

    /// The store buffer of cpu `cpu_id`.
    #[verifier::inline]
    pub open spec fn store_buffer(&self, cpu_id: CpuId) -> Set<PendingStore> { self.store_buffers().spec_index(cpu_id) }

    /// The interrupt hardware of every cpu.
    pub closed spec fn interrupts(&self) -> Seq<CpuInterruptState> { self.interrupts }

    /// TCB: cpu `cpu_id` enters a kernel step by write-locking its own cpu in `CpuLockedArray::wlock_own_cpu_enter_step`; the
    /// LOCKed instruction that grants the lock drains its store buffer, and the `cli` under the lock guard clears its
    /// interrupt flag. A cpu that executes is not halted (an NMI may have ended its `hlt`).
    #[verifier::external_body]
    pub(crate) proof fn enter_step(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, CpuOpState::InStep),
            final(self).store_buffers() == old(self).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { interrupts_on: false, halted: false, ..old(self).interrupts()[cpu_id as int] }),
    { unimplemented!() }

    /// TCB: cpu `cpu_id` leaves its kernel step in `CpuLockedArray::exit_step_wunlock_own_cpu` and rests in the state its
    /// scheduling state implies; the `sti` after the release sets its interrupt flag.
    #[verifier::external_body]
    pub(crate) proof fn exit_step(tracked &mut self, cpu_id: CpuId, state: CpuState)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, cpu_op_after_step(state)),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { interrupts_on: true, ..old(self).interrupts()[cpu_id as int] }),
    { unimplemented!() }

    /// TCB: cpu `cpu_id` leaves its kernel step in `CpuLockedArray::exit_step_wunlock_own_cpu_for_halt` and rests in
    /// the state its scheduling state implies, with its interrupt flag still clear: no `sti` follows the release.
    #[verifier::external_body]
    pub(crate) proof fn exit_step_for_halt(tracked &mut self, cpu_id: CpuId, state: CpuState)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, cpu_op_after_step(state)),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts(),
    { unimplemented!() }

    /// TCB: the IPI of `ipi_remote_running_to_idle_raw` moves remote cpu `cpu_id` to its idle loop; called only there. Taking
    /// the interrupt drains its store buffer. The vector it raises is taken before the sender's call returns (the target
    /// runs its victim, so it is neither inside a kernel step nor halted), so the target's interrupt state ends unchanged.
    #[verifier::external_body]
    pub(crate) proof fn ipi_running_to_idle(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, CpuOpState::Idle),
            final(self).store_buffers() == old(self).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(self).interrupts() == old(self).interrupts(),
    { unimplemented!() }

    /// TCB: a wake-up IPI sent by `ipi_wake_under_work_lock` to cpu `cpu_id`: the wake-up vector joins its pending
    /// vectors; called only there.
    #[verifier::external_body]
    pub(crate) proof fn ipi_wake_under_work_lock(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view(),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { pending: old(self).interrupts()[cpu_id as int].pending.insert(InterruptVector::Wake), ..old(self).interrupts()[cpu_id as int] }),
    { unimplemented!() }

    /// TCB: the wake-up IPI of `ipi_wake` releases remote cpu `cpu_id` from `wait_until_online` into its idle loop;
    /// called only there. The wake-up vector joins the target's pending vectors.
    #[verifier::external_body]
    pub(crate) proof fn mark_idle_after_wake(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, CpuOpState::Idle),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { pending: old(self).interrupts()[cpu_id as int].pending.insert(InterruptVector::Wake), ..old(self).interrupts()[cpu_id as int] }),
    { unimplemented!() }
}

/// Permission to run kernel code on, and to interrupt, cpu `cpu_id`. One per cpu; only the unverified boot glue creates
/// them, as the `Tracked::assume_new()` argument of `Cpu::new_boot_array`, whose `requires` the glue guarantees: one
/// permission for every cpu id, carrying that id.
pub tracked struct KernelCallPerm {
    ghost cpu_id: CpuId,
}

impl KernelCallPerm {
    pub closed spec fn cpu_id(&self) -> CpuId { self.cpu_id }
}
}
