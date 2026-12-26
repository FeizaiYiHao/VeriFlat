//! Per-cpu running state and the per-cpu kernel-call permission.
//!
//! TCB model of `CpuOpState`. A cpu runs with its interrupt flag clear while it is `InStep`, and outside a step only on
//! its way from a step that left the flag clear to the `sti; hlt` of its idle loop or Off wait (the flag itself is in
//! `CpuIrqState`, and `cpu_interrupt_state_wf` states the relation). `Off` is the hardware Off state: the cpu halts in
//! `wait_until_online`; it is written at the step exit that published Off and left by the wake IPI of `ipi_wake`. `Idle`
//! is the idle loop, which halts with `sti; hlt`; `User` is ring 3; `Trap` is the IF=1 kernel segment running without the own cpu lock (User to Trap at
//! `syscall` and the interrupt gates, Trap to User at `sysretq`/`iretq`, Trap to Idle when the trap exit diverts after a
//! running-to-idle IPI or a syscall returns CpuIdle); `InStep` is a cpu that write-holds its own cpu lock with its own
//! `KernelCallPerm` in its `LocalContext`. `CpuLockedArray::wlock_own_cpu_enter_step` enters it, clearing IF when the
//! lock is granted, and `CpuLockedArray::exit_step_wunlock_own_cpu` leaves it, setting IF after the release; they are
//! called by `KernelK::wlock_own_cpu` and `KernelK::wunlock_own_cpu`. The only writers are that enter and that exit,
//! `ipi_remote_running_to_idle_raw` (to Idle), `ipi_wake` (to Idle), and the boot trampolines; the trap U steps and the
//! step-boundary havoc account for the trampolines' writes.
//!
//! TCB model of each cpu's interrupt hardware (`CpuIrqState`, field `irq`): the vectors its local APIC holds pending, its
//! interrupt flag, and whether it is halted. The only writers are the primitives that execute `cli` / `sti` (the own-cpu
//! enter and exits), the IPI senders (`ipi_wake`, `ipi_raise_wake`), the trusted halt (`halt_until_interrupt`) and the
//! environment events of `kernel_env_step_spec.rs` (the timer raising its vector, a delivery). Abstracted, as hardware
//! assumptions: the in-service register, priorities and EOI (TPR stays 0 and every handler acknowledges first, so they
//! only order deliveries, and the model lets any pending vector be delivered); the short stretches of the trap layer
//! outside kernel steps where the flag is clear (a delivery the model allows there happens at the next `sti` or `iretq`);
//! the timer's count and period (the timer may raise its vector at any time).
//!
//! NMIs are outside this model. They are not maskable, so one can arrive at any instruction, also inside a kernel step;
//! they are sent only by the remote flushes (`flush_remote_pcid`, `flush_remote_va_range`), whose contracts state their
//! effect within the sender's step, and an NMI that ends a `hlt` is recorded at the cpu's next step entry
//! (`CpuOpArray::enter_step`). This is sound only because the trap layer's NMI handler (`handle_nmi`) serves the flush
//! requests posted to its cpu and returns with `iretq`, and does nothing else: it takes no lock, logs nothing, sends no
//! interrupt, executes no `cli`, `sti` or EOI (so the interrupt flag, the pending vectors and the halt state are as the
//! interrupted code left them), and touches no kernel object and no state of the interrupted code.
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

/// The maskable interrupt vectors of this system: the scheduling tick, the wake-up IPI and the running-to-idle IPI. No
/// device interrupt reaches a cpu (the PIC is masked, the IOAPIC is not programmed, MSIs are blocked by interrupt
/// remapping).
pub ghost enum IrqVector {
    Timer,
    Wake,
    RunningToIdle,
}

/// The interrupt hardware of one cpu: the vectors its local APIC holds pending (at most one instance each), its
/// interrupt flag, and whether it executed `hlt` and waits for an interrupt.
pub ghost struct CpuIrqState {
    pub pending: Set<IrqVector>,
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
    ghost irq: Seq<CpuIrqState>,
}

impl CpuOpArray {
    pub closed spec fn view(&self) -> Seq<CpuOpState> { self.ops }

    /// The store buffer of every cpu: the user stores it has issued and not yet written to memory.
    pub closed spec fn store_buffers(&self) -> Map<CpuId, Set<PendingStore>> { self.store_buffers }

    /// The store buffer of cpu `cpu_id`.
    #[verifier::inline]
    pub open spec fn store_buffer(&self, cpu_id: CpuId) -> Set<PendingStore> { self.store_buffers().spec_index(cpu_id) }

    /// The interrupt hardware of every cpu.
    pub closed spec fn irq(&self) -> Seq<CpuIrqState> { self.irq }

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
            final(self).irq() == old(self).irq().update(cpu_id as int, CpuIrqState { interrupts_on: false, halted: false, ..old(self).irq()[cpu_id as int] }),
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
            final(self).irq() == old(self).irq().update(cpu_id as int, CpuIrqState { interrupts_on: true, ..old(self).irq()[cpu_id as int] }),
    { unimplemented!() }

    /// TCB: cpu `cpu_id` leaves its kernel step in `CpuLockedArray::exit_step_wunlock_own_cpu_interrupts_off` and rests in
    /// the state its scheduling state implies, with its interrupt flag still clear: no `sti` follows the release.
    #[verifier::external_body]
    pub(crate) proof fn exit_step_interrupts_off(tracked &mut self, cpu_id: CpuId, state: CpuState)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, cpu_op_after_step(state)),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).irq() == old(self).irq(),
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
            final(self).irq() == old(self).irq(),
    { unimplemented!() }

    /// TCB: a wake-up IPI sent by `ipi_raise_wake` to cpu `cpu_id`: the wake-up vector joins its pending vectors; called only
    /// there.
    #[verifier::external_body]
    pub(crate) proof fn wake_raised(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view(),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).irq() == old(self).irq().update(cpu_id as int, CpuIrqState { pending: old(self).irq()[cpu_id as int].pending.insert(IrqVector::Wake), ..old(self).irq()[cpu_id as int] }),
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
            final(self).irq() == old(self).irq().update(cpu_id as int, CpuIrqState { pending: old(self).irq()[cpu_id as int].pending.insert(IrqVector::Wake), ..old(self).irq()[cpu_id as int] }),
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
