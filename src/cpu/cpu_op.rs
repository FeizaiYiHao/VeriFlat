//! Per-cpu running state and the per-cpu kernel-call permission.
//!
//! TCB model of `CpuOpState`. `Off` is the hardware Off state: the cpu halts in `wait_until_online`; it is written at the
//! step exit that published Off and left by the wake IPI of `ipi_wake`. `Idle` is the idle loop, which halts with
//! `sti; hlt`; `User` is ring 3; `Trap` is the kernel segment running without the own cpu lock (User to Trap at `syscall`
//! and the interrupt gates, Trap to User at `sysretq`/`iretq`, Trap to Idle when the trap exit diverts after a
//! running-to-idle IPI or a syscall returns CpuIdle); `InStep` is a cpu that write-holds its own cpu lock with its own
//! `KernelCallPerm` in its `LocalContext`. `CpuLockedArray::wlock_own_cpu_enter_step` enters it, and
//! `CpuLockedArray::exit_step_wunlock_own_cpu` and `exit_step_wunlock_own_cpu_for_halt` leave it; they are called by
//! `KernelK::wlock_own_cpu`, `KernelK::wunlock_own_cpu` and `KernelK::wunlock_own_cpu_for_halt`. The only writers are
//! that enter and those exits, `ipi_remote_running_to_idle_raw` (to Idle), `ipi_wake` (to Idle), and the boot
//! trampolines; the trap U steps and the step-boundary havoc account for the trampolines' writes.
//!
//! TCB model of each cpu's interrupt hardware (`CpuInterruptState`, field `interrupts`): the vectors pending for it
//! (accepted by its local APIC, sent and on their way there, or owed by a section that has passed its serialization
//! point and not yet written the ICR), its interrupt flag (RFLAGS.IF), and whether it executed `hlt` and has not resumed;
//! and, beside it, the trap layer's control state `halt_decided`: whether the cpu's last kernel
//! step decided to halt and its `sti; hlt` has not executed yet. The writers are the own-cpu step entry and exits, the IPI
//! senders (`ipi_wake`, `ipi_wake_for_work`), the remote flushes (their NMI ends a halt), the trusted halt
//! (`halt_until_interrupt`) and the environment events of `kernel_env_step_spec.rs` (the timer raising its vector, a
//! delivery, the `sti` before a cpu's first kernel step, the `sti; hlt` of the halt, a halt ended by something outside the
//! model). Abstracted: the local APIC's in-service register, priorities and EOI. The model lets any pending vector be
//! delivered whenever the flag is set; the real deliveries are among those because every source is edge-triggered, the
//! glue keeps TPR at 0, and every handler of a vector that sets an in-service bit signals EOI before anything that may run
//! long or reach the `sti; hlt` of the idle loop, so in-service vectors only order deliveries (TrustedBase §6.7). Also
//! abstracted: the timer's count (the model lets the timer raise its vector at any time; `kernel_k_timer_raised` says when
//! the glue's timer does).
//!
//! NMIs are outside this model. They are not maskable, so one can arrive at any instruction, also inside a kernel step.
//! The remote flushes (`flush_remote_pcid`, `flush_remote_va_range`) send them, and their contracts state their effect
//! within the sender's step, among it that the target is not halted afterwards (a halt that begins after that step and is
//! ended by the same NMI ends as `kernel_k_halt_ended`); the platform may send others (firmware or a hypervisor; the glue
//! masks LINT1), and the end of a halt by one of those is the event `kernel_k_halt_ended`. This is
//! sound only because the trap layer's NMI handler (`handle_nmi`) serves the flush requests posted to its cpu, does nothing
//! for any other NMI, returns with `iretq`, and does nothing else: it takes no lock, logs nothing, sends no interrupt,
//! executes no `cli`, `sti` or EOI (so the interrupt flag and the pending vectors are as the interrupted code left them),
//! and touches no kernel object and no state of the interrupted code but one: when it interrupted ring 0 at the `hlt` of
//! `veriflat_enable_interrupts_and_halt`, which it can only have done between that `sti` and that `hlt` (a processor need
//! not hold NMIs back in the STI shadow) or after an SMI handler restarted that halt, it moves the saved `rip` past the
//! `hlt`, so that `halt_until_interrupt` returns without halting, or after a shorter halt. `kernel_k_sti_hlt_executed`
//! leaves open whether the cpu halts, so the skipped `hlt` is one of its outcomes; the end of the shorter halt is
//! `kernel_k_halt_ended`.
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
/// interrupts (TrustedBase §6.7). A vector that arrives anyway, and the local APIC's spurious vector, change no model state
/// but one: they can end a halt (`kernel_k_halt_ended`). Their handlers (`unexpected_irq`, `spurious_interrupt`) touch
/// nothing else the model sees.
pub ghost enum InterruptVector {
    Timer,
    Wake,
}

/// The interrupt hardware of one cpu: the vectors pending for it, each accepted by its local APIC (in its IRR), sent
/// and on its way there, or owed by a section that has passed its serialization point and not yet written the ICR
/// (the wake-up sends run in the Release phase). One entry per vector: the IRR has one bit per vector, so a vector
/// raised again while accepted merges with it, and once one is delivered one more instance can be accepted while
/// the first is in service, which the model shows as a new raise. Two instances on their way at the same time are
/// one entry too; when the first is delivered before the second is accepted, the second delivery is no
/// `kernel_k_interrupt_delivered` (it changes no model state, or is `kernel_k_halt_ended` when it ends a halt). Its
/// interrupt flag, RFLAGS.IF; and whether it executed `hlt` and has not resumed.
///
/// `interrupt_flag` is the hardware flag before and after every kernel step and every environment event. The instructions
/// that change it are parts of steps and events: the `cli` before the instruction that grants the own-cpu lock and the
/// `sti` after the release that ends a step (each touches only its own cpu, so the step is placed at one instant with it),
/// the `sti` before a cpu's first kernel step (`kernel_k_interrupts_enabled`) and the `sti` of `sti; hlt`
/// (`kernel_k_sti_hlt_executed`). The hardware also clears the flag at every gate and at `syscall`, and the trap layer
/// clears it on its own way out; each such stretch lies inside one event, which begins and ends with the flag set:
/// `kernel_k_trap_enter` (the gate or `syscall` to the trampoline's `sti`), `kernel_k_interrupt_delivered` in ring 0 (the
/// handler, to its `iretq`), `kernel_k_trap_return` and `kernel_k_trap_divert` (the `cli` of `restore_frame` to the
/// return, or to the `sti` on the idle stack); or inside an excursion that writes no model state and is no event: a round
/// of the own-cpu lock that loses (its `cli`, then `sti`), a ring-3 `int3` (its gate to the `iretq` of `restore_frame`), an
/// NMI, a machine check (fatal), and the trap layer's console output, which restores the flag. A cpu that has stopped for
/// good (`exit_qemu`, or a `reset_after=` reset that failed) is outside these statements (TrustedBase §6.2).
pub ghost struct CpuInterruptState {
    pub pending: Set<InterruptVector>,
    pub interrupt_flag: bool,
    pub halted: bool,
}

/// Running state of every cpu, the user stores in its store buffer, its interrupt hardware and the trap layer's halt
/// decision, written only by the TCB primitives of this module and by the hardware primitives that take it (the remote
/// flushes of `cpu_tlb_flush.rs`, the IPI senders, the trusted halt). The unverified boot glue creates it with
/// `Tracked::assume_new()` in two places: once as the argument of `finish_init_from_boot`, whose `requires` the glue
/// guarantees (cpu 0 Idle, every other cpu Off, every store buffer empty, every interrupt flag clear, no cpu halted, no halt
/// decided, cpu 0 present; nothing about pending vectors), and at every call of `halt_until_interrupt`, whose `requires`
/// speak of the kernel's own token at the call (TrustedBase §4, §6.1).
pub tracked struct CpuOpArray {
    ghost ops: Seq<CpuOpState>,
    ghost store_buffers: Map<CpuId, Set<PendingStore>>,
    ghost interrupts: Seq<CpuInterruptState>,
    ghost halt_decided: Seq<bool>,
}

/// Whether a processor with id `cpu_id` exists and was started at boot (the trap layer's `cpu::is_started`, fixed once
/// `start_aps` has returned). An id without one stays Off for good.
// TCB: uninterpreted. The glue sends no IPI to an id without a processor (`veriflat_send_ipi`) and refuses `cpu_online` and
// `cpu_online_child` for one before it calls verified code (`cpu::present_cpus`).
pub uninterp spec fn cpu_present(cpu_id: CpuId) -> bool;

impl CpuOpArray {
    pub closed spec fn view(&self) -> Seq<CpuOpState> { self.ops }

    /// The store buffer of every cpu: the user stores it has issued and not yet written to memory.
    pub closed spec fn store_buffers(&self) -> Map<CpuId, Set<PendingStore>> { self.store_buffers }

    /// The store buffer of cpu `cpu_id`.
    #[verifier::inline]
    pub open spec fn store_buffer(&self, cpu_id: CpuId) -> Set<PendingStore> { self.store_buffers().spec_index(cpu_id) }

    /// The interrupt hardware of every cpu.
    pub closed spec fn interrupts(&self) -> Seq<CpuInterruptState> { self.interrupts }

    /// For each cpu, whether its last kernel step decided to halt and its `sti; hlt` has not executed yet. Control state of
    /// the trap layer, not hardware: the step exit that leaves the interrupt flag clear sets it (`exit_step_for_halt`),
    /// `sti; hlt` clears it (`kernel_k_sti_hlt_executed`, `halt_until_interrupt`), and in between the cpu executes no
    /// instruction that sets its interrupt flag.
    pub closed spec fn halt_decided(&self) -> Seq<bool> { self.halt_decided }

    /// TCB: cpu `cpu_id` enters a kernel step by write-locking its own cpu in `CpuLockedArray::wlock_own_cpu_enter_step`; the
    /// LOCKed instruction that grants the lock drains its store buffer, and the `cli` under the lock guard clears its
    /// interrupt flag. A cpu that executes exists, is not halted and has no halt decided.
    #[verifier::external_body]
    pub(in crate::cpu) proof fn enter_step(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, CpuOpState::InStep),
            final(self).store_buffers() == old(self).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: false, halted: false, ..old(self).interrupts()[cpu_id as int] }),
            final(self).halt_decided() == old(self).halt_decided().update(cpu_id as int, false),
            cpu_present(cpu_id),
    { unimplemented!() }

    /// TCB: cpu `cpu_id` leaves its kernel step in `CpuLockedArray::exit_step_wunlock_own_cpu` and rests in the state its
    /// scheduling state implies; the `sti` after the release sets its interrupt flag.
    #[verifier::external_body]
    pub(in crate::cpu) proof fn exit_step(tracked &mut self, cpu_id: CpuId, state: CpuState)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, cpu_op_after_step(state)),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: true, ..old(self).interrupts()[cpu_id as int] }),
            final(self).halt_decided() == old(self).halt_decided(),
    { unimplemented!() }

    /// TCB: cpu `cpu_id` leaves its kernel step in `CpuLockedArray::exit_step_wunlock_own_cpu_for_halt` and rests in
    /// the state its scheduling state implies, with its interrupt flag still clear (no `sti` follows the release) and its
    /// halt decided: the trap layer's next action is `sti; hlt` (`halt_until_interrupt`).
    #[verifier::external_body]
    pub(in crate::cpu) proof fn exit_step_for_halt(tracked &mut self, cpu_id: CpuId, state: CpuState)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, cpu_op_after_step(state)),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts(),
            final(self).halt_decided() == old(self).halt_decided().update(cpu_id as int, true),
    { unimplemented!() }

    /// TCB: the IPI of `ipi_remote_running_to_idle_raw` moves remote cpu `cpu_id` to its idle loop; called only there. Taking
    /// the interrupt drains its store buffer. The vector it raises is taken before the sender's call returns (the target
    /// runs its victim, so it is neither inside a kernel step nor halted), so the target's interrupt state ends unchanged.
    #[verifier::external_body]
    pub(in crate::cpu) proof fn ipi_running_to_idle(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, CpuOpState::Idle),
            final(self).store_buffers() == old(self).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(self).interrupts() == old(self).interrupts(),
            final(self).halt_decided() == old(self).halt_decided(),
    { unimplemented!() }

    /// TCB: a wake-up IPI sent by `ipi_wake_for_work` to cpu `cpu_id`: the wake-up vector joins its pending vectors if a
    /// processor with that id exists (the glue sends nothing otherwise); called only there.
    #[verifier::external_body]
    pub(in crate::cpu) proof fn ipi_wake_for_work(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).view() == old(self).view(),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == if cpu_present(cpu_id) {
                old(self).interrupts().update(cpu_id as int, CpuInterruptState { pending: old(self).interrupts()[cpu_id as int].pending.insert(InterruptVector::Wake), ..old(self).interrupts()[cpu_id as int] })
            } else { old(self).interrupts() },
            final(self).halt_decided() == old(self).halt_decided(),
    { unimplemented!() }

    /// TCB: the wake-up IPI of `ipi_wake` releases remote cpu `cpu_id`, which exists, from `wait_until_online` into its
    /// idle loop; called only there. The wake-up vector joins the target's pending vectors.
    #[verifier::external_body]
    pub(in crate::cpu) proof fn mark_idle_after_wake(tracked &mut self, cpu_id: CpuId)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_present(cpu_id),
        ensures
            final(self).view() == old(self).view().update(cpu_id as int, CpuOpState::Idle),
            final(self).store_buffers() == old(self).store_buffers(),
            final(self).interrupts() == old(self).interrupts().update(cpu_id as int, CpuInterruptState { pending: old(self).interrupts()[cpu_id as int].pending.insert(InterruptVector::Wake), ..old(self).interrupts()[cpu_id as int] }),
            final(self).halt_decided() == old(self).halt_decided(),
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
