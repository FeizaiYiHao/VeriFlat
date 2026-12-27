//! LAPIC.
//!
//! xAPIC mode uses the vendored xAPIC MMIO driver (`x86_xapic`); x2APIC mode uses the x2APIC MSRs directly. The boot
//! CPU decides the mode for every CPU: x2APIC when the firmware handed it over in x2APIC mode (IA32_APIC_BASE.EXTD set;
//! VeriFlat never leaves x2APIC mode once in it), or when the boot option `x2apic=on` asks for it and CPUID.01H:ECX[21]
//! reports x2APIC; xAPIC otherwise, as before. Every AP then enters the same mode. APIC IDs above 254 are refused:
//! the loader hands the kernel 8-bit IDs and 255 is the xAPIC broadcast ID.

use core::arch::asm;
use core::mem::MaybeUninit;
use core::slice;
use core::sync::atomic::{AtomicBool, Ordering};

use super::x86_xapic::{
    XAPIC, XAPIC_EOI, XAPIC_ISR0, XAPIC_LVT_CMCI, XAPIC_LVT_ERROR, XAPIC_LVT_LINT0, XAPIC_LVT_LINT1, XAPIC_LVT_PMI,
    XAPIC_LVT_THERMAL, XAPIC_LVT_TIMER, XAPIC_SVR, XAPIC_TIMER_DIV_CONF, XAPIC_TIMER_INIT_COUNT, XAPIC_TPR, XAPIC_VERSION,
};
use x86::apic::{ApicControl, ApicId, DeliveryMode, DeliveryStatus, DestinationMode, DestinationShorthand, Icr, Level, TriggerMode};
use x86::msr::{self, rdmsr, wrmsr};

use super::Cycles;
use crate::boot::ap_start::StartTrampoline;
use crate::{boot, cpu};

/// IA32_APIC_BASE.EXTD (x2APIC mode) and .EN (APIC globally enabled).
const APIC_BASE_EXTD: u64 = 1 << 10;
const APIC_BASE_EN: u64 = 1 << 11;
/// x2APIC registers (MSR 0x800 + xAPIC offset / 16).
const X2APIC_MSR_BASE: u32 = 0x800;
const X2APIC_ID: u32 = 0x802;
const X2APIC_EOI: u32 = 0x80b;
const X2APIC_ICR: u32 = 0x830;
const X2APIC_INIT_COUNT: u32 = 0x838;
/// IA32_MCG_CAP; its bit 10 (MCG_CMCI_P) reports CMCI.
const IA32_MCG_CAP: u32 = 0x179;
const MCG_CMCI_P: u64 = 1 << 10;
/// SVR: APIC software enable, spurious vector `SPURIOUS_VECTOR`.
const SVR_VALUE: u32 = 1 << 8 | super::SPURIOUS_VECTOR as u32;
/// The timer vector (`IRQ_OFFSET + IRQ_TIMER`).
const TIMER_VECTOR: u32 = (super::IRQ_OFFSET + super::IRQ_TIMER) as u32;
/// LVT fields: the mask bit, the delivery mode (bits 10:8; 010b is SMI), the timer mode (bits 18:17; 00b is one-shot,
/// 10b TSC-deadline).
const LVT_MASKED: u32 = 1 << 16;
const LVT_DELIVERY_MODE: u32 = 0b111 << 8;
const LVT_DELIVERY_SMI: u32 = 0b010 << 8;
const LVT_TIMER_TSC_DEADLINE: u32 = 0b10 << 17;
/// The vector of the masked error entry: any legal one (16 and up), so that writing the entry cannot itself signal an
/// illegal-vector error (`program`). The entry stays masked, so the vector is never raised; were it, `unexpected_irq`
/// would take it.
const MASKED_ERROR_VECTOR: u32 = 0xfe;
/// Divide configuration 0000b: the APIC timer counts at half its input clock, the reset value `TICK` was chosen with.
const DIVIDE_BY_2: u32 = 0;
/// The largest APIC ID VeriFlat supports.
const MAX_APIC_ID: u32 = 254;

/// Whether every CPU runs its local APIC in x2APIC mode; decided by the boot CPU in `init`.
static X2APIC: AtomicBool = AtomicBool::new(false);

/// Whether the local APICs run in x2APIC mode.
pub fn x2apic_mode() -> bool {
    X2APIC.load(Ordering::Relaxed)
}

/// Returns the 4KiB LAPIC region.
unsafe fn probe_apic() -> &'static mut [u32] {
    let msr27: u32 = msr::rdmsr(msr::APIC_BASE) as u32;
    let lapic = (msr27 & 0xffff_0000) as usize as *mut u32;

    slice::from_raw_parts_mut(lapic, 4096 / 4)
}

/// Whether CPUID.01H:ECX[21] reports x2APIC.
fn cpu_has_x2apic() -> bool {
    core::arch::x86_64::__cpuid(1).ecx & (1 << 21) != 0
}

/// Whether this CPU reports CMCI, and so an LVT CMCI entry: CPUID.01H:EDX[14] reports the machine-check architecture,
/// so IA32_MCG_CAP exists, and its MCG_CMCI_P bit is set (Intel SDM Vol. 3B, "CMCI Local APIC Interface").
fn cpu_has_cmci() -> bool {
    core::arch::x86_64::__cpuid(1).edx & (1 << 14) != 0 && unsafe { rdmsr(IA32_MCG_CAP) } & MCG_CMCI_P != 0
}

/// Whether CPUID.06H:EAX[2] (ARAT) reports that the APIC timer runs at a constant rate in every C-state (Intel SDM 3A
/// §11.5.4).
fn cpu_has_arat() -> bool {
    core::arch::x86_64::__cpuid(0).eax >= 6 && core::arch::x86_64::__cpuid(6).eax & (1 << 2) != 0
}

/// Checks ARAT (`cpu_has_arat`) on this CPU, `cpu_id`: the ticks, which the liveness argument rests on (TrustedBase
/// §6.7, HW6), must go on while a CPU halts, so a timer build stops on a CPU without it. `hlt` asks only for C1, but the
/// processor may enter C1E there, and some processors without ARAT stop the APIC timer in C1E (AMD erratum 400, which
/// Linux works around). A `no-timer` build arms the timer only on CPU 0 and only for `reset_after=`, so it only warns.
/// Every CPU runs the check as it comes up: CPU 0 in `switch_to_x2apic_if_requested`, once the command line is read (so
/// that the RAM log of `ramlog=` is attached and records the panic), every other CPU in `init`.
fn check_arat(cpu_id: usize) {
    if cpu_has_arat() {
        if cpu_id == 0 {
            log::info!("APIC timer runs in every C-state (CPUID.06H:EAX.ARAT)");
        }
    } else if cfg!(feature = "no-timer") {
        let effect = if cpu_id == 0 { ", so a reset_after= reset may come late" } else { "; this build does not arm it" };
        log::warn!("CPU {}: CPUID.06H:EAX.ARAT is clear: the APIC timer may stop while the CPU halts{}", cpu_id, effect);
    } else {
        panic!("CPU {}: CPUID.06H:EAX.ARAT is clear: the APIC timer may stop while the CPU halts, and the scheduling tick must not", cpu_id);
    }
}

/// Initializes this CPU's local APIC in the mode the boot CPU chose. On the boot CPU (CPU 0) it runs before the command
/// line is read, so it only follows the firmware's mode; `switch_to_x2apic_if_requested` applies `x2apic=on` later and
/// checks ARAT. Every other CPU checks ARAT here (`check_arat`).
pub unsafe fn init() {
    let cpu = cpu::get_current();
    let base = rdmsr(msr::IA32_APIC_BASE);
    if cpu.id == 0 {
        if base & APIC_BASE_EXTD != 0 {
            log::info!("local APIC handed over in x2APIC mode: the kernel stays in x2APIC mode");
            X2APIC.store(true, Ordering::Relaxed);
        }
    } else {
        check_arat(cpu.id);
        if !x2apic_mode() {
            assert!(base & APIC_BASE_EXTD == 0, "CPU {} is in x2APIC mode while the boot CPU uses xAPIC mode", cpu.id);
        }
    }
    if x2apic_mode() {
        init_x2apic(cpu.id);
        return;
    }

    let apic_region = probe_apic();
    log::debug!("APIC base: {:?}", apic_region as *mut _ as *mut u8);

    let mut xapic = XAPIC::new(apic_region);
    xapic.attach(super::SPURIOUS_VECTOR);
    program(&mut LapicRegisters::XApic(&mut xapic));

    cpu.xapic.write(xapic);
}

/// One CPU's local APIC registers, each addressed by its xAPIC MMIO offset (`x86_xapic::XAPIC_*`): through the MMIO page
/// in xAPIC mode, as MSR 0x800 + offset / 16 in x2APIC mode.
enum LapicRegisters<'a> {
    XApic(&'a mut XAPIC),
    X2Apic,
}

impl LapicRegisters<'static> {
    /// This CPU's local APIC registers, once `init` has run on it.
    fn current() -> Self {
        if x2apic_mode() { LapicRegisters::X2Apic } else { LapicRegisters::XApic(xapic()) }
    }
}

impl LapicRegisters<'_> {
    unsafe fn read(&self, offset: u32) -> u32 {
        match self {
            LapicRegisters::XApic(xapic) => xapic.read_offset(offset),
            LapicRegisters::X2Apic => rdmsr(X2APIC_MSR_BASE + offset / 16) as u32,
        }
    }

    unsafe fn write(&mut self, offset: u32, value: u32) {
        match self {
            LapicRegisters::XApic(xapic) => xapic.write_offset(offset, value),
            LapicRegisters::X2Apic => wrmsr(X2APIC_MSR_BASE + offset / 16, value as u64),
        }
    }

    /// Masks the LVT entry at `offset`, unless it is masked already or the firmware routed it to SMI. A masked entry is
    /// not rewritten: after INIT every entry of an AP reads masked with vector 0, and writing a vector below 16 with
    /// delivery mode fixed may signal an illegal-vector error whatever the mask bit (Intel SDM 3A §11.5.2).
    unsafe fn mask_unless_smi(&mut self, offset: u32) {
        let lvt = self.read(offset);
        if lvt & LVT_MASKED == 0 && lvt & LVT_DELIVERY_MODE != LVT_DELIVERY_SMI {
            self.write(offset, lvt | LVT_MASKED);
        }
    }
}

/// Puts this CPU's local APIC into the state that the interrupt model of the verified kernel rests on
/// (`src/cpu/cpu_op.rs`, TrustedBase §6.7), whatever reset or the firmware left: an AP comes from INIT, which resets
/// most of it, but CPU 0 is as its firmware handed it over. In order: software-enabled with `SPURIOUS_VECTOR` (first:
/// while the APIC is software-disabled its LVT mask bits cannot be cleared); TPR 0, so that only an in-service vector
/// can hold a pending one back; an EOI for every in-service bit the firmware left (each EOI clears the highest one), so
/// that no stale in-service vector holds pending ones back; the error entry masked, first of the LVT entries and with a
/// legal vector, because writing an LVT entry with a vector below 16 may signal an illegal-vector error, mask bit or not
/// (Intel SDM 3A §11.5.2), and that error must find its own entry masked; the timer stopped: one-shot and masked (a
/// change of timer mode also disarms a TSC deadline, §11.5.4.1), initial count 0, divide by 2; every other local
/// interrupt masked: LINT0 (the PIC's ExtINT arrives there), LINT1 (platform NMIs: the kernel's own NMIs are IPIs,
/// which no LVT entry masks, and the NMI handler does nothing for any other), and the performance-counter, thermal and
/// CMCI entries as far as the version register's Max LVT Entry says they exist (CMCI also only where `cpu_has_cmci`),
/// except an entry the firmware routed to SMI (delivery mode 010b, e.g. thermal events), which stays: an SMI is no
/// interrupt of this kernel (TrustedBase §6.7); last the timer unmasked with `TIMER_VECTOR`, one-shot, still stopped,
/// except in a `no-timer` build, where it stays masked (`arm_tsc_deadline` unmasks it for `reset_after=`). Nothing can
/// clear a vector the firmware left pending in the IRR: it is delivered once interrupts are on, at `TIMER_VECTOR` as a
/// timer raise, at the wake-up, running-to-idle or spurious vector to that handler, which only acknowledges it (no
/// request is posted), at any other vector from 32 to `unexpected_irq`.
unsafe fn program(regs: &mut LapicRegisters) {
    regs.write(XAPIC_SVR, SVR_VALUE);
    regs.write(XAPIC_TPR, 0);
    for _ in 0..256 {
        if (0..8).all(|i| regs.read(XAPIC_ISR0 + i * 0x10) == 0) {
            break;
        }
        regs.write(XAPIC_EOI, 0);
    }
    let max_lvt = regs.read(XAPIC_VERSION) >> 16 & 0xff;
    if max_lvt >= 3 {
        regs.write(XAPIC_LVT_ERROR, LVT_MASKED | MASKED_ERROR_VECTOR);
    }
    regs.write(XAPIC_LVT_TIMER, LVT_MASKED | TIMER_VECTOR);
    regs.write(XAPIC_TIMER_INIT_COUNT, 0);
    regs.write(XAPIC_TIMER_DIV_CONF, DIVIDE_BY_2);
    regs.mask_unless_smi(XAPIC_LVT_LINT0);
    regs.mask_unless_smi(XAPIC_LVT_LINT1);
    if max_lvt >= 4 {
        regs.mask_unless_smi(XAPIC_LVT_PMI);
    }
    if max_lvt >= 5 {
        regs.mask_unless_smi(XAPIC_LVT_THERMAL);
    }
    if max_lvt >= 6 && cpu_has_cmci() {
        regs.mask_unless_smi(XAPIC_LVT_CMCI);
    }
    if !cfg!(feature = "no-timer") {
        regs.write(XAPIC_LVT_TIMER, TIMER_VECTOR);
    }
}

/// Boot option `x2apic=on`, on the boot CPU after the command line is read and before any AP starts: switches its
/// local APIC from xAPIC to x2APIC mode when CPUID reports x2APIC (xAPIC to x2APIC is a legal direct transition), so
/// that every AP follows. Logs the mode the kernel runs in. Then checks ARAT on the boot CPU (`check_arat`; every AP
/// checks it in `init`).
pub unsafe fn switch_to_x2apic_if_requested() {
    if !x2apic_mode() && boot::get_command_line().x2apic_on {
        if cpu_has_x2apic() {
            X2APIC.store(true, Ordering::Relaxed);
            init_x2apic(0);
            log::info!("x2apic=on: switched the local APIC from xAPIC to x2APIC mode");
        } else {
            log::warn!("x2apic=on ignored: CPUID.01H:ECX[21] reports no x2APIC");
        }
    }
    log::info!("local APIC mode: {}, boot CPU APIC ID {}", if x2apic_mode() { "x2APIC" } else { "xAPIC" }, current_apic_id());
    check_arat(0);
}

/// Enters x2APIC mode on this CPU if it is not in it already and programs its local APIC as the xAPIC path does
/// (`program`): the timer stays stopped.
unsafe fn init_x2apic(cpu_id: usize) {
    let base = rdmsr(msr::IA32_APIC_BASE);
    if base & APIC_BASE_EXTD == 0 {
        // Disabled -> xAPIC -> x2APIC; both bits together are also legal from the disabled state.
        wrmsr(msr::IA32_APIC_BASE, base | APIC_BASE_EN);
        wrmsr(msr::IA32_APIC_BASE, base | APIC_BASE_EN | APIC_BASE_EXTD);
    }
    let id = rdmsr(X2APIC_ID) as u32;
    assert!(id <= MAX_APIC_ID, "CPU {}: x2APIC ID {} is above {}, which VeriFlat does not support", cpu_id, id, MAX_APIC_ID);
    program(&mut LapicRegisters::X2Apic);
}

/// This CPU's xAPIC.
fn xapic() -> &'static mut XAPIC {
    unsafe { (&mut *crate::cpu::get_current_cpu_field_ptr!(xapic, MaybeUninit<XAPIC>)).assume_init_mut() }
}

/// Arms the one-shot timer interrupt.
pub fn set_timer(cycles: Cycles) {
    // FIXME: Truncated
    if x2apic_mode() {
        unsafe { wrmsr(X2APIC_INIT_COUNT, cycles.0 as u32 as u64) };
    } else {
        xapic().tsc_set_oneshot(cycles.0 as u32);
    }
}

/// Arms one timer interrupt at TSC value `deadline` by switching this CPU's timer LVT to TSC-deadline mode, unmasked
/// with `TIMER_VECTOR` (`program` leaves it masked in this build), for feature `no-timer` builds booted with
/// `reset_after=`: nothing else arms the timer there, so without it a hung run would never reset itself. Returns false
/// when CPUID.01H:ECX[24] reports no TSC-deadline mode.
pub fn arm_tsc_deadline(deadline: u64) -> bool {
    if unsafe { core::arch::x86_64::__cpuid(1) }.ecx & (1 << 24) == 0 {
        return false;
    }
    unsafe { LapicRegisters::current().write(XAPIC_LVT_TIMER, LVT_TIMER_TSC_DEADLINE | TIMER_VECTOR) };
    // SDM 11.5.4.1: a fence orders the LVT write before the IA32_TSC_DEADLINE write.
    unsafe {
        core::arch::x86_64::_mm_mfence();
        wrmsr(msr::IA32_TSC_DEADLINE, deadline);
    }
    true
}

/// Cancels a pending one-shot timer.
pub fn disarm_timer() {
    if x2apic_mode() {
        unsafe { wrmsr(X2APIC_INIT_COUNT, 0) };
    } else {
        xapic().tsc_set_oneshot(0);
    }
}

/// Whether `vector` is in service on this CPU: its bit of the in-service register is set.
pub fn in_service(vector: u8) -> bool {
    let word = unsafe { LapicRegisters::current().read(XAPIC_ISR0 + (vector as u32 / 32) * 0x10) };
    word & (1 << (vector % 32)) != 0
}

/// Acknowledges an interrupt.
pub fn end_of_interrupt() {
    if x2apic_mode() {
        unsafe { wrmsr(X2APIC_EOI, 0) };
    } else {
        xapic().eoi();
    }
}

/// This CPU's local APIC ID.
pub fn current_apic_id() -> u32 {
    if x2apic_mode() {
        unsafe { rdmsr(X2APIC_ID) as u32 }
    } else {
        xapic().id() >> 24
    }
}

/// Writes an x2APIC ICR: one WRMSR with the destination in bits 63:32. WRMSR to the x2APIC ICR is not serializing,
/// so a full fence first makes this CPU's earlier stores visible before the target can take the interrupt.
unsafe fn x2apic_icr(apic_id: u32, low: u32) {
    asm!("mfence", "lfence", options(nostack, preserves_flags));
    wrmsr(X2APIC_ICR, (apic_id as u64) << 32 | low as u64);
}

fn icr(apic_id: u32, vector: u8, mode: DeliveryMode, level: Level, trigger: TriggerMode) -> Icr {
    Icr::for_xapic(
        vector,
        ApicId::XApic(apic_id as u8),
        DestinationShorthand::NoShorthand,
        mode,
        DestinationMode::Physical,
        DeliveryStatus::Idle,
        level,
        trigger,
    )
}

fn send(apic_id: u32, vector: u8, mode: DeliveryMode) {
    let icr = icr(apic_id, vector, mode, Level::Assert, TriggerMode::Edge);
    if x2apic_mode() {
        unsafe { x2apic_icr(apic_id, icr.lower()) };
    } else {
        unsafe { xapic().send_ipi(icr) };
    }
}

/// Sends a fixed-vector IPI.
pub fn send_ipi(apic_id: u32, vector: u8) {
    send(apic_id, vector, DeliveryMode::Fixed);
}

/// Sends an NMI.
pub fn send_nmi(apic_id: u32) {
    send(apic_id, 0, DeliveryMode::NMI);
}

/// Busy-waits for about `cycles` TSC cycles.
fn delay(cycles: u64) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while unsafe { core::arch::x86_64::_rdtsc() } - start < cycles {
        core::hint::spin_loop();
    }
}

/// Boots an application processor: it enters `code(arg)` on `stack` with the kernel page table.
pub unsafe fn boot_ap(apic_id: u32, arg: u64, stack: u64, code: u64) {
    let boot_info = boot::get_boot_info();
    let start_page = StartTrampoline::new(0x7000)
        .unwrap()
        .with_code(code)
        .with_cr3(boot_info.pml4 as u64)
        .with_stack(stack)
        .with_arg(arg)
        .start_page();

    // INIT, then two STARTUPs (Intel SDM 8.4.4.1).
    if x2apic_mode() {
        x2apic_icr(apic_id, icr(apic_id, 0, DeliveryMode::Init, Level::Assert, TriggerMode::Level).lower());
        delay(20_000_000);
        let startup = icr(apic_id, start_page, DeliveryMode::StartUp, Level::Assert, TriggerMode::Edge).lower();
        x2apic_icr(apic_id, startup);
        delay(1_000_000);
        x2apic_icr(apic_id, startup);
        return;
    }
    let apic = ApicId::XApic(apic_id as u8);
    xapic().ipi_init(apic);
    delay(20_000_000);
    xapic().ipi_startup(apic, start_page);
    delay(1_000_000);
    xapic().ipi_startup(apic, start_page);
}
