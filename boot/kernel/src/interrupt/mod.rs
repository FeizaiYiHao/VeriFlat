//! Interrupt handling.

// Copyright 2021 Zhaofeng Li
// Copyright 2017 Philipp Oppermann
//
// Licensed under the MIT license <http://opensource.org/licenses/MIT>.
// See THIRD-PARTY-NOTICES.md.

mod exception;
mod idt;
mod ioapic;
mod lapic;
mod mps;
pub mod x86_xapic;

use core::arch::{asm, naked_asm};
use core::convert::{Into, TryFrom};
use core::mem::offset_of;

use x86::io::outb;
use x86::Ring;

pub use exception::Exception;
use exception::EXCEPTION_MAX;
use idt::Idt;
#[allow(unused_imports)]
pub use lapic::{arm_tsc_deadline, boot_ap, current_apic_id, disarm_timer, end_of_interrupt, send_ipi, send_nmi, set_timer, switch_to_x2apic_if_requested, x2apic_mode};
use veriflat_monolith::Registers;

/// The IRQ offset.
pub const IRQ_OFFSET: usize = 32;

pub const IRQ_TIMER: usize = 0;

/// The wake-up IPI of `veriflat_send_ipi`.
pub const IRQ_WAKE: usize = 32;
pub const VECTOR_WAKE: u8 = (IRQ_OFFSET + IRQ_WAKE) as u8;

/// The maskable running-to-idle IPI of `veriflat_ipi_running_to_idle`.
pub const IRQ_RUNNING_TO_IDLE: usize = 33;
pub const VECTOR_RUNNING_TO_IDLE: u8 = (IRQ_OFFSET + IRQ_RUNNING_TO_IDLE) as u8;

/// The local APIC's spurious-interrupt vector (its SVR, `lapic`): the highest vector, used by nothing else, with bits 3:0
/// all set as P6-family APICs require.
pub const SPURIOUS_VECTOR: u8 = 0xff;

/// The vector bases the boot gives the two 8259 PICs before it masks them (`init`): unused vectors above the IPIs and
/// below `SPURIOUS_VECTOR`, so that an interrupt of the masked PIC would reach `unexpected_irq` instead of an exception gate.
const PIC1_VECTOR_BASE: u8 = 0xe0;
const PIC2_VECTOR_BASE: u8 = 0xe8;

pub const IST_EXCEPTION: usize = 1;
pub const IST_IRQ: usize = 2;

/// NMIs can arrive anywhere, including in `sys_entry` before it switches stacks and in
/// `restore_frame` after it loads the user `rsp` for `sysretq`, so they get their own IST stack.
/// Every exception entry defaults to `IST_EXCEPTION` (`Entry::missing_exception`), which also
/// covers machine checks there. IRQs use no IST: from user mode the CPU pushes their frame at
/// TSS.rsp0, the frame top of the running thread, so the trampoline completes the frame in that
/// thread's own slot like `sys_entry` and then switches to the kernel stack; in the kernel they arrive
/// only where interrupts are on and push their frame on the current stack. Interrupts are off inside a
/// kernel step; from a gate until the trampoline or the handler turns them on, which for a kernel frame
/// is its `iretq`; from the `cli` of `restore_frame` or `resume_current_frame` to the return to ring 3,
/// or to the `sti` of its diversion to the idle loop; in a console write; from a step that left them
/// off for the halt to its `sti; hlt`; and on each CPU before its first `sti` at boot. Their handler
/// keeps interrupts off for a kernel frame, so IRQs nest at most one deep.
pub const IST_NMI: usize = IST_IRQ;

/// The global IDT.
static mut GLOBAL_IDT: Idt = Idt::new();

/// CR4.MCE: machine-check exceptions enabled.
const CR4_MCE: u64 = 1 << 6;

const PIC1_COMMAND: u16 = 0x20;
const PIC1_DATA: u16 = 0x21;
const PIC2_COMMAND: u16 = 0xa0;
const PIC2_DATA: u16 = 0xa1;

/// An amount of cycles.
#[derive(Debug)]
#[repr(transparent)]
pub struct Cycles(pub usize);

#[repr(C)]
pub struct TrampolineMarker(());

/// Builds a naked trampoline that saves the interrupted registers as a `Registers` frame, calls
/// `handler(&mut frame)`, restores the frame, and returns with `iretq`. `prologue` runs first,
/// with `rsp` at the CPU-pushed part of the frame; `built` runs once the frame is complete, before
/// the handler, and `epilogue` after the handler, both with `rsp` at the frame; `operands` are extra
/// `naked_asm!` operands for all three.
macro_rules! trampoline {
    ($handler:path, [$($prologue:literal),* $(,)?], [$($built:literal),* $(,)?], [$($epilogue:literal),* $(,)?] $(, $($operands:tt)+)?) => {{
        let _: unsafe extern "C" fn(&mut Registers) = $handler;

        /// Interrupt trampoline
        #[unsafe(naked)]
        unsafe extern "C" fn trampoline(_: TrampolineMarker) {
            naked_asm!(
                $($prologue,)*
                "push rax",
                "push rdi",
                "push rsi",
                "push rdx",
                "push rcx",
                "push r8",
                "push r9",
                "push r10",
                "push r11",
                "push rbx",
                "push rbp",
                "push r12",
                "push r13",
                "push r14",
                "push r15",
                $($built,)*

                // fn handler(registers: &mut Registers); 21 qwords keep rsp 8 off alignment
                "mov rdi, rsp",
                "sub rsp, 8",
                "call {handler}",
                "add rsp, 8",
                $($epilogue,)*

                "pop r15",
                "pop r14",
                "pop r13",
                "pop r12",
                "pop rbp",
                "pop rbx",
                "pop r11",
                "pop r10",
                "pop r9",
                "pop r8",
                "pop rcx",
                "pop rdx",
                "pop rsi",
                "pop rdi",
                "pop rax",
                "add rsp, 8", // error_code
                "iretq",

                handler = sym $handler,
                $($($operands)+)?
            );
        }

        trampoline
    }}
}

/// Builds the naked trampoline of an IRQ vector (no CPU error code, no IST). From ring 3 the CPU
/// pushed the interrupt frame at TSS.rsp0, the frame top of the running thread, so the pushes complete
/// the frame in that thread's own slot; the trampoline then continues on the kernel stack with
/// interrupts on (Trap) and leaves through `resume_current_frame`, which restores the frame of the
/// thread the CPU then runs (the handler may switch threads). From the kernel it saves the frame on
/// the current stack, keeps interrupts off, and returns with `iretq`.
macro_rules! wrap_irq {
    ($handler:path) => {{
        let _: unsafe extern "C" fn(&mut Registers) = $handler;

        /// IRQ trampoline
        #[unsafe(naked)]
        unsafe extern "C" fn trampoline(_: TrampolineMarker) {
            naked_asm!(
                // Here rsp is at [rip][cs][rflags][rsp][ss]; push 0 as the error code first
                "cld",
                "push 0",
                "test byte ptr [rsp + 16], 3",
                "jz 1f",
                "swapgs",
                "1:",
                "push rax",
                "push rdi",
                "push rsi",
                "push rdx",
                "push rcx",
                "push r8",
                "push r9",
                "push r10",
                "push r11",
                "push rbx",
                "push rbp",
                "push r12",
                "push r13",
                "push r14",
                "push r15",

                // fn handler(registers: &mut Registers)
                "mov rdi, rsp",
                "test byte ptr [rsp + {frame_cs}], 3",
                "jz 4f",
                // From ring 3: the frame is the thread's slot; nothing more may be pushed there.
                "mov rsp, gs:{kernel_sp}",
                "sti",
                "call {handler}",
                "jmp {resume}",

                // From the kernel: 21 qwords keep rsp 8 off alignment
                "4:",
                "sub rsp, 8",
                "call {handler}",
                "add rsp, 8",
                "pop r15",
                "pop r14",
                "pop r13",
                "pop r12",
                "pop rbp",
                "pop rbx",
                "pop r11",
                "pop r10",
                "pop r9",
                "pop r8",
                "pop rcx",
                "pop rdx",
                "pop rsi",
                "pop rdi",
                "pop rax",
                "add rsp, 8", // error_code
                "iretq",

                handler = sym $handler,
                frame_cs = const offset_of!(Registers, cs),
                kernel_sp = const offset_of!(crate::cpu::Cpu, kernel_sp),
                resume = sym crate::syscalls::resume_current_frame,
            );
        }

        trampoline
    }}
}

/// Wraps a `Registers` handler for an exception vector whose frame carries a CPU error code. Exceptions run on the IST stack
/// `IST_EXCEPTION`, so their frame never lies in a thread slot. A frame from ring 3 (`cs` at `[rsp + 16]` has RPL 3) needs `swapgs` on
/// the way in and keeps interrupts off in the handler: a handler that ends the thread or forwards a page fault moves the frame into the
/// running thread's slot first (`syscalls::exit_faulting_thread`, `syscalls::forward_page_fault`), which turns them on once on the kernel
/// stack, as `sys_entry` does; a handler that returns leaves through `restore_frame`, the only exit to ring 3 (a running-to-idle IPI
/// relies on it). A frame from the kernel already has the kernel GS base and keeps interrupts off, so its handler runs uninterrupted
/// and returns with `iretq`.
macro_rules! wrap_interrupt_with_error_code {
    ($handler:path) => {
        // Here rsp is at [error_code][rip][cs][rflags][rsp][ss]
        trampoline!($handler, ["cld", "test byte ptr [rsp + 16], 3", "jz 1f", "swapgs", "1:"], [],
            ["test byte ptr [rsp + {frame_cs}], 3", "jnz {restore}"],
            frame_cs = const offset_of!(Registers, cs), restore = sym crate::syscalls::restore_frame)
    };
}

/// Wraps a `Registers` handler for an exception vector without a CPU error code; as `wrap_interrupt_with_error_code` otherwise.
macro_rules! wrap_interrupt {
    ($handler:path) => {
        // Here rsp is at [rip][cs][rflags][rsp][ss]; push 0 as the error code first
        trampoline!($handler, ["cld", "push 0", "test byte ptr [rsp + 16], 3", "jz 1f", "swapgs", "1:"], [],
            ["test byte ptr [rsp + {frame_cs}], 3", "jnz {restore}"],
            frame_cs = const offset_of!(Registers, cs), restore = sym crate::syscalls::restore_frame)
    };
}

/// Wraps the NMI handler. An NMI can land between a `swapgs` and the ring crossing it belongs to,
/// where the frame's `cs` says nothing about which GS base is loaded, so the NMI path never touches
/// `gs` at all and the handler uses `cpu_id_without_gs`. It returns with `iretq` to the interrupted
/// frame.
macro_rules! wrap_nmi {
    ($handler:path) => {
        trampoline!($handler, ["cld", "push 0"], [], [])
    };
}

/// A handler function wrapped by the interrupt trampoline.
pub type TrampolineHandlerFunc = unsafe extern "C" fn(TrampolineMarker);

/// Logs a fatal exception and exits QEMU with status 3.
fn fatal_exception(name: &str, regs: &Registers) -> ! {
    let cr2: u64;
    unsafe { asm!("mov {}, cr2", out(reg) cr2) };
    log::error!(
        "CPU {}: {} (error code {:#x}, cr2 {:#x}) at rip {:#x} cs {:#x} rsp {:#x}: {:#x?}",
        crate::cpu::cpu_id_without_gs(),
        name,
        regs.error_code,
        cr2,
        regs.rip,
        regs.cs,
        regs.rsp,
        regs,
    );
    unsafe { crate::boot::exit_qemu(ns16550a::ramlog::REASON_FATAL_EXCEPTION, 3) }
}

/// A fault in ring 3 ends only the faulting thread, as if it had called `thread_exit`
/// (`syscalls::exit_faulting_thread`); a fault in the kernel is fatal.
fn user_or_fatal_exception(name: &str, regs: &Registers) -> ! {
    if regs.cs & 3 == 3 {
        crate::syscalls::exit_faulting_thread(name, regs)
    }
    fatal_exception(name, regs)
}

macro_rules! exception_handlers {
    ($action:ident: $($name:ident => $msg:expr),* $(,)?) => {
        $(
            unsafe extern "C" fn $name(regs: &mut Registers) {
                $action($msg, regs)
            }
        )*
    };
}

exception_handlers! {
    user_or_fatal_exception:
    divide_by_zero => "Divide Error",
    debug => "Debug",
    overflow => "Overflow",
    bound_range_exceeded => "Bound Range Exceeded",
    invalid_opcode => "Invalid Opcode",
    device_not_available => "Device Not Available",
    invalid_tss => "Invalid TSS",
    segment_not_present => "Segment Not Present",
    stack_segment_fault => "Stack Segment Fault",
    general_protection_fault => "General Protection Fault",
    x87_floating_point => "x87 Floating-Point",
    alignment_check => "Alignment Check",
    simd_floating_point => "SIMD Floating-Point",
    virtualization => "Virtualization",
    security_exception => "Security",
}

// Fatal in every mode.
exception_handlers! {
    fatal_exception:
    double_fault => "Double Fault",
    machine_check => "Machine Check",
}

/// Breakpoint handler: logs the frame and returns. Ring 3 may raise `#BP` with `int3`, so the handler checks that its frame lies on the
/// exception IST stack: at `TSS.rsp0` it would run in the running thread's page, right above the thread's FP save area.
unsafe extern "C" fn breakpoint(regs: &mut Registers) {
    let stack = &raw const crate::cpu::get_current().ist[IST_EXCEPTION - 1];
    let frame = (&raw const *regs) as usize;
    assert!((stack as usize..stack as usize + size_of::<crate::cpu::IstStack>()).contains(&frame), "#BP frame {:#x} outside the exception stack", frame);
    log::warn!("CPU {}: Breakpoint: {:#x?}", crate::cpu::get_cpu_id(), regs);
}

/// Page fault: a fault in ring 3 is forwarded to the verified kernel with its error code, address and instruction
/// (`syscalls::forward_page_fault`); a fault of the user-memory copy resumes at the copy's exit; any other is fatal. Interrupts are
/// off (`wrap_interrupt_with_error_code`), so CR2 still holds this fault's address.
unsafe extern "C" fn page_fault(regs: &mut Registers) {
    let cr2: u64;
    unsafe { asm!("mov {}, cr2", out(reg) cr2, options(nomem, nostack, preserves_flags)) };
    if regs.cs & 3 == 3 {
        crate::syscalls::forward_page_fault(cr2, regs)
    }
    match crate::syscalls::user_copy_fixup(regs) {
        Some(rip) => regs.rip = rip,
        None => fatal_exception("Page Fault", regs),
    }
}

/// NMI: remote TLB flush requests, and the skip of an interrupted `hlt` of `veriflat_enable_interrupts_and_halt`
/// (`platform::handle_nmi`).
unsafe extern "C" fn non_maskable_interrupt(regs: &mut Registers) {
    crate::platform::handle_nmi(regs);
}

/// Running-to-idle IPI handler.
unsafe extern "C" fn running_to_idle(regs: &mut Registers) {
    crate::platform::handle_running_to_idle_ipi(regs);
}

/// Timer handler.
unsafe extern "C" fn timer(regs: &mut Registers) {
    crate::syscalls::timer_interrupt(regs);
}

/// Wake-up IPI handler.
unsafe extern "C" fn wake(regs: &mut Registers) {
    crate::syscalls::wake_interrupt(regs);
}

/// Any other vector from 32 up. None is programmed (`lapic::program` masks every other local interrupt, `init` masks the
/// PIC, the I/O APIC is never programmed, interrupt remapping blocks every MSI); one that arrives anyway is acknowledged
/// first, as every handler of a vector that sets an in-service bit does, and then logged.
unsafe extern "C" fn unexpected_irq(_regs: &mut Registers) {
    end_of_interrupt();
    log::warn!("CPU {}: unexpected IRQ", crate::cpu::get_cpu_id());
}

/// The spurious-interrupt vector (`SPURIOUS_VECTOR`): the local APIC dispenses it instead of an interrupt that was masked
/// between its request and its acknowledgement (Intel SDM 3A §11.9). That sets no in-service bit, so the handler does
/// not acknowledge it (an EOI would end some other vector's service). Only an interrupt really sent with vector 0xff,
/// which nothing is programmed to send, sets that bit; the handler acknowledges such a one, which would otherwise stay
/// in service and, in the highest priority class, hold every other vector back on this CPU for good.
unsafe extern "C" fn spurious_interrupt(_regs: &mut Registers) {
    if lapic::in_service(SPURIOUS_VECTOR) {
        end_of_interrupt();
    }
}

/// An interrupt.
#[derive(Copy, Clone, Debug)]
#[allow(dead_code)]
pub enum Interrupt {
    /// An exception.
    Exception(Exception),

    /// An IRQ.
    Irq(usize),
}

impl From<Interrupt> for usize {
    fn from(interrupt: Interrupt) -> usize {
        match interrupt {
            Interrupt::Exception(ex) => ex.into(),
            Interrupt::Irq(num) => IRQ_OFFSET + num,
        }
    }
}

impl TryFrom<usize> for Interrupt {
    type Error = &'static str;

    fn try_from(num: usize) -> Result<Self, Self::Error> {
        match num {
            0..=EXCEPTION_MAX => TryFrom::try_from(num).map(Self::Exception),
            IRQ_OFFSET..=255 => Ok(Self::Irq(num)),
            _ => Err("Invalid interrupt line"),
        }
    }
}

/// Initializes global interrupt controllers.
///
/// This should be called only once.
pub unsafe fn init() {
    // Disable the 8259 PICs: initialize them with vector bases outside the exception range (ICW1 edge-triggered, cascade,
    // ICW4 needed; ICW2 the base; ICW3 slave on IRQ 2; ICW4 8086 mode), then mask every input. Port 0x80 writes give each
    // PIC time between the initialization words. ICW1 clears the mask register, so the inputs are open until the last two
    // writes; that does no harm: interrupts are off on this CPU until its first `sti` (`syscalls::enter_first_thread`), and
    // `lapic::program`, before then, masks LINT0, the only way of the master PIC's output to a CPU (ExtINT).
    for (port, value) in [
        (PIC1_COMMAND, 0x11),
        (PIC2_COMMAND, 0x11),
        (PIC1_DATA, PIC1_VECTOR_BASE),
        (PIC2_DATA, PIC2_VECTOR_BASE),
        (PIC1_DATA, 4),
        (PIC2_DATA, 2),
        (PIC1_DATA, 1),
        (PIC2_DATA, 1),
    ] {
        outb(port, value);
        outb(0x80, 0);
    }
    outb(PIC1_DATA, 0xff);
    outb(PIC2_DATA, 0xff);

    let idt = &mut *(&raw mut GLOBAL_IDT);
    idt.divide_by_zero.set_handler_fn(wrap_interrupt!(divide_by_zero));
    idt.debug.set_handler_fn(wrap_interrupt!(debug));
    idt.non_maskable_interrupt.set_handler_fn(wrap_nmi!(non_maskable_interrupt));
    idt.non_maskable_interrupt.set_ist(IST_NMI as u8);
    idt.breakpoint.set_handler_fn(wrap_interrupt!(breakpoint));
    idt.breakpoint.attributes.set_privilege_level(Ring::Ring3);
    idt.overflow.set_handler_fn(wrap_interrupt!(overflow));
    idt.bound_range_exceeded.set_handler_fn(wrap_interrupt!(bound_range_exceeded));
    idt.invalid_opcode.set_handler_fn(wrap_interrupt!(invalid_opcode));
    idt.device_not_available.set_handler_fn(wrap_interrupt!(device_not_available));
    idt.double_fault.set_handler_fn(wrap_interrupt_with_error_code!(double_fault));
    idt.invalid_tss.set_handler_fn(wrap_interrupt_with_error_code!(invalid_tss));
    idt.segment_not_present.set_handler_fn(wrap_interrupt_with_error_code!(segment_not_present));
    idt.stack_segment_fault.set_handler_fn(wrap_interrupt_with_error_code!(stack_segment_fault));
    idt.general_protection_fault.set_handler_fn(wrap_interrupt_with_error_code!(general_protection_fault));
    idt.page_fault.set_handler_fn(wrap_interrupt_with_error_code!(page_fault));
    idt.x87_floating_point.set_handler_fn(wrap_interrupt!(x87_floating_point));
    idt.alignment_check.set_handler_fn(wrap_interrupt_with_error_code!(alignment_check));
    idt.machine_check.set_handler_fn(wrap_interrupt!(machine_check));
    idt.simd_floating_point.set_handler_fn(wrap_interrupt!(simd_floating_point));
    idt.virtualization.set_handler_fn(wrap_interrupt!(virtualization));
    idt.security_exception.set_handler_fn(wrap_interrupt_with_error_code!(security_exception));

    for irq in 0..idt.interrupts.len() {
        idt.interrupts[irq].set_handler_fn(wrap_irq!(unexpected_irq));
        idt.interrupts[irq].set_ist(0);
    }
    idt.interrupts[IRQ_TIMER].set_handler_fn(wrap_irq!(timer));
    idt.interrupts[IRQ_WAKE].set_handler_fn(wrap_irq!(wake));
    idt.interrupts[IRQ_RUNNING_TO_IDLE].set_handler_fn(wrap_irq!(running_to_idle));
    idt.interrupts[SPURIOUS_VECTOR as usize - IRQ_OFFSET].set_handler_fn(wrap_irq!(spurious_interrupt));
}

/// Initializes per-CPU interrupt controllers.
///
/// This should be called only once per CPU.
pub unsafe fn init_cpu() {
    lapic::init();

    (*(&raw const GLOBAL_IDT)).load();

    // CR4.MCE, once the IDT is loaded: a machine check reaches the fatal `machine_check` handler, which logs it and stops,
    // instead of shutting the processor down without a trace. Either way it is fatal (TrustedBase §6.7).
    asm!("mov {t}, cr4", "or {t}, {mce}", "mov cr4, {t}", t = out(reg) _, mce = const CR4_MCE, options(nostack));
}
