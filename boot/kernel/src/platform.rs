//! Platform hooks the verified kernel declares as `extern "C"` (the IOTLB hook is in `iommu`).

use core::arch::{asm, naked_asm};
use core::sync::atomic::{AtomicUsize, Ordering};

use veriflat_monolith::Registers;

use crate::cpu::{self, MAX_CPUS};
use crate::interrupt;

/// Toggling CR4.PGE invalidates every TLB entry of every PCID, global ones included.
const CR4_PGE: u64 = 1 << 7;

/// `INVPCID` type 0: invalidate the translations of one linear address of one PCID, every TLB entry of a large page
/// that contains it, and the paging-structure-cache entries used to translate it; others of that PCID may stay.
const INVPCID_INDIVIDUAL_ADDRESS: u64 = 0;

/// `INVPCID` type 1: invalidate every non-global translation of one PCID.
const INVPCID_SINGLE_CONTEXT: u64 = 1;

/// Flush request word bit 63: a per-address request; otherwise the word is `pcid + 1` for a whole-PCID request.
const FLUSH_VA_RANGE: usize = 1 << 63;
/// Per-address request bit 62: the addresses are 2M apart, else 4K apart.
const FLUSH_VA_STRIDE_2M: usize = 1 << 62;
/// Per-address request bits 48-61: the number of addresses.
const FLUSH_VA_COUNT_SHIFT: u32 = 48;
const FLUSH_VA_COUNT_MASK: usize = 0x3fff;
/// Per-address request bits 12-47: the first address; bits 0-11: the PCID.
const FLUSH_VA_ADDR_MASK: usize = 0x0000_ffff_ffff_f000;
const FLUSH_VA_PCID_MASK: usize = 0xfff;

/// An `AtomicUsize` alone in its 64-byte cache line: arrays of them start on a line boundary and give every
/// element its own line, so CPUs writing different slots or counters never share a line.
#[repr(align(64))]
pub struct LineWord(AtomicUsize);

const _: () = assert!(core::mem::size_of::<LineWord>() == 64);

impl LineWord {
    const fn new() -> Self {
        Self(AtomicUsize::new(0))
    }
}

impl core::ops::Deref for LineWord {
    type Target = AtomicUsize;

    fn deref(&self) -> &AtomicUsize {
        &self.0
    }
}

/// `FLUSH_REQUESTS[target][sender]` is nonzero while `sender` waits for `target` to serve its request: `pcid + 1`
/// to flush `pcid`, or a per-address request word (bit 63 set; bit 62 the 2M stride; bits 48-61 the count; bits 12-47
/// the first address; bits 0-11 the PCID). One slot per sender needs no lock, and an NMI handler that scans every slot
/// also serves an NMI that arrived while another one was pending.
static FLUSH_REQUESTS: [[LineWord; MAX_CPUS]; MAX_CPUS] = [const { [const { LineWord::new() }; MAX_CPUS] }; MAX_CPUS];

/// `RUNNING_TO_IDLE_REQUESTS[target]` is the default `cr3` while the caller of
/// `veriflat_ipi_running_to_idle` waits for `target` to acknowledge, else 0. `target`'s handler
/// loads it and leaves it set; `target` acknowledges by clearing it when it enters its idle loop,
/// after it has left the trap path of the thread it ran (`acknowledge_running_to_idle`). Only the
/// holder of `target`'s CPU lock sends it the running-to-idle IPI, so one slot per target suffices.
static RUNNING_TO_IDLE_REQUESTS: [LineWord; MAX_CPUS] = [const { LineWord::new() }; MAX_CPUS];

/// `NMI_FLUSHES[target]` counts the flush requests `target`'s NMI handler served; only that handler writes it.
/// The requests a CPU sent are counted in its own `Cpu::remote_flushes`.
static NMI_FLUSHES: [LineWord; MAX_CPUS] = [const { LineWord::new() }; MAX_CPUS];

pub static REMOTE_RUNNING_TO_IDLE_IPIS: LineWord = LineWord::new();
pub static WAKE_IPIS: LineWord = LineWord::new();
/// Counts the NMIs that skipped the `hlt` of `veriflat_enable_interrupts_and_halt` (`handle_nmi`).
pub static NMI_HALT_SKIPS: LineWord = LineWord::new();
/// Test feature `nmi-storm`: the flush NMIs `veriflat_send_ipi` sent after wake-up IPIs (`storm_flush_nmi`), and the
/// NMIs that interrupted ring 0 at the instruction after the `hlt` of `veriflat_enable_interrupts_and_halt` (each ended
/// a halt, or came right after the interrupt that did).
#[cfg(feature = "nmi-storm")]
pub static STORM_NMIS: LineWord = LineWord::new();
#[cfg(feature = "nmi-storm")]
pub static NMIS_AFTER_HALT: LineWord = LineWord::new();
/// Counts the threads that became zombies: exits the kernel refused because a killer was reclaiming the thread's process or container.
pub static ZOMBIE_THREADS: LineWord = LineWord::new();

/// Whether this CPU implements `INVPCID` (CPUID.07H:EBX[10]).
pub fn has_invpcid() -> bool {
    core::arch::x86_64::__cpuid_count(7, 0).ebx & (1 << 10) != 0
}

fn invpcid_single_context(pcid: usize) {
    let descriptor: [u64; 2] = [pcid as u64, 0];
    unsafe {
        asm!("invpcid {ty}, xmmword ptr [{desc}]", ty = in(reg) INVPCID_SINGLE_CONTEXT, desc = in(reg) &descriptor, options(nostack, preserves_flags));
    }
}

fn invpcid_individual(pcid: usize, va: usize) {
    let descriptor: [u64; 2] = [pcid as u64, va as u64];
    unsafe {
        asm!("invpcid {ty}, xmmword ptr [{desc}]", ty = in(reg) INVPCID_INDIVIDUAL_ADDRESS, desc = in(reg) &descriptor, options(nostack, preserves_flags));
    }
}

/// The canonical form of the 48-bit address in bits 12-47 of `va`: bit 47 sign-extended, as the walker tags it.
fn canonical_page(va: usize) -> usize {
    ((((va & FLUSH_VA_ADDR_MASK) << 16) as isize) >> 16) as usize
}

/// Invalidates under `pcid` on this CPU the `len` addresses from `start_va` (48-bit, page aligned), 4K or 2M apart.
fn flush_va_range(pcid: usize, start_va: usize, len: usize, stride_2m: bool) {
    let stride = if stride_2m { 0x20_0000 } else { 0x1000 };
    for i in 0..len {
        invpcid_individual(pcid, canonical_page(start_va.wrapping_add(i * stride)));
    }
}

/// Invalidates under `pcid` on this CPU the `len` addresses, 4K or 2M apart by `stride_2m`, from the user address `start_va`.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_local_flush_va_range(pcid: usize, start_va: usize, len: usize, stride_2m: bool) {
    flush_va_range(pcid, start_va, len, stride_2m);
}

/// Invalidates every non-global PCID on this CPU.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_local_flush_all_pcids() {
    unsafe {
        let cr4: u64;
        asm!("mov {}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
        asm!("mov cr4, {}", in(reg) cr4 ^ CR4_PGE, options(nostack, preserves_flags));
        asm!("mov cr4, {}", in(reg) cr4, options(nostack, preserves_flags));
    }
}

/// Invalidates `pcid` on `cpu_id` (another CPU) and returns once it is done. The target serves the
/// request in its NMI handler, which takes no locks, so the caller may hold kernel locks. A CPU that
/// never started has never loaded a user PCID.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_remote_flush_pcid(cpu_id: usize, pcid: usize) {
    if !cpu::is_started(cpu_id) {
        return;
    }
    cpu::count_remote_flush();
    let slot = &FLUSH_REQUESTS[cpu_id][cpu::get_cpu_id()];
    slot.store(pcid + 1, Ordering::Release);
    interrupt::send_nmi(cpu::apic_id(cpu_id));
    while slot.load(Ordering::Acquire) != 0 {
        core::hint::spin_loop();
    }
}

/// Invalidates under `pcid` on `cpu_id` (another CPU) the `len` addresses, 4K or 2M apart by `stride_2m`, from the
/// user address `start_va` (`len` below 2^14), with one NMI, and returns once it is done; as `veriflat_remote_flush_pcid`.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_remote_flush_va_range(cpu_id: usize, pcid: usize, start_va: usize, len: usize, stride_2m: bool) {
    if !cpu::is_started(cpu_id) {
        return;
    }
    cpu::count_remote_flush();
    let stride_bit = if stride_2m { FLUSH_VA_STRIDE_2M } else { 0 };
    let request = FLUSH_VA_RANGE | stride_bit | ((len & FLUSH_VA_COUNT_MASK) << FLUSH_VA_COUNT_SHIFT) | (start_va & FLUSH_VA_ADDR_MASK) | (pcid & FLUSH_VA_PCID_MASK);
    let slot = &FLUSH_REQUESTS[cpu_id][cpu::get_cpu_id()];
    slot.store(request, Ordering::Release);
    interrupt::send_nmi(cpu::apic_id(cpu_id));
    while slot.load(Ordering::Acquire) != 0 {
        core::hint::spin_loop();
    }
}

/// Makes `cpu_id` (another CPU, whose CPU lock the caller holds and marked) abandon the thread it
/// runs: it loads `default_cr3` (page aligned) with the kernel PCID 0, flushing that PCID, and sets
/// its `running_to_idle_pending` flag, so its next exit through `restore_frame` enters its idle loop
/// instead of ring 3. Returns once the target acknowledged, which it does when it enters its idle
/// loop, after it has left the trap path of the thread it ran: from then on it no longer touches
/// that thread's registers or trap frame. The request travels by the maskable
/// running-to-idle IPI. The caller holds the target's lock, so the target is not inside a step, and
/// the target runs a thread, so it is not on its way from a step that left interrupts off for the halt
/// to its `sti; hlt`, nor halted (only a CPU without a thread is): it is in user mode, in a trampoline,
/// or in its idle loop right after the step that chose that thread, all with interrupts on, and it
/// takes the IPI there or at the end of one of the trap layer's short stretches with them off. Every
/// path of the target that would lock its own CPU sees the mark and returns at once, so every glue path
/// of the target reaches its idle loop without a step: through `restore_frame`, or from a step that
/// returned `CpuIdle`.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_ipi_running_to_idle(cpu_id: usize, default_cr3: usize) {
    if !cpu::is_started(cpu_id) {
        return;
    }
    REMOTE_RUNNING_TO_IDLE_IPIS.fetch_add(1, Ordering::Relaxed);
    let slot = &RUNNING_TO_IDLE_REQUESTS[cpu_id];
    slot.store(default_cr3, Ordering::Release);
    interrupt::send_ipi(cpu::apic_id(cpu_id), interrupt::VECTOR_RUNNING_TO_IDLE);
    while slot.load(Ordering::Acquire) != 0 {
        core::hint::spin_loop();
    }
}

/// Running-to-idle IPI handler. The sender holds this CPU's lock and this CPU runs a thread
/// (`veriflat_ipi_running_to_idle`), so `regs` is a user frame or a kernel frame of a trampoline or of
/// the idle loop (for a vector the firmware left pending, with no request posted, the frame of the boot
/// path at the CPU's first `sti`); every frame is handled alike. Loads the requested default `cr3`,
/// resets the extended registers to their initial content and disables them when they are enabled (the thread this CPU ran never runs again, so they
/// are not saved), then sets this CPU's `running_to_idle_pending`
/// flag, so the next exit through `restore_frame` diverts to the idle loop, then records that this
/// CPU owes the acknowledgement (`Cpu::running_to_idle_ack_owed`). It does not acknowledge: the
/// interrupted path may still be the trap path of the thread this CPU ran, and the idle loop
/// acknowledges once that path is left (`acknowledge_running_to_idle`). The sender marked this CPU, which runs its
/// victim thread, so it is not halted here; and its marked steps keep its idle loop from reaching a halt before it
/// acknowledges.
pub fn handle_running_to_idle_ipi(_regs: &Registers) {
    interrupt::end_of_interrupt();
    let me = cpu::get_cpu_id();
    let slot = &RUNNING_TO_IDLE_REQUESTS[me];
    let default_cr3 = slot.load(Ordering::Acquire);
    if default_cr3 != 0 {
        // PCID 0 in bits 11:0 and bit 63 clear: flushes PCID 0's non-global translations.
        unsafe { asm!("mov cr3, {}", in(reg) default_cr3, options(nostack, preserves_flags)) };
        // The thread this CPU ran never runs again: wipe its FP state from the registers and switch them off. It is not saved.
        let cr0: u64;
        unsafe { asm!("mov {}, cr0", out(reg) cr0, options(nomem, nostack, preserves_flags)); }
        if cr0 & cpu::CR0_TS == 0 {
            unsafe {
                asm!("xrstor64 [{}]", in(reg) &veriflat_monolith::FP_INIT_IMAGE as *const _ as usize, in("eax") u32::MAX, in("edx") u32::MAX, options(nostack, preserves_flags));
                asm!("mov {t}, cr0", "or {t}, {ts}", "mov cr0, {t}", t = out(reg) _, ts = const cpu::CR0_TS, options(nostack));
            }
        }
        cpu::set_running_to_idle_pending();
        cpu::set_running_to_idle_ack_owed();
    }
}

/// Acknowledges the running-to-idle IPI this CPU took, if it owes the acknowledgement. Called only
/// by the idle loop, when it enters and at the top of every iteration, where this CPU has left the
/// trap path of the thread it ran. The handler sets `running_to_idle_pending` and the owed flag
/// together and no second IPI arrives before the slot store, so outside the handler the two flags
/// are equal: an owed acknowledgement clears the owed flag, then `running_to_idle_pending`, which the
/// idle loop consumes, then the request slot. The sender may send the next IPI only after that
/// release store, so neither clear can drop a later request.
pub fn acknowledge_running_to_idle() {
    if cpu::take_running_to_idle_ack_owed() {
        cpu::clear_running_to_idle_pending();
        RUNNING_TO_IDLE_REQUESTS[cpu::get_cpu_id()].store(0, Ordering::Release);
    }
}

/// NMI handler: serves every pending flush request for this CPU; for an NMI that finds none (an earlier run, which scans
/// every slot, served its request, or it came from the platform) it only reads the empty slots. Runs with either GS
/// base loaded (see `wrap_nmi`), so it uses `cpu_id_without_gs`. Must not log or lock. It raises no exception, so no
/// `iretq` before its own unblocks NMIs, and a second NMI waits for that `iretq` (Intel SDM 3A §6.7.1). Its one write
/// to the interrupted frame is `skip_halt_after_nmi`.
pub fn handle_nmi(regs: &mut Registers) {
    #[cfg(feature = "nmi-storm")]
    if regs.cs & 3 == 0 && regs.rip == halt_instruction() + 1 {
        NMIS_AFTER_HALT.fetch_add(1, Ordering::Relaxed);
    }
    if skip_halt_after_nmi(regs) {
        NMI_HALT_SKIPS.fetch_add(1, Ordering::Relaxed);
    }
    let me = cpu::cpu_id_without_gs();
    let served = &NMI_FLUSHES[me];
    for slot in FLUSH_REQUESTS[me].iter() {
        let request = slot.load(Ordering::Acquire);
        if request != 0 {
            if request & FLUSH_VA_RANGE != 0 {
                let count = (request >> FLUSH_VA_COUNT_SHIFT) & FLUSH_VA_COUNT_MASK;
                flush_va_range(request & FLUSH_VA_PCID_MASK, request & FLUSH_VA_ADDR_MASK, count, request & FLUSH_VA_STRIDE_2M != 0);
            } else {
                invpcid_single_context(request - 1);
            }
            // Only this CPU's NMI handler writes its count, and NMIs do not nest: no locked add needed.
            served.store(served.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
            slot.store(0, Ordering::Release);
        }
    }
}

/// The NMI handler's one write to the interrupted frame: when the NMI interrupted ring 0 with its saved `rip` at the
/// `hlt` of `veriflat_enable_interrupts_and_halt`, that `rip` moves past the one-byte `hlt` to the `ret`, so that the
/// function returns without halting. Returns whether it did. The cases, by the saved `rip`:
/// - At the `hlt`: the `sti` executed and the `hlt` did not, so the NMI came between them (a processor need not hold
///   NMIs back in the STI shadow, Intel SDM 3A §6.8.1). Its delivery ended the shadow, so without the skip an interrupt
///   pending then would be taken before the `hlt`, which would then halt with that interrupt consumed: a lost wake-up.
///   After the skip that interrupt is taken at the `ret`, and with none pending the caller simply looks again.
/// - After the `hlt` (the `ret`): the NMI ended a halt (after an NMI that resumes a `hlt` the saved `rip` is the next
///   instruction, Vol. 2 HLT), or came right after the interrupt that did; nothing to change, the caller looks again.
/// - At the `sti`: the flag is still clear; the NMI returns to the `sti`, and the `sti; hlt` follows as usual.
/// A second NMI, held until this one's `iretq`, sees the `rip` this one returned to, so a `hlt` is never skipped twice.
/// Under KVM it never fires: KVM injects no NMI while the guest is in an STI shadow (`vmx_nmi_blocked`,
/// `svm_nmi_blocked`, and `vmx_enable_nmi_window` waits for the shadow to end); `check_nmi_halt_skip` runs it at boot
/// on frames made up for it.
fn skip_halt_after_nmi(regs: &mut Registers) -> bool {
    let at_halt = regs.cs & 3 == 0 && regs.rip == halt_instruction();
    if at_halt {
        regs.rip += 1;
    }
    at_halt
}

/// The address of the `hlt` of `veriflat_enable_interrupts_and_halt`.
fn halt_instruction() -> u64 {
    &raw const veriflat_enable_interrupts_and_halt_hlt as u64
}

/// Flush requests served by the NMI handlers of all CPUs so far.
pub fn nmi_flushes() -> usize {
    NMI_FLUSHES.iter().map(|served| served.load(Ordering::Relaxed)).sum()
}

/// Sends the wake-up IPI to `target`. A CPU that does not exist has nothing to wake.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_send_ipi(target: usize) {
    if cpu::is_started(target) {
        WAKE_IPIS.fetch_add(1, Ordering::Relaxed);
        interrupt::send_ipi(cpu::apic_id(target), interrupt::VECTOR_WAKE);
        #[cfg(feature = "nmi-storm")]
        storm_flush_nmi(target);
    }
}

/// Test feature `nmi-storm`: the most TSC cycles `storm_flush_nmi` waits before its NMI.
#[cfg(feature = "nmi-storm")]
const STORM_DELAY_MAX: u64 = 8192;

/// Test feature `nmi-storm`: after a wake-up IPI to `target`, waits a random number of TSC cycles below
/// `STORM_DELAY_MAX`, then sends `target` one flush NMI (a request to flush PCID 0, which only drops cached
/// translations) and waits until it is served, as a remote flush does. A target that looked for work before this
/// section is now on its way from that look to its `sti; hlt`, with the wake-up vector pending, or halted: the delay
/// spreads the NMIs over that stretch, where one between the `sti` and the `hlt` is the case of `skip_halt_after_nmi`.
/// One NMI per wake-up, so that a lost wake-up is not hidden by a later NMI ending the halt.
#[cfg(feature = "nmi-storm")]
fn storm_flush_nmi(target: usize) {
    let me = cpu::get_cpu_id();
    if target == me {
        return;
    }
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    let delay = (start ^ (start >> 11)) % STORM_DELAY_MAX;
    while unsafe { core::arch::x86_64::_rdtsc() } - start < delay {
        core::hint::spin_loop();
    }
    STORM_NMIS.fetch_add(1, Ordering::Relaxed);
    let slot = &FLUSH_REQUESTS[target][me];
    slot.store(1, Ordering::Release);
    interrupt::send_nmi(cpu::apic_id(target));
    while slot.load(Ordering::Acquire) != 0 {
        core::hint::spin_loop();
    }
}

unsafe extern "C" {
    /// The `hlt` of [`veriflat_enable_interrupts_and_halt`].
    static veriflat_enable_interrupts_and_halt_hlt: u8;
}

/// `sti; hlt`: enables interrupts and halts as one event (an interrupt pending at the `sti` is held for one instruction
/// and ends the `hlt` at once). The trusted `halt_until_interrupt` of the verified kernel (`src/cpu/cpu_ipi.rs`), whose
/// model effect is the environment event `kernel_k_sti_hlt_executed`, is its only caller: the trap layer calls that right
/// after a kernel step that left interrupts off and decided to halt (`cpu_halt_check` answered Halt, or
/// `cpu_online_resume` answered StillOff), so every interrupt raised since that step is pending here or on its way. Returns after the event that ends the
/// halt, or at once when an NMI came between the `sti` and the `hlt` (`skip_halt_after_nmi`); either way its caller
/// looks for work again. Naked, so that the `hlt` directly follows the `sti`, at the global label the NMI handler
/// compares the interrupted `rip` with.
#[unsafe(naked)]
#[unsafe(no_mangle)]
#[allow(named_asm_labels)]
pub extern "C" fn veriflat_enable_interrupts_and_halt() {
    naked_asm!(
        "sti",
        ".globl veriflat_enable_interrupts_and_halt_hlt",
        "veriflat_enable_interrupts_and_halt_hlt:",
        "hlt",
        "ret",
    );
}

/// Boot self-check of `skip_halt_after_nmi`, run once by CPU 0 with interrupts off, after its IDT is loaded and before
/// any other CPU starts. It checks the instruction bytes (`sti` at the function's entry, `hlt` at the label, `ret` after
/// it); the skip on frames made up for it (only a ring-0 frame at the `hlt` changes, its `rip` alone, by one byte); and
/// the whole NMI path: `enter_nmi_gate_at_halt` pushes the frame the processor pushes for an NMI that interrupts ring 0
/// at the `hlt` and jumps to the NMI gate's handler, whose `iretq` must then return to the `ret`, which comes back here.
/// A broken skip leaves this CPU halted with interrupts off, so the boot hangs right after the first log line below.
/// The skip it counts is taken back, so the exit line counts real ones only.
pub fn check_nmi_halt_skip() {
    let entry = veriflat_enable_interrupts_and_halt as *const () as u64;
    let hlt = halt_instruction();
    let byte = |address: u64| unsafe { (address as *const u8).read_volatile() };
    assert!(hlt == entry + 1 && byte(entry) == 0xfb && byte(hlt) == 0xf4 && byte(hlt + 1) == 0xc3, "the halt stub is not `sti; hlt; ret`");

    let kernel_cs: u64;
    unsafe { asm!("mov {:r}, cs", out(reg) kernel_cs, options(nomem, nostack, preserves_flags)) };
    let mut frame = Registers::zeroed();
    for (i, word) in unsafe { core::slice::from_raw_parts_mut(&raw mut frame as *mut u64, size_of::<Registers>() / 8) }.iter_mut().enumerate() {
        *word = 0x5afe_0000 + i as u64;
    }
    fn words(regs: &Registers) -> &[u64] {
        unsafe { core::slice::from_raw_parts(regs as *const Registers as *const u64, size_of::<Registers>() / 8) }
    }
    for (cs, rip, skips) in [(kernel_cs, hlt, true), (kernel_cs, hlt + 1, false), (kernel_cs, entry, false), (kernel_cs | 3, hlt, false), (kernel_cs, 0, false)] {
        let mut regs = frame;
        regs.cs = cs;
        regs.rip = rip;
        let mut expected = regs;
        if skips {
            expected.rip += 1;
        }
        assert!(skip_halt_after_nmi(&mut regs) == skips && words(&regs) == words(&expected), "skip_halt_after_nmi: cs {:#x} rip {:#x}", cs, rip);
    }

    log::info!("NMI halt skip: through the NMI gate at the hlt of veriflat_enable_interrupts_and_halt");
    let skips = NMI_HALT_SKIPS.load(Ordering::Relaxed);
    unsafe { enter_nmi_gate_at_halt(nmi_gate_handler()) };
    assert!(NMI_HALT_SKIPS.load(Ordering::Relaxed) == skips + 1, "the NMI gate returned past the hlt without counting the skip");
    NMI_HALT_SKIPS.fetch_sub(1, Ordering::Relaxed);
    log::info!("NMI halt skip: self-check ok");
}

/// The handler address of this CPU's IDT gate 2 (NMI): `sidt`, then the offset fields of the 16-byte gate.
fn nmi_gate_handler() -> u64 {
    let mut idtr = [0u8; 10];
    unsafe { asm!("sidt [{}]", in(reg) idtr.as_mut_ptr(), options(nostack, preserves_flags)) };
    let gate = (u64::from_le_bytes(idtr[2..10].try_into().unwrap()) + 2 * 16) as *const u8;
    let field = |offset: usize, len: usize| (0..len).fold(0u64, |value, i| value | (unsafe { gate.add(offset + i).read_volatile() } as u64) << (8 * i));
    field(0, 2) | field(6, 2) << 16 | field(8, 4) << 32
}

/// Enters the NMI gate's handler `handler` as the processor delivers an NMI that interrupted ring 0 at the `hlt` of
/// `veriflat_enable_interrupts_and_halt`: pushes `ss`, `rsp`, `rflags` (this function's, so interrupts stay as they
/// are), `cs` and that `hlt` as `rip`, and jumps. The pushed `rsp` points at the address of label 2, so the `ret` after
/// the `hlt`, where the handler's `iretq` returns when it skipped the `hlt`, comes to label 2, whose `ret` returns to
/// the caller. Only for `check_nmi_halt_skip`.
#[unsafe(naked)]
unsafe extern "C" fn enter_nmi_gate_at_halt(handler: u64) {
    naked_asm!(
        "lea rax, [rip + 2f]",
        "push rax",
        "mov rax, rsp",
        "mov ecx, ss",
        "push rcx",
        "push rax",
        "pushfq",
        "mov ecx, cs",
        "push rcx",
        "lea rax, [rip + {hlt}]",
        "push rax",
        "jmp rdi",
        "2:",
        "ret",
        hlt = sym veriflat_enable_interrupts_and_halt_hlt,
    );
}

/// Disables interrupts on this CPU. The verified kernel's own-CPU lock calls it right before each
/// attempt to acquire the lock word, and re-enables interrupts when the attempt fails, so a CPU runs
/// with interrupts off while it holds its own CPU lock in a kernel step (model state InStep). They stay
/// off after the step only when it exits for the halt (`veriflat_enable_interrupts`).
/// No `nomem`: the `asm!` is a compiler barrier. Nothing else: the lock code does not touch the idle loop's state.
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_disable_interrupts() {
    unsafe { asm!("cli", options(nostack, preserves_flags)) };
}

/// Enables interrupts on this CPU. The verified kernel's own-CPU lock calls it after the release
/// that ends a kernel step (not after the release of `exit_step_wunlock_own_cpu_for_halt`, which leaves them off for
/// the `sti; hlt` that follows); the CPU then rests in Trap, Idle, or Off, with interrupts on. Boot
/// also calls it before a CPU first enters its idle loop (CPU 0) or its Off wait (the APs).
#[unsafe(no_mangle)]
pub extern "C" fn veriflat_enable_interrupts() {
    unsafe { asm!("sti", options(nostack, preserves_flags)) };
}
