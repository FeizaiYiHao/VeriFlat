use vstd::prelude::*;
use crate::*;

// Trusted data of the extended registers (x87, SSE, AVX, AVX-512), outside `verus!`: no verified code reads it; the TCB primitives of
// `CpuFpControl` below, the boot glue and the running-to-idle handler do.

/// The initial xsave image, standard format: all 0 except MXCSR = 0x1F80 at offset 24, so XSTATE_BV = 0 and XCOMP_BV = 0; `xrstor` of it puts every
/// enabled state component, AVX-512 included, into its initial configuration and reads nothing past byte 576.
#[repr(C, align(64))]
pub struct FpInitImage(pub [u8; 576]);
pub static FP_INIT_IMAGE: FpInitImage = { let mut b = [0u8; 576]; b[24] = 0x80; b[25] = 0x1F; FpInitImage(b) };

/// Which instruction saves the extended registers on this machine: `true` selects `xsavec64` (compacted images), `false` `xsaveopt64` (standard
/// images). Written once by the boot cpu in `cpu::init_user_fp` before any cpu enters user mode — true exactly when the boot cpu reports XSAVEC
/// (CPUID.(EAX=0Dh,ECX=1):EAX[1]), and every other cpu checks that it reports the same — and never written again.
pub static FP_SAVE_COMPACTED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

verus! {
/// Whether the extended registers of the cpu that owns this object are enabled: the mirror of CR0.TS clear. Only the primitives below and the
/// running-to-idle IPI change CR0.TS; the boot glue creates the object disabled.
pub(super) struct CpuFpControl { pub(super) on: Ghost<bool> }

impl CpuFpControl {
    pub(super) closed spec fn on(&self) -> bool { self.on.view() }

    /// The control of a cpu whose extended registers are disabled (CR0.TS set), for a cpu object built while its registers are disabled.
    #[inline(always)]
    pub(super) fn new_disabled() -> (ret: Self)
        ensures !ret.on(),
    { CpuFpControl { on: Ghost(false) } }

    /// TCB: `xsavec64 [area_addr]` when `FP_SAVE_COMPACTED`, else `xsaveopt64 [area_addr]`, with EDX:EAX = all ones (RFBM = XCR0): the area then holds
    /// an image that decodes to this cpu's extended registers.
    #[verifier::external_body]
    pub(super) fn save(&self, cpu_id: CpuId, area_addr: usize, area: &mut FpAreaSlot, Tracked(cpu_fp): Tracked<&CpuFpArray>, Tracked(cpu_op): Tracked<&CpuOpArray>,
        Tracked(lctx): Tracked<&LocalContext>)
        requires
            self.on(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            cpu_op.view().spec_index(cpu_id as int) is InStep,
            area_addr == old(area).addr(),
        ensures
            final(area).addr() == old(area).addr(),
            final(area).valid(),
            final(area).view() == cpu_fp.view().spec_index(cpu_id as int),
    {
        unsafe {
            if FP_SAVE_COMPACTED.load(core::sync::atomic::Ordering::Relaxed) {
                core::arch::asm!("xsavec64 [{}]", in(reg) area_addr, in("eax") u32::MAX, in("edx") u32::MAX, options(nostack, preserves_flags));
            } else {
                core::arch::asm!("xsaveopt64 [{}]", in(reg) area_addr, in("eax") u32::MAX, in("edx") u32::MAX, options(nostack, preserves_flags));
            }
        }
    }

    /// TCB: `clts`: this cpu's extended registers become usable, with the content they hold.
    #[verifier::external_body]
    pub(super) fn enable(&mut self, cpu_id: CpuId, Tracked(cpu_op): Tracked<&CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            !old(self).on(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            cpu_op.view().spec_index(cpu_id as int) is InStep,
        ensures
            final(self).on(),
    { unsafe { core::arch::asm!("clts", options(nomem, nostack, preserves_flags)); } }

    /// TCB: `xrstor64 [area_addr]` with EDX:EAX = all ones: this cpu's extended registers take the content the area's image decodes to.
    #[verifier::external_body]
    pub(super) fn restore(&self, cpu_id: CpuId, area_addr: usize, area: &FpAreaSlot, Tracked(cpu_fp): Tracked<&mut CpuFpArray>, Tracked(cpu_op): Tracked<&CpuOpArray>,
        Tracked(lctx): Tracked<&LocalContext>)
        requires
            self.on(),
            area.valid(),
            area_addr == area.addr(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            cpu_op.view().spec_index(cpu_id as int) is InStep,
        ensures
            final(cpu_fp).view() == old(cpu_fp).view().update(cpu_id as int, area.view()),
    { unsafe { core::arch::asm!("xrstor64 [{}]", in(reg) area_addr, in("eax") u32::MAX, in("edx") u32::MAX, options(nostack, preserves_flags)); } }

    /// TCB: `xrstor64 [FP_INIT_IMAGE]`, then `mov cr0` with TS set: this cpu's extended registers, AVX-512 included, return to their initial content and
    /// are disabled, so nothing of the thread that left survives on the cpu (LazyFP).
    #[verifier::external_body]
    pub(super) fn reset_and_disable(&mut self, cpu_id: CpuId, Tracked(cpu_fp): Tracked<&mut CpuFpArray>, Tracked(cpu_op): Tracked<&CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(self).on(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            cpu_op.view().spec_index(cpu_id as int) is InStep,
        ensures
            !final(self).on(),
            final(cpu_fp).view() == old(cpu_fp).view().update(cpu_id as int, fp_init_state()),
    {
        unsafe {
            core::arch::asm!("xrstor64 [{}]", in(reg) &FP_INIT_IMAGE as *const FpInitImage as usize, in("eax") u32::MAX, in("edx") u32::MAX, options(nostack, preserves_flags));
            core::arch::asm!("mov {t}, cr0", "or {t}, {ts}", "mov cr0, {t}", t = out(reg) _, ts = const 8u64, options(nostack));
        }
    }
}
} // verus!
