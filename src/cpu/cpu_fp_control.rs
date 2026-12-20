// Trusted data of the extended registers (x87, SSE, AVX, AVX-512), outside `verus!`: no verified code reads it.

/// The initial xsave image, standard format: all 0 except MXCSR = 0x1F80 at offset 24, so XSTATE_BV = 0 and XCOMP_BV = 0; `xrstor` of it puts every
/// enabled state component, AVX-512 included, into its initial configuration and reads nothing past byte 576.
#[repr(C, align(64))]
pub struct FpInitImage(pub [u8; 576]);
pub static FP_INIT_IMAGE: FpInitImage = { let mut b = [0u8; 576]; b[24] = 0x80; b[25] = 0x1F; FpInitImage(b) };

/// Which instruction saves the extended registers on this machine: `true` selects `xsavec64` (compacted images), `false` `xsaveopt64` (standard
/// images). Written once by the boot cpu in `cpu::init_user_fp` before any cpu enters user mode — true exactly when the boot cpu reports XSAVEC
/// (CPUID.(EAX=0Dh,ECX=1):EAX[1]), and every other cpu checks that it reports the same — and never written again.
pub static FP_SAVE_COMPACTED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
