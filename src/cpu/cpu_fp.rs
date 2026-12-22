//! TCB model of `CpuFpArray`. Entry `cpu_id` is the content of cpu `cpu_id`'s extended registers. Only the unverified boot glue creates it, as the
//! `Tracked::assume_new()` argument of `finish_init_from_boot`, whose `requires` the glue guarantees: every entry is `fp_init_state()`. The kernel
//! never computes with it: the primitives of `CpuFpControl` move content between it and save areas or reset it, user code changes it through
//! `kernel_k_fp_regs_written`, and the running-to-idle IPI resets the target's entry.
use vstd::prelude::*;
use crate::*;

verus! {
/// The state components the extended registers hold on this machine: 0 x87, 1 SSE, 2 AVX, and with AVX-512 5 opmask, 6 ZMM_Hi256, 7 Hi16_ZMM —
/// the set bits of XCR0, fixed at boot and the same on every cpu.
pub uninterp spec fn fp_components() -> Set<nat>;

/// The bytes of state component `component` in its initial configuration.
pub uninterp spec fn fp_component_init(component: nat) -> Seq<u8>;

/// Content of the extended registers: for each enabled state component, the bytes of its registers (x87: ST0-ST7 with the control, status and tag
/// words and pointers; SSE: XMM0-15 and MXCSR; AVX: bits 255:128 of YMM0-15; opmask: k0-k7; ZMM_Hi256: bits 511:256 of ZMM0-15; Hi16_ZMM: ZMM16-31).
pub ghost struct FpState { pub components: Map<nat, Seq<u8>> }

/// The content has exactly the components this machine enables.
pub open spec fn fp_state_wf(s: FpState) -> bool {
    s.components.dom() == fp_components()
}

/// Every enabled component in its initial configuration: the content after `xrstor` of an image whose XSTATE_BV is 0.
pub open spec fn fp_init_state() -> FpState {
    FpState { components: Map::new(fp_components(), |c: nat| fp_component_init(c)) }
}

/// Trusted: `xrstor` (RFBM = XCR0) of `image`, standard or compacted (XCOMP_BV bit 63 clear or set), on any cpu of this machine, does not fault
/// and loads exactly `state`. Verified code never decides this relation; the TCB primitive `save` and the creation split establish it.
pub uninterp spec fn fp_image_decodes_to(image: [u8; FP_AREA_SZ], state: FpState) -> bool;

/// Extended registers of every cpu, created only by the boot glue.
pub tracked struct CpuFpArray { ghost regs: Seq<FpState> }

impl CpuFpArray {
    pub closed spec fn view(&self) -> Seq<FpState> { self.regs }
}
} // verus!
