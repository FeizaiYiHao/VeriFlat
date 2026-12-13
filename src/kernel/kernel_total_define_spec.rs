use vstd::prelude::*;
use crate::*;
pub use super::kernel_step_wrappers::KernelSteps;

verus! {
/// One non-stuttering transition of `KernelU`. A kernel atomic section that leaves `kernel_k_to_kernel_u` unchanged is an internal
/// step and is not recorded as a `KernelStep`.
pub ghost struct KernelStep {
    pub old_u: KernelU,
    pub new_u: KernelU,
}

pub open spec fn record_u_change(steps: Seq<KernelStep>, old_u: KernelU, new_u: KernelU) -> Seq<KernelStep> {
    if old_u == new_u { steps } else { steps.push(KernelStep { old_u, new_u }) }
}

#[verifier::opaque]
pub open spec fn kernel_steps_prefix_unchanged(old_steps: Seq<KernelStep>, new_steps: Seq<KernelStep>) -> bool {
    old_steps.len() <= new_steps.len() && new_steps.subrange(0, old_steps.len() as int) =~= old_steps
}
}
