// `kill_retire` was merged into `bindings`; this file keeps the module path `kill_retire::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::bindings::kernel_zombie_process_retired_implies_u_step;
