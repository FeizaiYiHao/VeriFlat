// `kill_container_cpus` was merged into `bindings`; this file keeps the module path `kill_container_cpus::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::bindings::{kernel_cpu_set_locked_and_marked_implies_u_step, kernel_cpu_moved_to_container_implies_u_step, kernel_container_without_cpus_below_implies_u_cpus_below_not_owned, kernel_container_without_cpus_implies_u};
