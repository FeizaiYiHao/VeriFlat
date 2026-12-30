// `container_lock_new_endpoint` was merged into `container_lock_step`; this file keeps the module path `container_lock_new_endpoint::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::container_lock_step::{kernel_cpu_and_container_held_implies_u_cpu_and_container_held, kernel_new_endpoint_fields_and_process_thread_unlocks_implies_u_step};
