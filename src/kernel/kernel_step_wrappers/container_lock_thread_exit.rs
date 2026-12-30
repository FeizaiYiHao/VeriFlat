// `container_lock_thread_exit` was merged into `container_lock_step`; this file keeps the module path `container_lock_thread_exit::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::container_lock_step::kernel_thread_exit_fields_and_process_unlock_implies_u_step;
