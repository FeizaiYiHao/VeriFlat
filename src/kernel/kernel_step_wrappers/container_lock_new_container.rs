// `container_lock_new_container` was merged into `container_lock_step`; this file keeps the module path `container_lock_new_container::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::container_lock_step::kernel_container_write_released_implies_u_step;
