// `kill_container` was merged into `bindings`; this file keeps the module path `kill_container::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::bindings::{kernel_page_freed_to_owner_quota_implies_u_step, kernel_zombie_root_process_retired_implies_u_step};
