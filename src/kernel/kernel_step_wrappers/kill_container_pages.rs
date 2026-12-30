// `kill_container_pages` was merged into `bindings`; this file keeps the module path `kill_container_pages::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::bindings::{kernel_container_free_4k_page_moved_implies_u_step, kernel_container_free_2m_page_moved_implies_u_step, kernel_container_free_1g_page_moved_implies_u_step, container_allocators_hold_no_quota_implies_projected_container_quotas_zero};
