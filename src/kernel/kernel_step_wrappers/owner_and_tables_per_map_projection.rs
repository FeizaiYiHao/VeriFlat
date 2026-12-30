// `owner_and_tables_per_map_projection` was merged into `kill_per_map_projection`; this file keeps the module path `owner_and_tables_per_map_projection::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::kill_per_map_projection::{kernel_cpu_owner_changed_implies_u_cpu_array, kernel_page_owner_changed_implies_u_container_map, kernel_thread_progress_changed_implies_u_thread_map, kernel_process_tables_lock_state_changed_implies_u_process_map};
