// `new_thread_finish_maps` was merged into `ipc_pages_tables`; this file keeps the module path `new_thread_finish_maps::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::ipc_pages_tables::{kernel_new_thread_fields_implies_u_new_thread_entry, kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_process_map};
