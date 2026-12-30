// `kill_victim_caller_cut` was merged into `kill`; this file keeps the module path `kill_victim_caller_cut::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::kill::{kernel_thread_left_process_caller_woken_implies_u_step, kernel_thread_write_locked_implies_u_held, kernel_waiting_thread_left_process_implies_u_step, kernel_threads_write_locked_implies_u_held};
