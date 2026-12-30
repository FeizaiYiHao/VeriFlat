// `syscall_schedule_lock_helpers` was merged into `syscall_schedule_helpers`; this file keeps the module path `syscall_schedule_lock_helpers::*` resolving.
pub(super) use super::syscall_schedule_helpers::{schedule_continue, schedule_lock_current_and_shard, schedule_lock_queue_head};
