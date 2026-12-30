// `finish_release` was merged into `finish_helpers`; this file keeps the module path `finish_release::*` resolving.
pub(super) use super::finish_helpers::{release_new_process_child_locks, release_new_process_thread_locks_and_attach_endpoint};
