// `locker_unlocker_cpu_set_eof` was merged into `locker_unlocker_pcid_needflush`; this file keeps the module path `locker_unlocker_cpu_set_eof::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::locker_unlocker_pcid_needflush::container_nonlock_fields_and_quotas_unchanged_for_cpu_set_relock;
#[cfg(verus_keep_ghost)]
pub(super) use super::locker_unlocker_pcid_needflush::{cpu_set_lock_op_eof, mark_kill_cpu_set_eof};
