// `kernel_inv_allocator_lock_op` was merged into `kernel_inv_thread_lock_op`; this file keeps the module path `kernel_inv_allocator_lock_op::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::kernel_inv_thread_lock_op::{allocator_invariant_fields_unchanged, allocator_cache_lock_op_implies_allocator_invariant_fields_unchanged, allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged, allocator_global_pool_lock_op_implies_allocator_invariant_fields_unchanged};
