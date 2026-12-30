// `allocate_free_1g_page_lemmas` was merged into `allocate_free_1g_page`; this file keeps the module path `allocate_free_1g_page_lemmas::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::allocate_free_1g_page::kernel_inv_implies_container_allocator_1g_quota_bounded;
#[cfg(verus_keep_ghost)]
pub(crate) use super::allocate_free_1g_page::{thread_effective_quota_1g_positive_implies_global_pool_1g_nonempty, allocator_1g_free_lists_wf_at, thread_staged_1g_pages_wf_at};
