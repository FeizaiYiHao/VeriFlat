// `page_1g_region` was merged into `page_2m_region`; this file keeps the module path `page_1g_region::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::page_2m_region::{page_1g_ptr_prefix, page_1g_all_ptrs, page_index_1g_valid_implies_all_ptrs_contain_head_and_len_eq_262144, index_in_page_1g_region_implies_all_ptrs_contain_index_ptr, page_1g_ptr_prefix_contains_implies_valid_ptr_head_or_tail_index_in_bounds, container_owned_1g_head_implies_owned_pages_contain_all_ptrs};
