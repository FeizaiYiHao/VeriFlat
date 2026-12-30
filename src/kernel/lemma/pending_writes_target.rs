// `pending_writes_target` was merged into `container_without_processes`; this file keeps the module path `pending_writes_target::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::container_without_processes::{kernel_inv_implies_pending_store_target_mapped_or_bar_page_at, kernel_inv_implies_pending_dma_target_mapped_4k_page_at, kernel_inv_implies_pending_writes_target_mapped_or_bar_pages};
