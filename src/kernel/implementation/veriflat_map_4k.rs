#![no_std]

use vstd::prelude::*;

use veriflat_alloc_page::allocate_free_4k_page::allocate_free_4k_impl_base::allocate_free_4k_page;
use veriflat_kernel_core::*;
use veriflat_alloc_page::free_4k_page::{drain_4k_cache_batch, refund_unmap_4k_quota, refund_unmap_4k_quota_trace, kill_container_quota_fold};
use veriflat_alloc_page::free_2m_page::drain_2m_cache_batch;
use veriflat_alloc_page::merge_2m::merge_2m_quota_folds::allocator_free_page_ptrs_wf_implies_free_count_fold_bounded;

pub mod map_4k;
pub use map_4k::mmap_4k_build_structure::mmap_4k_build_one_structure;
pub use map_4k::mmap_4k_install_one::install_one_mmap_4k_directory_page;
pub use map_4k::mmap_4k_lock_current_thread::{mmap_4k_lock_current_thread, mmap_4k_range_l2_bounds, mmap_4k_unlock_and_finish, mmap_4k_unlock_read_rejected};
pub use map_4k::unmap_4k_lock_running_thread::unmap_4k_lock_current_thread;
pub use map_4k::share_mapping_4k_child_structure::build_new_child_structure;
pub use map_4k::mmap_4k_build_structure_spec::*;
pub use map_4k::share_mapping_4k_spec::*;
pub use map_4k::unmap_4k_spec::*;
pub use map_4k::unmap_caller_4k_spec::*;
pub use map_4k::unmap_caller_4k_range::unmap_caller_4k_range;
pub use map_4k::share_mapping_4k::{
    share_mapping_4k_build_and_share, share_mapping_4k_target_map_with_shared_prefix, share_mapping_4k_leaf_owner_compatible,
    share_mapping_4k_range_owner_compatible, share_mapping_4k_source_owner_precheck, share_mapping_4k_source_precheck, share_mapping_4k_source_range_present,
};
#[cfg(verus_keep_ghost)]
pub use map_4k::share_mapping_4k::{share_mapping_4k_range_owner_compatible_own_container, share_mapping_4k_source_range_present_from_wf};
#[cfg(verus_keep_ghost)]
pub use map_4k::share_mapping_4k_trace::share_4k_middle_steps_from_directory;
pub use map_4k::map_iommu_4k_directory::install_staged_4k_iommu_table_page;
pub use map_4k::map_iommu_4k::map_shared_page_into_iommu_4k;
pub use map_4k::map_iommu_4k_spec::*;

verus! {
global size_of usize == 8;
}
