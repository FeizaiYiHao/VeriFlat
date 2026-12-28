#![no_std]

use vstd::prelude::*;

pub mod define;
pub mod lemma;
pub mod util;
pub mod primitive;
pub mod locks;
pub mod linkedlist;
pub mod page;
pub mod cpu;
pub mod proc;
pub mod allocator;
pub mod pagetable_seq;
pub mod pagetable_concurrent;
pub mod iommu;
pub mod iommu_table;

pub use define::*;
pub use lemma::*;
pub use util::*;
pub use primitive::*;
pub use locks::*;
pub use linkedlist::*;
pub use page::*;
pub use cpu::*;
pub use proc::*;
pub use allocator::*;
pub use pagetable_seq::*;
pub use pagetable_concurrent::*;
pub use iommu::*;
pub use iommu_table::*;

pub mod kernel;

pub use kernel::kernel_k_define_spec::*;
pub use kernel::kernel_u_define_spec::*;
pub use kernel::kernel_total_define_spec::*;
pub use kernel::kernel_step_wrappers::*;
pub use kernel::kernel_step_spec::*;
pub use kernel::kernel_env_step_spec::*;
#[cfg(verus_keep_ghost)]
pub use kernel::kernel_env_step_lemmas::*;
pub use kernel::kernel_step_framing::*;
pub use kernel::held_objects_unchanged_spec::*;
pub use kernel::process_management::*;
pub use kernel::memory_management::*;
pub use kernel::cpu_tlb_management;
pub use kernel::cpu_tlb_management::*;
pub use kernel::iommu_tlb_management::*;
pub use kernel::lemma::*;
pub use kernel::release_and_finish_syscall::*;
pub use kernel::implementation::attach_endpoint_reference_and_unlock::*;
pub use kernel::implementation::create_thread_from_staged_page::*;
pub use kernel::implementation::create_endpoint_from_staged_page::*;
pub use kernel::implementation::create_process_from_staged_pages::*;
pub use kernel::implementation::create_process_sharing_pcid_from_staged_pages::*;
pub use kernel::implementation::create_process_with_iommu_from_staged_pages::*;
pub use kernel::implementation::page_2m_region::*;
pub use kernel::implementation::page_1g_region::*;
pub use kernel::implementation::create_container_from_staged_pages::*;
pub use kernel::implementation::transfer_staged_4k_page::*;
pub use kernel::implementation::claim_pcid::*;
#[cfg(verus_keep_ghost)]
pub use kernel::implementation::locker_unlocker::container_nonlock_fields_and_quotas_unchanged_for_cpu_set_relock;

verus! {
global size_of usize == 8;
// Layouts of the lock objects retyped from owned pages, checked against rustc; callers of `retype_page_perm_to_rwlock`
// and `retype_page_perm_2m_to_rwlock` discharge the layout `requires` with `broadcast use crate::VERUS_layout_of_<type>`.
global layout ThreadRwLock is size == 784, align == 8;
global layout Registers is size == 168, align == 8;
global layout ProcessRwLock is size == 256, align == 8;
global layout EndpointRwLock is size == 72, align == 8;
global layout CpuSetRwLock is size == 1856, align == 64;
global layout IommuTableRwLock is size == 40, align == 8;
global layout PageTableRwLock is size == 2176, align == 64;
global layout PcidAllocatorRwLock is size == 32784, align == 8;
}

pub use kernel::implementation::mmap_4k_lock_current_thread::{mmap_4k_lock_current_thread, mmap_4k_range_l2_bounds, mmap_4k_unlock_and_finish, mmap_4k_unlock_read_rejected};
