#![no_std]

use vstd::prelude::*;

use veriflat_kernel_core::*;
use veriflat_alloc_page::free_4k_page::{drain_4k_cache_batch, refund_unmap_4k_quota};
use veriflat_alloc_page::reclaim_dangling_thread::{take_over_dangling_caller, wake_waiting_reply_caller, drop_endpoint_descriptor, reclaim_killed_thread_chain};
#[cfg(verus_keep_ghost)]
use veriflat_alloc_page::reclaim_dangling_thread::reclaim_killed_thread_chain_trace;
use veriflat_map_4k::map_4k::unmap_4k_flush_all::flush_pagetable_tlbs;

#[cfg(verus_keep_ghost)]
use veriflat_map_4k::map_4k::unmap_4k_trace::current_process_tlb_flush_steps_from_k;
pub mod syscall_thread_exit;

verus! {
global size_of usize == 8;
}
