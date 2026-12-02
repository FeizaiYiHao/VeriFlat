#![no_std]

use vstd::prelude::*;

use veriflat_kernel_core::*;
use veriflat_alloc_page::reclaim_dangling_thread::{take_over_dangling_caller, wake_waiting_reply_caller, reclaim_killed_thread_chain};
#[cfg(verus_keep_ghost)]
use veriflat_alloc_page::reclaim_dangling_thread::reclaim_killed_thread_chain_trace;
use veriflat_map_4k::*;

pub mod syscall_ipc;

verus! {
global size_of usize == 8;
}
