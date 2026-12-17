#![no_std]

use vstd::prelude::*;

use veriflat_kernel_core::*;
use veriflat_alloc_page::reclaim_dangling_thread::{free_dead_caller, wake_waiting_reply_caller};
use veriflat_map_4k::*;

pub mod syscall_ipc;

verus! {
global size_of usize == 8;
}
