// `cpu_tlb_va_flushed` was merged into `cpu_set_read_lock`; this file keeps the module path `cpu_tlb_va_flushed::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::cpu_set_read_lock::{kernel_cpu_tlb_va_range_flushed_implies_u_va_range_flushed, kernel_cpu_tlb_va_flushed_implies_u_step};
