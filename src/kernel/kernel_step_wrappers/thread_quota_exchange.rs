// `thread_quota_exchange` was merged into `pci_bar_mapping`; this file keeps the module path `thread_quota_exchange::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::pci_bar_mapping::kernel_thread_quotas_exchanged_implies_u_step;
