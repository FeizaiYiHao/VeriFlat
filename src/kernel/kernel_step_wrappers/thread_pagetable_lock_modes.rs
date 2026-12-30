// `thread_pagetable_lock_modes` was merged into `pci_bar_mapping`; this file keeps the module path `thread_pagetable_lock_modes::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::pci_bar_mapping::kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step;
