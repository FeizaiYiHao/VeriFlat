// `pagetable_l3_hidden` was merged into `pci_bar_mapping`; this file keeps the module path `pagetable_l3_hidden::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::pci_bar_mapping::kernel_pagetable_l3_windows_removed_implies_u_neq;
