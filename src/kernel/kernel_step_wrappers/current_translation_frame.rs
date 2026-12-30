// `current_translation_frame` was merged into `pci_bar_mapping`; this file keeps the module path `current_translation_frame::*` resolving.
#[cfg(verus_keep_ghost)]
pub use super::pci_bar_mapping::kernel_owned_page_implies_u_no_usable_translation_overlaps_frame;
