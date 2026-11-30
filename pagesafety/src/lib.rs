//! Page safety over the kernel's own `KernelK`: consequences of `KernelK::inv` at one page index, one cpu and PCID, one
//! IOTLB domain, or one pending store or DMA request.
//!
//! # 1. What the theorems state
//!
//! Every theorem requires only `k.inv()` (plus index validity and, for the cpu TLB, the exemptions below), so each holds of
//! any state that satisfies the invariant. The invariant holds at every atomic-section boundary: every locker and step
//! requires it of the state it starts from, and the trusted `kernel_step_boundary_raw` (`src/kernel/kernel_k_define_spec.rs`)
//! hands each cpu a state that satisfies it; in particular it holds whenever a syscall, a kill or an exit returns. The
//! theorems say nothing about the states inside a section, about how a state was reached, or about any later state: a
//! teardown that is under way is described only by what its current state shows, and nothing here says that a teardown
//! finishes, that zombies or dangling threads are ever reaped, or that a killed object is gone when its killer returns.
//!
//! - Page partition (`page_partition.rs`). A page that is not a huge-page tail is listed by exactly one container, a live
//!   one, and a tail exactly by the owner of its head (`kernel_inv_implies_page_owner_unique_at`). A free page is in exactly
//!   the global pool or cpu cache its state names, of its owner's allocator of that size
//!   (`kernel_inv_implies_free_page_in_named_allocator_list_at`). A staged page is in exactly the temp cache of the live,
//!   write-locked thread its state names (`kernel_inv_implies_staged_page_in_named_thread_cache_at`). A mapped page's
//!   reference count is the number of its recorded CPU and IOMMU mappings, each a leaf (present or hidden) of a live table
//!   that names the page, and every such RAM leaf is recorded (`kernel_inv_implies_mapped_page_cpu_mappings_are_table_leaves_at`,
//!   `kernel_inv_implies_mapped_page_iommu_mappings_are_table_leaves_at`). A page that holds a kernel object or a table
//!   node holds exactly the live object or node its state names (`kernel_inv_implies_allocated_page_holds_named_object_at`).
//!   "Exactly one" is stated without `exists`: the other candidate holder is a lemma parameter, and the theorem says it is
//!   the named one.
//! - Live holders (`page_holders.rs`). `kernel_inv_implies_page_holders_live_at` is the corollary that no page is held by an
//!   object that has left its map. A zombie process and a dangling thread are still in their maps, so their pages count as
//!   held by live objects.
//! - TLB safety (`tlb_safety.rs`). A translation a cpu caches under a covered PCID
//!   (`kernel_inv_implies_cached_translation_names_mapped_page_at`), an IOTLB translation
//!   (`kernel_inv_implies_iotlb_translation_names_mapped_page_at`), a pending user store
//!   (`kernel_inv_implies_pending_store_names_mapped_page_at`) and a pending DMA request
//!   (`kernel_inv_implies_pending_dma_names_mapped_page_at`) name the head frame of a page mapped at that size, which records
//!   the leaf, or (CPU only) an I/O BAR page or 2M BAR chunk. Such a frame is neither free nor staged nor a kernel-object page.
//!
//! # 2. The two TLB exemptions
//!
//! The cpu lemma's `requires` exclude two kinds of TLB, whose contents the model does not constrain:
//! - `pcid != KERNEL_DEFAULT_PCID`. The kernel's own PCID is untracked by the hardware fill model. No process holds it, and a
//!   cpu without a current table runs the default table, which has no user leaves; that only that table is ever loaded with
//!   that PCID is part of the trusted cr3-write and fill model.
//! - `!needflush || current_pcid == pcid`. An inactive PCID marked for flush may cache anything, including freed frames,
//!   until its next activation flushes it. The hardware PCID equals the recorded current PCID outside a kernel step
//!   (`cpu_hw_cr3_pcid_wf`), and the recorded current PCID is never exempt; inside a step the kernel must not touch user
//!   addresses while the two differ, which is the usermem hypothesis family, not a theorem here. The pending-store lemma
//!   needs neither hypothesis: a non-empty store buffer puts the cpu outside a step, where its PCID is the current one.
//!
//! # 3. What the theorems rest on
//!
//! - The atomic-section boundary `kernel_step_boundary_raw`, an external_body that re-establishes `inv` for every cpu.
//! - The trusted TLB invalidation primitives (`CpuTLB::flush_all_local_pcids`, `IommuTLB::invalidate_domain`) and
//!   `write_cr3_pcid`, which the kernel's proofs use to re-establish `cpu_tlb_wf` and `iommu_tlb_wf`.
//! - The hardware fill model (`cpu_tlb_within_may_cache`, `iommu_tlb_within_may_cache` in
//!   `src/kernel/kernel_env_step_spec.rs`): between steps the hardware adds only present leaves of the active table, and the
//!   2M-split representation assumption of `src/cpu/cpu_tlb_def.rs`.
//! - Paging-structure caches are not covered: no theorem here says a cached directory entry names a live table page.
#![feature(adt_const_params)]

use vstd::prelude::*;

use veriflat_kernel_core::*;

pub mod page_partition;
pub mod page_holders;
pub mod tlb_safety;

pub use page_partition::*;
pub use page_holders::*;
pub use tlb_safety::*;

verus! {
global size_of usize == 8;
}
