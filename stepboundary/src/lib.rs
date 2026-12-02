//! Step-boundary framing for the concurrent kernel model (`KernelK`).
//!
//! Production boundary checks establish R (`other_threads_holdings_kept`) from the actor's
//! section origin to its state before interleaving. T composes successive R steps of that actor.
//! F yields the original framing for a distinct observer aligned at the first of two invariant
//! endpoints. A returning boundary with an identity kernel transition leaves that state unchanged.
//! A return that allows other actors to progress starts the next section at the returned state.
//! The fourteen environment lemmas compose via `kernel_step_boundary_framing_trans`, which requires
//! the observer's own CPU lock when its valid CPU is `InStep` at the initial endpoint.
//!
//! The instruction-to-model reduction and the primitive, hardware, and boot glue remain trusted.
//! Public `KernelK` fields make the mutation inventory a convention. Compiler enforcement would
//! require private fields, read-only accessors, and verified mutation entry points.

mod framing;
pub use veriflat_kernel_core::kernel::step_boundary_transitivity::*;
pub mod shared_readers;

pub use framing::*;

pub mod unlocked_map_membership;
pub mod process_retire;
pub mod allocator_quota;

pub mod ancestor_ghost;
pub mod named_lock_primitives;
pub mod nested_named_locks;
pub mod locked_map_membership;
pub mod retype_writebacks;
pub mod actor_writebacks;
pub mod pagetable_backup_writeback;
pub mod named_payload_carry;
pub mod unlocked_map_membership_carry;
pub mod unlocked_cpu_carry;
pub mod thread_state_writebacks;
pub mod thread_quota_writebacks;
pub mod page_payload_writebacks;
pub mod thread_nested_writebacks;
pub mod cpu_transition_writebacks;
pub mod queue_writebacks;
pub mod rooted_payload_writebacks;
pub mod rooted_nested_calls;
pub mod rooted_cpuset_writebacks;
pub mod rooted_page_transitions;
pub mod modeled_iommu_writebacks;
pub mod raw_iommu_payload_writebacks;
pub mod modeled_ghost_writebacks;
pub mod modeled_page_permission_writebacks;
pub mod modeled_pt_lower_writebacks;
pub mod modeled_cpu_wake;
pub mod pcid_allocator_writebacks;
pub mod pci_bar_writeback;

mod raw_pagetable_exclusive_writebacks;
mod raw_pagetable_window_stale_writeback;
mod raw_pagetable_retirement_writeback;
mod raw_pagetable_publication_writeback;
mod raw_pagetable_retire_cut;
mod raw_pagetable_directory_writebacks;
mod raw_pagetable_exclusive_retire_writebacks;
mod raw_pagetable_exclusive_partial_writebacks;
mod raw_pagetable_exclusive_partial_writebacks_eof;
mod raw_pagetable_clear_4k_present_writeback;
mod raw_pagetable_clear_2m_present_writeback;
mod raw_pagetable_hide_l1_owner_writeback;
mod raw_pagetable_unlink_hidden_l1_writeback;
mod raw_pagetable_unlink_hidden_l3_l1_writeback;
mod raw_pagetable_exclusive_hide_l3_owner_writeback;
mod raw_pagetable_unmap_4k_writeback;
mod raw_pagetable_unmap_2m_writeback;
mod raw_pagetable_shared_retire_writebacks;
mod raw_pagetable_shared_writebacks;
mod remaining_owner_writebacks;
mod raw_pagetable_exclusive_insert_writebacks;
mod raw_pagetable_l3_writebacks;
mod raw_pagetable_l3_hide_writeback;

mod iotlb_anchor_checkpoint;
