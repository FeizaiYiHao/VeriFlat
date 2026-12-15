//! User-memory model: physical memory and per-cpu store buffers around the kernel's user-visible steps, and noninterference
//! over them.
//!
//! The machine. A `MemState` is the user state `KernelU` of the kernel, a total map from physical byte addresses to bytes
//! (`mem`), and one FIFO store buffer per cpu (`bufs`, oldest first); store buffers and memory are top-level components, not
//! part of a cpu record. A step `mem_step(old, new, label, cpu)` is one of
//! - `Kernel { label }`: `labeled_step(label, old.u, new.u, cpu)` of the noninterference crate; the buffers of the drain set
//!   (`drained`) are written to memory in some interleaving that keeps each cpu's own order, oldest first, and fixes none
//!   between cpus (`drain_order`; increasing cpu id is one, `increasing_cpu_drain_implies_kernel_mem_step`), and emptied; at
//!   the three mmap leaf steps (`Mmap4kLeaf`, `Mmap2mLeaf`, `Mmap1gLeaf`) the frame of the installed leaf is then zeroed. The
//!   drain set is empty for the eight hardware labels (trap enter, return, divert, register and return-value writes, CPU and
//!   IOMMU TLB fills, context cache fills); for every other label it is the acting cpu together with every other cpu whose
//!   TLB under its current PCID, mode (`op`), or current process the step changes (`cpu_current_tlb_kept`).
//! - `StoreIssued { s }`: a cpu in user mode buffers a store through a writable translation of its current process's PCID,
//!   which keys a TLB of that cpu.
//! - `StoreCommitted`: the oldest store of a cpu's buffer is written to memory and leaves the buffer.
//! - `Load { .. }`: a cpu in user mode reads through a translation of its current process's PCID; each byte is the youngest
//!   buffered store of that cpu covering it, else memory. Nothing changes.
//! - `DmaWritten { .. }`: a device writes arbitrary bytes through a writable 4K IOTLB entry of its domain, which the IOTLB
//!   holds, in one step.
//! The user and device steps leave `u` unchanged.
//!
//! Hypotheses. The model is the machine above under the following hardware rules, which its definition encodes and which are
//! assumed, not proved:
//! - H1: every kernel-label step executes a LOCKed or serializing instruction on its cpu before any user-visible effect, so
//!   the acting cpu's buffer is drained.
//! - H2: a kernel step changes a remote cpu's TLB under its current PCID, mode, or current process only through an interrupt
//!   to that cpu, whose delivery drains that cpu's buffer. Marking a non-current PCID of a remote cpu for a flush touches no
//!   hardware of that cpu; U then shows that key empty, which does not drain.
//! - H3: buffers are FIFO; loads forward from the youngest matching store; `syscall`, `sysret`, and TLB fills do not drain.
//! - H4: every device write lands while the IOTLB entry translating it is present (VT-d drains on invalidation).
//! - H5: the kernel writes user memory only by zeroing at the three mmap leaf steps.
//! - H7: every state satisfies the user-level well-formedness the other proof crates assume (`kernel_u_ownership_wf`) and
//!   `kernel_u_current_tlb_matches_present_wf` (a cpu's TLB under its current process's PCID agrees with every present leaf
//!   of that process's table), and buffers start empty. Both hold in the user projection of every kernel state satisfying
//!   the kernel invariant: `kernel_wf_implies_u_ownership_wf` and `kernel_inv_implies_u_current_tlb_matches_present_wf` of
//!   the user-level facts crate (`noninterference/u_facts`); so do `kernel_u_iotlb_matches_present_wf` and
//!   `kernel_u_iotlb_domain_attached_wf`, which the noninterference steps also take.
//! From H7 a CPU TLB fill under a non-default PCID never replaces a translation that TLB already caches with a different one
//! (`current_tlb_matches_present_implies_fill_keeps_cached_translations`).
//!
//! Proved (`invariant`): `store_buffers_covered`, every buffered store is covered by a writable translation of its cpu's
//! current process's PCID and that cpu is neither inside a kernel step nor off, holds at every index of every behaviour
//! from empty buffers; so every commit and drain writes only inside the frame its writer's own writable translation names,
//! every device write only inside a frame a writable IOTLB entry of its domain names, and a cpu inside a kernel step or off
//! has an empty buffer. Every byte that changes across a step changes by a commit or drain of such a store, by a device
//! write, or by the zeroing of an mmap leaf step, and right after an mmap leaf step the installed frame is all zero. The
//! per-label fact that a kernel step keeps the PCID of every process alive before and after it is proved from the step
//! specifications (`pcid`). In the user projection of a kernel satisfying the kernel invariant (`mapped`), every pending
//! store targets a frame that a leaf of its writer's page table maps at the store's VA (a BAR page, or a page in the mapped
//! state of the store's size listing that table and VA), and every device write targets a Mapped4k page listing the
//! domain's IOMMU table and the IOVA.
//!
//! Noninterference over memory (`ni`). The memory view `mem_domain_view(st, root)` of a domain is its `domain_view`, the
//! store buffer of each of its cpus, and every physical byte that a 4K, 2M, or 1G page-table leaf or 4K IOMMU-table leaf of
//! one of its processes maps (`domain_maps_byte`); TLBs are not in the view. A step of cpu `c` of `x` toward `y` is taken
//! under `mem_ni_step`: the user-level facts `kernel_u_ownership_wf` (both states), `kernel_u_current_tlb_matches_present_wf`,
//! `kernel_u_iotlb_matches_present_wf`, `kernel_u_iotlb_domain_attached_wf`, `kernel_u_off_cpu_tlb_empty_wf` (an Off cpu shows
//! no TLB entry under a non-default PCID), and `kernel_u_cpu_tlb_keys_valid_wf` (the TLB map is keyed by the valid pairs), all
//! proved from the kernel invariant in `noninterference/u_facts` (the leaf alignment `kernel_u_leaf_addr_aligned_wf` follows
//! from the first), the per-state premise `kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf` (stated in `u_facts`, not proved,
//! below), `store_buffers_covered` (proved above), the step itself, its attribution to `x` (`mem_step_in_domain`: a fill of
//! any domain, a device write of a DID whose anchor owner is a process of `x`, any other step of a cpu of `x`), and the
//! honest-peer conditions (`ni_honest_peer`). That a kernel step of `x` drains no buffer holding stores of a cpu outside `x`
//! but its own (`drains_within_domain`) is proved for every label (`drain`): a step of `x` changes the TLB under the current
//! PCID, the mode, or the current process of no other cpu outside `x` unless that cpu is inside a kernel step or off, and
//! such a cpu has an empty buffer (`store_buffers_covered`); the kill TLB clear changes a key of a cpu inside a kernel step or
//! running the kill target, whose container lies in the killer's domain, or empties a key that is not its cpu's current one.
//! The IOTLB invariant (`iotlb`): `iotlb_translations_outside(u, x, y)`, no 4K IOTLB translation of a DID of `x`, present in
//! its table or removed and not yet invalidated, names a byte `y` maps. It is assumed for the first state of a trace, both
//! ways, and proved kept by every step (`step_facts_implies_iotlb_translations_outside`, with the per-label facts of
//! `iotlb_steps`): a fill and an IOTLB flush add only present leaves of the anchor owner's table, which isolation keeps off
//! `y`; a PCI handover, claim, attach, or release changes the owner of no DID that still caches a translation
//! (`kernel_u_iotlb_domain_attached_wf`); an mmap step maps a frame no IOTLB translation names, a BAR map a BAR page, which no
//! IOTLB translation names, and an IOMMU map or a share inside the domain a frame the domain already maps. A 4K share from
//! outside the receiving domain is the one step that needs a condition: the honest-peer clause `share_4k_frame_outside_iotlb`.
//! The CPU TLB invariant (`cpu_tlb`): `cpu_translations_outside(u, x, y)`, no translation that a cpu of `x` shows under a
//! non-default PCID names a byte `y` maps. U shows a key only while the cpu may still use it (a key marked for a flush that is
//! not the cpu's current one shows empty), so this covers every translation a store of a cpu of `x` can use, current PCID or
//! not. It is assumed for the first state of a trace, both ways, and proved kept by every step
//! (`step_facts_implies_cpu_translations_outside`, with the per-label facts of `cpu_tlb_steps` and `cpu_tlb_special`): a fill,
//! a flushed incoming key of a switch, and a per-address flush's refill add only present leaves of the cpu's current
//! process, which isolation keeps off `y`; the other switch-like steps, a cpu going off, and every whole-PCID flush (the kill
//! flush included) only keep, empty, or replace by present leaves a key; a cpu changes container only inside the stepping
//! domain (kill-container move) or while Off (IPC and new-container handover), and an Off cpu shows nothing; an mmap step maps
//! a frame no shown translation overlaps (`kernel_u_no_usable_translation_overlaps_frame`); a BAR map maps a BAR page of a
//! function the stepping process owns, which no cpu outside its domain shows (the BAR-owner premise); an IOMMU map or a share
//! inside the domain maps a frame the domain already maps. A 4K share from outside the receiving domain needs the honest-peer
//! clause `share_4k_frame_outside_cpu_tlbs`.
//! Theorems: `mem_step_implies_view_kept_and_isolated` (a step of `x` keeps `isolated(x, y)`, the IOTLB and CPU TLB invariants
//! both ways, and the memory view of `y`), `third_domain_mem_step_implies_views_kept_and_isolated`, `mem_trace_ni_at` (traces
//! of two domains), `pairwise_isolated_domains_mem_trace_implies_isolated_and_view_unchanged`, and
//! `equal_mem_views_implies_equal_load_value` (equal memory views give equal loads through a translation of a leaf the
//! loading process has; loads through translations removed from the table are not covered).
//!
//! Not proved:
//! - The IOTLB and CPU TLB invariants on the first state of a trace. Either can fail there although `isolated` holds: if `x`
//!   and `y` shared a page `F` and `x` unmapped it, a device or a cpu of `x` may still hold a translation to `F` until the
//!   unmap's IOTLB invalidation or TLB flush finishes. For users: start the trace once every unmap, kill, or exit of either
//!   domain has finished flushing.
//! - The honest-peer conditions `share_4k_frame_outside_iotlb` and `share_4k_frame_outside_cpu_tlbs` on a 4K share into `y`
//!   from a process outside `y` (an IPC pages transfer): the shared frame is named by no IOTLB translation of a DID of `x` and
//!   by no translation a cpu of `x` shows. Without them a third party `w` that maps a page `F` of `x` could hand `F` to `y`
//!   while a device or cpu of `x` can still write it through a removed, not yet flushed translation. For users: a third party
//!   may hand a page to the other domain only once the first domain's unmap, kill, or exit has finished flushing (IOTLB
//!   invalidation and TLB flush).
//! - `kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf`, taken at every state: a translation a cpu shows under a non-default
//!   PCID that overlaps a BAR page names a BAR page of a function owned by a live process of the cpu's container. It holds of
//!   the kernel but does not follow from the current kernel invariant: an entry cached from an IO leaf of a table that a kill
//!   or thread exit has hidden (L4 entries hidden, flush not yet done) is tied to the table's PCI function array by no
//!   invariant (`pagetable_pci_mappings_wf` records only leaves that resolve). The BAR map exits (`MapPciBar4kExit`,
//!   `MapPciBar2mExit`) use it.
//! - The hardware hypotheses above; that loads return any particular value beyond the forwarding rule and the load theorem;
//!   anything about IOMMU translations other than the IOTLB entry a device write uses; the zero-fill of pages other than mmap
//!   leaves.
//!
//! Relation to the kernel. The kernel's four pending-write events change no U state (`kernel_k_*_implies_u_unchanged` in
//! `src/kernel/kernel_step_wrappers/env_steps.rs`). Main's `KernelK` now carries its own ghost pending-store and pending-DMA
//! sets with the safety theorem `kernel_inv_implies_pending_writes_target_mapped_or_bar_pages`; this crate's `bufs` is a
//! separate, richer model (FIFO buffers with bytes) that no theorem connects to the kernel's sets. H1, H2, and H4 correspond
//! to the trusted ensures of the kernel's `enter_step`, of its remote flushes and running-to-idle IPI, and of its IOTLB
//! invalidations.
#![feature(adt_const_params)]

use vstd::prelude::*;

use veriflat_kernel_core::*;
use veriflat_u_facts::*;
use veriflat_noninterference::{StepLabel, labeled_step};

pub mod state;
pub mod step;
pub mod pcid;
pub mod invariant;
pub mod mapped;
pub mod ni;
pub mod drain;
pub mod iotlb;
pub mod iotlb_steps;
pub mod iotlb_special;
pub mod cpu_tlb;
pub mod cpu_tlb_special;
pub mod cpu_tlb_steps;

pub use state::*;
// The kernel's own `PendingStore` (main's ghost store buffers) also comes in through `veriflat_kernel_core::*`; this crate means its own.
pub use state::PendingStore;
pub use step::*;

verus! {
global size_of usize == 8;
}
