//! Section atomicity: an interleaving of well-phased lock sections is equivalent to a serial one.
//!
//! # 1. What the theorems state
//!
//! The model (`model.rs`) is a generic section state `SectionState<O, V>`: a map from object ids to cells, each the
//! non-ghost image of one lock cell (its payload with read-only data, its holder as the kernel's own `RwLockState`,
//! and its kill mark or dynamic owner as `LockControl`), plus the hardware cr3/pcid word of each cpu. A step is one
//! primitive of one cpu: an acquire, a refused acquire, a release, a downgrade, a mark or unmark, a read or write of a
//! cell, an insert or remove, a word load or store, or one of the no-ops `Ghost`, `Boundary` and `Env`. `step_enabled`
//! states what a step needs (a lock that permits an acquire; for an access, a hold of the object or a write hold of
//! its parent, P2 of Methodology.md), `step_apply` its deterministic effect, `step_observes` what it returns to exec
//! code, and `mover` its class.
//!
//! A trace (`trace.rs`) is a sequence of `(cpu, step)` pairs, and `trace_valid` says every step is enabled in the
//! state the earlier steps produce. A cpu's steps split into sections after each `Boundary`, and a section commits at
//! its first left or non-mover step. `serialize` reorders a trace stably by the commit position of each step's
//! section, and `serial` says every section occupies one contiguous range. Two traces are equivalent
//! (`traces_equivalent`) when every cpu runs the same steps and each step observes the same value in both; a refused
//! acquire carries its observation in its label, which enabledness checks. Exec code gets shared state only through
//! these observations, so equal observations give equal exec actions (the Claim of Methodology.md "Why sections are
//! atomic").
//!
//! `well_phased_valid_trace_implies_serialization_valid_serial_and_equivalent` (`reduction.rs`) states that the
//! serialization of a trace is valid, serial and equivalent to the trace, and ends in the same state. It mechanizes,
//! over the model, the reduction step that Methodology.md leaves as prose (O4). Its `requires` clauses and how each is
//! discharged:
//! - `trace_valid(st0, t)`: **Verified** per step by the refinement lemmas of `refine.rs`, one per primitive contract.
//!   Each takes the primitive's `*_ensures` spec or inline clauses verbatim and concludes that the step is enabled in
//!   a state whose cell is the image of the old cell, and that applying it gives the image of the new one. Premises
//!   that the contract does not state come from the call sites, which each lemma's doc comment names, e.g., the
//!   table's hold for a window acquire (`lock_window`). That every exec access to shared state is one of these
//!   primitives is **Argued** (section 3 (a)). The primitives without a lemma and the contract gaps are listed in the
//!   header of `refine.rs`; the O1 readers among them are **TCB** (g).
//! - `hierarchy_wf(st0)`, a cpu that holds a window holds its table: **Verified** in the kernel by
//!   `pagetable_window_holders_hold_pagetable` (`src/kernel/memory_management/pagetable_map_spec.rs`), a clause of
//!   `KernelK::subsystems_inv` and hence of `inv`. It relates the two lock words directly, so
//!   `typed_lock_maps_aligned` is not needed. Its image in the section state is **Argued**, since
//!   `kernel_k_to_section_state` is not defined. Every enabled step keeps `hierarchy_wf`
//!   (`step_enabled_and_hierarchy_wf_implies_hierarchy_wf_after`, **Verified**), from the premise of the window
//!   acquire lemma and the window clauses of `wunlock_pagetable` and `runlock_pagetable`.
//! - `well_phased(t, cpu)` for every cpu: **Verified** by the `LocalContext` phase token, except at the sites below.
//!   Every acquire, with or without a mark, every refused acquire and every word load requires `Acquire`
//!   (`wlock_requires`; `l2_entry_lock` and `TrustedAtomicUsize::load` directly). Every left or non-mover step but
//!   `downgrade` ends `Acquire` or requires `Release`: a release, a successful `try_wlock_and_mark_kill` and a word
//!   load end it (Methodology.md P3), and `mark_kill` and a word store require `Release`. Hence after a section's
//!   commit come only left and both movers, `unkill`, and word stores. A word store under no needflush entry is a
//!   non-mover; in `block_current`, which requires `Acquire` at entry, it is the commit. The token does not stop an
//!   acquire after `downgrade`, a left mover that keeps `Acquire`; that none follows is **Argued** for its four call
//!   sites (section 3 (c)). The one section with `unkill` and the other uncovered store, that of
//!   `ipi_remote_running_to_idle`, is not well phased in the model; its atomicity is **Argued** in section 3 (d).
//! - `inverted_pairs_satisfy_swap_premises(t)`: **Argued**. Every pair of steps of two cpus whose sections the
//!   serialization reorders is none of the reported cells of `movers.rs`; section 3 (b) gives the kernel fact behind
//!   each cell. The word cells rest on **TCB** (e) and the unkill cell on **TCB** (c).
//!
//! `serial_valid_trace_implies_held_cells_unchanged_across_other_sections` (the rely) states that over a stretch of a
//! valid trace with no step of `cpu`, a cell `cpu` holds at the start stays held and keeps its value. The whole cell,
//! lock word and control included, stays unchanged only under a write hold, since other readers join and leave a
//! read-held cell. It requires `hierarchy_wf(st0)` and `trace_valid` but not `serial`; applied to `serialize(t)`, it
//! covers the stretch between two sections of one cpu.
//!
//! `every_section_preserves_implies_holds_at_every_section_start` (the guarantee) states that a property that holds of
//! `st0` and that every section's run preserves holds at the start of every section and at the end. A section here is
//! a maximal range of one commit position, which in a serial trace such as `serialize(t)` is one section.
//!
//! What this discharges. Deadlockfree's TCB (a), step atomicity, and pagesafety's premise that
//! `kernel_step_boundary_raw` hands each cpu a state that satisfies `inv` both assume that each section runs as one
//! transition of one shared state. For a trace that meets the four `requires`, the theorem gives an equivalent serial
//! trace with the same final state. On that trace the guarantee carries any property of the section state that every
//! section preserves to every section start, and the rely gives the held-cell part of `kernel_step_boundary_framing`.
//! Instant alignment also holds in the model: every hold is a field of the one state, and no step changes another
//! cpu's hold (`step_enabled_implies_other_holds_unchanged`), so a spinning cpu keeps what it held. Still assumed:
//! that the kernel's run is such a trace (TCB (a), (b), section 3); that each section preserves `inv`, which the
//! kernel proves on `KernelK` and this crate does not restate on the section state; and the parts of `inv` and of the
//! boundary frame over ghost and hardware state, which the section state leaves out (section 3 (a), TCB (f)).
//! `kernel_step_boundary_raw` stays external_body in the kernel: this crate argues for its contract but does not
//! replace it.
//!
//! # 2. TCB
//!
//! - (a) P1: `locking_thread()` and `control()` mirror the physical lock word (the external_body words of
//!   `src/locks/lock_inner_t.rs` and the window lock bits of `src/pagetable_concurrent/l2_entry_lock_t.rs`), and the
//!   CAS and release stores order each object's accesses. The model has an acquire step only in a state whose lock
//!   permits it; the spin is not a step.
//! - (b) The external_body accessors implement the contracts that the refinement lemmas take verbatim:
//!   `LockCell::borrow` and `borrow_mut` (`src/locks/lock_cell.rs`), the window primitives of `l2_entry_lock_t.rs`,
//!   and `TrustedAtomicUsize` (`src/cpu/cpu_hw_cr3_pcid_cells_t.rs`), whose `load` and `store` the word lemmas reach
//!   through `AtomicPcidCr3`.
//! - (c) The IPI protocol (deadlockfree TCB (d)) orders a cpu's last refused `wlock_unless_killed` of itself at step
//!   entry (`wlock_own_cpu_enter_step`) before its killer's `unkill`: the cell `refusals_kept` of `movers.rs`.
//! - (d) A `DepthConflict` refusal is reported only when, at the instant of the attempt, the container is write-held
//!   by a live dynamic owner shallower than the request; the model treats the refusal as state-free and the liveness
//!   crate assumes this fact as a witness hypothesis.
//! - (e) The cr3/pcid word: a store that leaves a PCID (`block_current`, the running-to-idle IPI) may give a flusher a
//!   stale word and one spurious flush, so that flusher's load is not equivalent in the strict sense.
//! - (f) Hardware events inside sections (trap events, TLB and IOTLB fills, user stores, DMA): the model has them only
//!   as the no-op `Env` step between two steps (Phase 4).
//! - (g) The O1 readers `get_entry_l2`, `get_entry_2m_l2`, `get_entry_l1`, `get_nonempty_entry_l1`,
//!   `get_l2_entry_word` and `get_l2_entry_word_write_held` (`src/pagetable_concurrent/pagetable_concurrent_util.rs`):
//!   their `requires` names no hold of the window they read, so they have no refinement lemma. That each caller holds
//!   the table in Write mode or the window's lock is covered by convention and a hand audit only (Methodology.md O1).
//!
//! # 3. Argued
//!
//! - (a) The model matches the code. Exec code reaches a lock cell only through accessors that require its lock (P2,
//!   checked in the kernel), and the other fields of `KernelK` are covered field by field in Methodology.md "Coverage
//!   of `KernelK`". A primitive borrows one cell through `&mut KernelK` and leaves every other cell unchanged (the
//!   `&mut KernelK` aliasing argument), which each lemma's conclusion `st.with_cell(obj, ..)` presumes. Ghost and
//!   tracked state (`view_ghost`, `is_init`, `LocalContext` and its typed maps, `total_free_pages`, the ghost hardware
//!   models) is erased, so it changes no observation; its updates are `Ghost` steps, and it is defined on the serial
//!   run (Methodology.md "Ghost state"). Not mechanized: the projection `kernel_k_to_section_state`, and the creation
//!   and reclaim of an L2 page, which add and remove its windows and which no lemma maps to `Insert` or `Remove`. Of
//!   the primitives without a lemma, `borrow_rodata` and `UnLockedMap::borrow` read data that does not change while
//!   the object lives; `UnLockedMap::insert_with_perm` publishes free cells of a new container (scheduler, allocators,
//!   offline flags), which the model's `Insert` does not allow; and the L1 moves (`l2_entry_take_l1`,
//!   `l2_entry_put_l1` and their `_unlocked` variants, external_body proof functions) change `l1()`, which the
//!   window's value includes, so they are window writes without a lemma, the `_unlocked` ones under a table write hold
//!   that their `requires` does not state. Two lemmas take a premise that no contract states:
//!   `unkill_ensures_implies_unkill_step` the cell's control and value after `LockedArray::unkill` (a cpu lock has no
//!   dynamic owner, so `!being_killed()` leaves only `Clear`), and `mark_kill_ensures_implies_mark_kill_step` the
//!   killer, taken from the post-state.
//! - (b) The reported cells of `movers.rs` do not occur inverted in kernel traces:
//!   - Two word stores to one word: every store to cpu `w`'s word is made by a write holder of cpu `w`
//!     (`block_current`, `switch_to_thread`, `ipi_remote_running_to_idle`), so that lock orders their sections.
//!   - A covered word load and a store to the same word under another entry or none: the flusher case. A store that
//!     enters a PCID runs under the needflush entry that a flusher of that PCID holds when it loads; a store that
//!     leaves a PCID is TCB (e).
//!   - `Remove(o)`, then `Insert(o)`: ids are page addresses, and the page returns to the allocator only by the
//!     remover's allocator release, hence after its commit; the inserter pops it under that allocator's lock, so its
//!     section commits later.
//!   - A covered access to window `w`, then `Remove(w)` of the free `w`: only `UnLockedMap::remove_with_perm` removes
//!     a free object, on the scheduler, allocators and offline-flag table of a container that kill_container retires
//!     (`syscall_kill_container_retire_objects.rs`), which no other cpu can reach; windows are never removed free.
//!   - `Insert(o)`, then a refused acquire of `o`: a new object is born write-held and reachable only through cells
//!     its inserter write-holds (Methodology.md "Mark and retype are both Release operations"), so another cpu learns
//!     its id only after the inserter's commit.
//!   - A refused acquire of `o`, then `Remove(o)`: the refuser reaches `o` through a cell it holds until its commit,
//!     and the remover clears every pointer to `o` under that cell's lock before it removes `o` (Methodology.md
//!     "Temporal safety of pointers"), so the remover commits later; a free removal is the case above.
//!   - `Release(o)`, then `Remove(o)` by another cpu: a remover that write-holds `o` acquired it after the release and
//!     before its own commit, so it commits later; a free removal is the case above.
//!   - A refused `wlock_unless_killed` of cpu `o`, then `Unkill(o)`: TCB (c).
//! - (c) The four callers of `downgrade_pagetable` (`syscall_mmap_2m_fill_enter.rs`, `syscall_mmap_4k_fill_enter.rs`,
//!   `syscall_ipc_pages_prepare.rs`, `syscall_ipc_share_caller_4k_fill.rs`) acquire nothing after the downgrade: the
//!   two mmap sites downgrade after `enter_kernel_view_release_preserving_lock_alignments`, and the two IPC sites
//!   downgrade in `Acquire` and enter `Release` right after (audit of 2026-12-04).
//! - (d) `ipi_remote_running_to_idle` (`src/cpu/cpu_def.rs`, called by `kill_running_victim_cpu_to_idle`) marks the
//!   target cpu (`MarkKill`, the commit), stores the target's word under no needflush entry (a non-mover without a
//!   lemma) and then clears the mark (`Unkill`, a right mover), so the section is not well phased and the theorem does
//!   not cover it as stated. All three steps act on the target's cell or word while the killer write-holds the target
//!   cpu: the mark is visible only to a refused acquire of that cpu, which only the target makes and TCB (c) orders,
//!   and the store only to a flusher's load, TCB (e).
//! - (e) Phase 4 would give `Env` footprints and place hardware events inside sections. A TLB or IOTLB fill must
//!   commute with the section it lands in, which needs every TLB fact a section carries to be stable under fills of
//!   present entries (O3), and no section may read or write memory that a pending user store or DMA request can reach
//!   (O2).
//!
//! # 4. Mover table
//!
//! The mover table and the reported cells are in the header of `movers.rs`.
#![feature(adt_const_params)]

use vstd::prelude::*;

use veriflat_kernel_core::*;

pub mod model;
pub mod trace;
pub mod movers;
pub mod refine;
pub mod reduction;

pub use model::*;
pub use trace::*;

verus! {
global size_of usize == 8;
}
