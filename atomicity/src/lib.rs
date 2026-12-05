//! Section atomicity: an interleaving of well-phased lock sections is equivalent to a serial one.
//!
//! # 1. What the theorems state
//!
//! The model (`model.rs`, `trace.rs`) is a generic section state with a deterministic step function, mover classes,
//! footprints, traces and their serialization. Phase 2 adds the commutation lemmas and the refinement of each lock
//! primitive's contract to a model step; Phase 3 adds the reduction theorem and its corollaries, and fills this section.
//!
//! # 2. TCB
//!
//! - (a) P1: the lock words mirror `locking_thread()` and `control()`, and the CAS and release stores order each object's
//!   accesses.
//! - (b) The model matches the code: every exec access to shared state goes through a primitive that refines to a model
//!   step, and the `&mut KernelK` aliasing argument holds.
//! - (c) The IPI protocol orders a cpu's last refused `wlock_unless_killed` of itself before its killer's `unkill`.
//! - (d) A `DepthConflict` refusal is reported only when, at the instant of the attempt, the container is write-held by
//!   a live dynamic owner shallower than the request; the model treats the refusal as state-free and the liveness
//!   crate assumes this fact as a witness hypothesis.
//! - (e) The cr3/pcid word: a store that leaves a PCID may give a flusher a stale word and one spurious flush.
//! - (f) Hardware events inside sections (Phase 4).
//!
//! # 3. Argued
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
