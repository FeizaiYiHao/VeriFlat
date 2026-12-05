# Section atomicity

This crate mechanizes the argument that the kernel proof rests on: an
interleaved run of the kernel is equivalent to a run in which every lock
section executes alone, at its commit point. The argument is Lipton's
reduction for two-phase sections, plus rely-guarantee reasoning between the
sections of one syscall. Methodology.md on `main` states it in prose ("Why
sections are atomic"); `src/lib.rs` is the handoff record for this crate.

## What was unchecked

The kernel verifies each section against a snapshot of `KernelK` and lets
the trusted boundary `kernel_step_boundary_raw` stitch sections together.
Three things stood between that and a statement about interleaved runs:

- the reduction itself: that a section shaped as acquires, one step that ends
  the `Acquire` phase, and releases can be slid to one point without
  changing what any CPU observes;
- the mover class of each kernel primitive, in particular of the dynamic
  container locks, the kill marks, the needflush-covered cr3/pcid words, and
  object insertion and removal;
- the link between the kernel's contracts and whatever model the reduction
  is proved on.

## Design

The proof has two layers.

The abstract layer is a section state `SectionState<O, V>`: a map from
object ids to cells, each the non-ghost image of one lock cell (payload,
holder as the kernel's own `RwLockState`, kill mark or dynamic owner as
`LockControl`), plus one hardware word per CPU. A step `SectionStep<O, V>`
is one primitive of one CPU; there are 16 kinds. `step_enabled` says when a
step is allowed, `step_apply` is a plain function from state to state,
`step_observes` is what the step returns to exec code, and `mover` is the
claimed class. The lock discipline lives in `step_enabled`: a write acquire
needs the lock free, an access needs a hold of the object or a write hold of
its parent, a release needs that no child is held.

The refinement layer is one lemma per primitive contract, with the
kernel's `*_ensures` spec as a verbatim premise, concluding that the step is
enabled on the image of the old cell and produces the image of the new one.

Two facts of the kernel forced this shape. The views of `KernelK` are closed,
so a spec cannot construct a new `KernelK`; the serial trace has to be built
on a state with a deterministic `step_apply`. The repository rule forbids
`exists` and `choose`, so the serialization is a stable insertion sort by
commit position, and the invariant that the sorted trace is valid and
equivalent is carried through each adjacent swap.

## Files

- `src/model.rs`: `SectionCell`, `SectionState`, `CoveredBy` (the window
  to table parent relation), `Refusal`, `SectionStep`, `Mover`, `mover`,
  the hold predicates `held_by`, `read_covered`, `write_covered`,
  `no_child_held_by`, `hierarchy_wf`, and `step_enabled`, `step_apply`,
  `step_observes`, `footprint`.
- `src/trace.rs`: `Trace`, `trace_states`, `trace_valid`, `sections`,
  `commit_index`, `section_well_phased`, `well_phased`, `commit_position`,
  `insert_by_key`, `sort_by_key`, `serialize`, `serial`,
  `cpu_observations`, `traces_equivalent`.
- `src/movers.rs` (26 proof functions): the mover table in its header, the
  framing lemma `step_enabled_implies_other_holds_unchanged`, the
  preservation lemma
  `step_enabled_and_hierarchy_wf_implies_hierarchy_wf_after`, 22 rows
  `<kind>_then_other_cpu_step_implies_swap_equivalent` and
  `other_cpu_step_then_<kind>_implies_swap_equivalent`, and the two dispatch
  lemmas `right_mover_then_other_cpu_step_implies_swap_equivalent` and
  `other_cpu_step_then_left_mover_implies_swap_equivalent`. The header lists
  the reported cells: the pairs that do not commute in the model.
- `src/refine.rs` (23 proof functions): `impl CoveredBy for KernelObjId`,
  `KernelObjValue`, `lock_image`, `window_image`, `kernel_k_cell`, and the
  lemmas `<contract>_implies_<step>`, e.g.,
  `wlock_ensures_implies_acquire_write_step`,
  `dynamic_wlock_ensures_implies_acquire_or_refused_step`,
  `trusted_atomic_load_ensures_implies_word_load_step`. The header lists
  the primitives without a lemma and the contract gaps.
- `src/reduction.rs` (56 proof functions): the keyed trace, the invariant
  `keyed_trace_reduces`, the swap lemma
  `adjacent_inverted_pair_implies_swap_valid_and_equivalent`, the theorem
  `well_phased_valid_trace_implies_serialization_valid_serial_and_equivalent`,
  and the corollaries
  `serial_valid_trace_implies_held_cells_unchanged_across_other_sections`
  (the rely) and
  `every_section_preserves_implies_holds_at_every_section_start` (the
  guarantee).
- `src/lib.rs`: the handoff record: what the theorems state, how each
  hypothesis is discharged, the TCB, and what is argued by hand.

The last run of the crate, #35136, verified 119 items with 0 errors.

## The theorem

For a trace of model steps from a state `st0`, if

1. every step is enabled in the state the earlier steps produce
   (`trace_valid`),
2. a CPU that holds a window holds its table (`hierarchy_wf(st0)`),
3. every CPU's sections are two-phase: right or both movers before the
   commit, left or both movers after it (`well_phased`), and
4. no pair of steps that the serialization reorders is one of the reported
   cells (`inverted_pairs_satisfy_swap_premises`),

then the trace sorted by commit position is valid, serial, ends in the same
state, and gives every CPU the same sequence of observations. Hypothesis 1
is discharged per step by the refinement lemmas; that every exec access is
one of those primitives is argued. Hypothesis 2 is a clause of `KernelK::inv`
(`pagetable_window_holders_hold_pagetable`), and every enabled step keeps it.
Hypothesis 3 is enforced by the `LocalContext` phase token, except after
`downgrade` (its four call sites are audited) and in
`ipi_remote_running_to_idle`, whose section is not two-phase and is argued
separately. Hypothesis 4 is argued cell by cell from kernel facts, with two
cells resting on TCB items: the cr3/pcid store that leaves a PCID and the
IPI protocol. `src/lib.rs` §1 to §3 has the full account.

## How it was done

The work ran in phases, each with an approval gate:

1. setup of the crate as its own Cargo workspace, modeled on `deadlockfree/`;
2. a written proposal of the step model, including the kernel primitive
   behind each step kind and the hypotheses the proof would take;
3. the mover table, one commutation lemma per row;
4. the reduction theorem and the two corollaries;
5. the handoff record in `src/lib.rs` and the update of Methodology.md.

Every new lemma, framing spec, and model change was approved by name and
statement before it was written; lemma names state what implies what. No
`exists`, `choose`, `assert forall`, `assume`, `external_body`, or
`spinoff_prover` appears in the crate.

The mover proofs forced six tightenings of the model, each approved:
an acquire or insert of an object with a parent requires the parent held;
a release or remove requires that the CPU holds no child; the invariant
`hierarchy_wf` ties the two and is preserved by every step; a read or write
requires the object present; a dynamic release requires the container
unmarked; and an acquire's control label is never `Killed`. One framing
lemma was approved, `step_enabled_implies_other_holds_unchanged`: a step
changes no hold of another CPU and no hold outside its footprint.

## The DepthConflict finding

The mechanization found that an acquire is not a right mover against a
`DepthConflict` refusal of a dynamic container lock. The refusal observes the
holder at the instant of the attempt, and that holder may have acquired after
the refusing syscall entered. The result specs on `main` made the error a
function of the syscall's entry state, which an interleaving can falsify.

Commit 2c794886 on `main` fixes the specs. The `DepthConflict` arm of
`dynamic_wlock_ensures` and of `wlock_container_unless_killed` no longer
states the holder in the pre-state; it states that the reported owner is
never `High`, and `dynamic_wlock` requires `requested != High`, so the
root-process arm of `thread_exit` stays unreachable. Nine
`*_syscall_result` functions lose their conflict branch, and each affected
syscall entry, `new_container` included, ensures the relation
`*_syscall_result_ok`: the function's result, or the conflict for a running
unmarked CPU whose container is unmarked. The refusal is then a state-free
both-mover in the model. The liveness crate
states the instant-level fact as a witness-function hypothesis of its retry
theorem (a5bb65ad), and the noninterference crate restates the result
agreement of the nine affected syscalls as agreement on the `_ok` relation
(a3dff51f).

This is a spec change only. No exec code changed, and `compare-kernel-exec.sh`
on `proofs` found the executable sections of the kernel image equal before
and after.

## Verification

Run `./verify-atomicity.sh` from this directory. The crate compiles the
kernel crates for their exported specs but does not reverify them.

On macOS the scripts need two things. The `verus/` submodule stays
uninitialized; `verus/source` and `verus/dependencies` are symlinks to a
built Verus checkout placed inside the empty submodule directory, which git
ignores. The scripts reset `PATH` and default `RUSTUP_TOOLCHAIN` to the Linux
toolchain, so they lose a nix-provided `flock` and need the toolchain
overridden; a short wrapper that sets both works.

Final integration on `proofs` at 346ddb34: deadlockfree #35130, pagesafety
#35131, usermem #35132, noninterference #35134, liveness #35135, atomicity
#35136, kernel workspace #35137, all with 0 errors.

## Open items

`src/lib.rs` §2 and §3 and Methodology.md O1 to O5 list them. In one line
each:

- O1 readers of L2 and L1 entries, and the `borrow_rodata` readers, whose
  `requires` names no hold, so they have no refinement lemma.
- Primitives without a lemma: `UnLockedMap::borrow` and `insert_with_perm`,
  the L1 token moves, the L2 page lifecycle as `Insert` and `Remove`, and the
  remote store of `ipi_remote_running_to_idle`; two contracts with gaps,
  `LockedArray::unkill` and `LockedMap::mark_kill`.
- Two-phase exceptions: the four `downgrade_pagetable` sites are audited by
  hand, and the section of `ipi_remote_running_to_idle` is not well phased.
- O5: no projection `kernel_k_to_section_state` and no connection of the
  rely and guarantee corollaries to the contract of
  `kernel_step_boundary_raw`.
- Phase 4: hardware events inside sections (traps, TLB and IOTLB fills, user
  stores, DMA) appear only as the no-op `Env` step (O2, O3).
- Boot: the default kernel under KVM and the `bench` branch were not booted
  in this work; only the `no-pcid` build was booted under QEMU TCG.
