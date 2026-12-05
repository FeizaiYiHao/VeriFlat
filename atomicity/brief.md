# Session brief: mechanize VeriFlat's section atomicity

Prepared 2026-12-04 on `main` at 3c9ecc32, after a design discussion. Paste it as
the first message of a new session, or point the session at this file.

## Goal

Two items of the atomicity argument are prose today (**Argued**). Replace them with
verified theorems:

1. **Commutation lemmas.** For steps of two different CPUs, prove that they commute
   when their footprints are disjoint or the lock semantics exclude the conflict.
   Expected classes: an acquire is a right mover, a release a left mover, and an
   access to a held object both. An atomic load of a word that no lock covers is a
   non-mover.
2. **Reduction plus rely-guarantee.** Consider every finite interleaving of sections
   that follow the two-phase shape enforced by `LocalContext` (P3) and touch only
   what they hold (P2). Prove that it is equivalent to the serial execution in which
   each section runs whole at its commit point. Equivalent means that every section
   reads the same non-ghost values (Methodology.md, Claim). Then prove the corollary:
   with the boundary contract as rely, and "keep `inv()` and touch only what is held"
   as guarantee, every section starts in a state that its own proof allows.

Stretch goal: hardware events inside a section (O2, O3).

Payoff:
- This discharges TCB item (a), "Step atomicity", of `deadlockfree/src/lib.rs`.
- It also discharges the boundary premise of `pagesafety`.
- What stays trusted is reduced to two items: the model matches the code (the
  `&mut KernelK` aliasing argument), and P1, the lock words.
- Writing a footprint for every primitive audits P2 everywhere, not only for page
  tables. It would have flagged O1.

## Read first

- `AGENTS.md`, and the skills `veriflat-proof`, `veriflat-kernel-model`
  (`lock-model.md`) and `veriflat-build`.
- `Methodology.md` § "Why sections are atomic". It covers the Claim, P1–P4,
  Reduction, the `KernelK` coverage table, Ghost state, Hardware state and O1–O4.
  It was committed on `main` as a3a4caad and merged into `proofs`.
- Branch `proofs`:
  - `deadlockfree/` is the pattern to follow. It is its own Cargo workspace that
    depends on `veriflat_kernel_core`, has a `verify-deadlockfree.sh`, and opens
    `lib.rs` with a doc comment: "What the theorems state / TCB / Argued".
  - `pagesafety/src/tlb_safety.rs` holds the TLB, IOTLB, pending-store and DMA
    facts at boundaries.
  - `usermem/` is a store-buffer and DMA machine with hardware hypotheses H1–H7.
    Reuse it for O2 rather than building a new one.
- The primitive contracts from which the step model is derived:
  - `src/locks/lock_cell.rs`: `wlock_requires`, `wlock_ensures`, `borrow`,
    `borrow_mut`, `update_ghost` (it needs no lock), and `LockCell::inv`.
  - `src/locks/locked_map.rs`: `wlock`, `wunlock`, `insert_with_perm` (the entry is
    born write-locked), `remove_with_perm`, `take`/`put`/`borrow`/`borrow_mut`, and
    `update_ghost`.
  - `src/locks/unlocked_map.rs`, `token_lock.rs`, `lock_perm.rs`, and
    `lock_inner_t.rs`. The last holds the P1 lock words and `PerCpuReaderSlots`, all
    in the TCB.
  - `src/locks/local_context.rs`: the phase `kernel_view_locking_state`,
    `lock_ensures`, `lock_id_acyclic`, `enter_kernel_view_release`,
    `update_lock_id`, and `new_bootstrap`.
  - `src/cpu/cpu_hw_cr3_pcid_cells_t.rs`: `TrustedAtomicUsize::load` (it ends
    `Acquire`) and `store`, with the ordering argument in the comments.
  - `src/kernel/kernel_k_define_spec.rs`: `kernel_step_boundary_raw` (the rely) and
    `kernel_step_boundary_framing`.
  - `src/kernel/kernel_env_step_spec.rs`: the environment events, with their
    `*_implies_inv_preserved` and `*_implies_kernel_step_boundary_framing` lemmas
    (P4).
  - `src/pagetable_concurrent/`:
    - `pagetable_concurrent_util.rs` holds `get_entry_l2` and the other readers that
      require no lock (O1).
    - `l2_page_map.rs` holds the window-locked and unlocked stores.
    - `l2_entry_lock_t.rs` holds the window lock bits.
- Background on the shape of the theorem: Lipton's reduction, Flanagan–Qadeer
  atomicity types, and CIVL/QED movers. For contrast with CSL, see MachCSL's
  `is_lock` in `../xv6-verified/xv6iris/iris/WpLock.v`. Check every citation before
  it goes into a paper.

## Constraints

- **Approval gates.** The step model, the footprints, the step relation, the
  equivalence relation, and every lemma below are new specs or lemmas that fall
  outside the four exempt kinds in `AGENTS.md`. Before writing proof code, bring the
  user each name, full definition and statement. Lemma names follow
  `<premise>_implies_<conclusion>`.
- **No `exists`/`choose`.** The reduction theorem cannot say "there is an equivalent
  serial trace". Construct the serial trace and the permutation as spec functions of
  the interleaved trace, e.g., a stable reorder by commit index. Then prove that the
  result is serial and equivalent.
- **No change to the code under study.** Leave exec code, contracts in `src/`, and
  the model semantics unchanged. If a primitive's contract is too weak to give a
  footprint (as for the O1 readers), report it; do not patch around it in the
  theorem crate.
- Recursive proof functions carry `decreases`. Keep each equation at most 10 s of
  SMT time, use no `spinoff_prover`, and follow the dense canonical style.
- The main agent plans and audits, and subagents implement (`AGENTS.md` Roles).
- Commit locally on `proofs`, with no AI attribution trailers. Merge `main` into
  `proofs`, never the reverse. The user decides when to push.

## Plan

**Phase 0: setup (needs the user's decisions)**
- Already done: the worktree `../VeriFlat-proofs` holds the local branch `proofs`.
  There `main` (a3a4caad) is merged as 701a67ed, which is local and not pushed.
  `bench` is not merged.
- The `verus` submodule is not initialized in that worktree, and the proofs crates
  reach Verus through `../verus`. Ask the user to choose one of two fixes:
  - Run `git submodule update --init` there and rebuild Verus. This takes minutes and
    leaves the worktree clean.
  - Point the crates at the built Verus in `../VeriFlat/verus`.
- Crate directory: proposed `atomicity/` on `proofs`, modeled on `deadlockfree/`. Its
  script would be `verify-atomicity.sh`. The user confirms the name.

**Phase 1: step model (approval gate; a written proposal, no proof code)**
- **State:** `KernelK`, one `LocalContext` per CPU, and the holder of each lock word.
- **Step kinds:** acquire (lock, mode), release, access to a held object (read or
  write), atomic load, atomic store, object insert (born locked), object remove,
  boundary, and environment event.
- **Step relation:** each step's relation is its primitive's existing
  `requires`/`ensures`. Reuse those spec functions verbatim, and list each one used.
- **Footprints:**
  - an ordinary lock: the lock key;
  - a page-table window: the pair `(pagetable_ptr, window)`;
  - the big lock: distinguish Read mode from Write mode;
  - an atomic access: the word;
  - a ghost-only step (`update_ghost`, `set_total_free_pages_ghost`): an empty exec
    footprint.
- **Equivalence:** define the non-ghost projection of `KernelK`. This is the hardest
  definition, because ghost and exec state share one struct.
- **Questions the proposal must answer:**
  - Is the theorem generic over any section body that satisfies a guarantee
    predicate? (Recommended, rather than one theorem per syscall.)
  - Do reader–reader steps on `PerCpuReaderSlots` need a model of each slot?
  - How is a re-key by `update_lock_id` treated (it runs in `Release`, on a held
    object)?
  - How is a successful `try_wlock_and_mark_kill`, which ends `Acquire`, treated?
  - Which part of P1 does the model encode as the semantics of an acquire?

**Phase 2: commutation lemmas**
- Prove one lemma per pair of step kinds on different CPUs. The deliverable is a
  mover table whose every cell is either a verified lemma or a reported
  counterexample.
- Expect O1 to surface: the L2 and L1 reads have no footprint that a held lock
  covers. Report it; do not patch around it.

**Phase 3: reduction and rely-guarantee**
- **Theorem:** take a trace, a `Seq` of (CPU, step). Assume each CPU's projection is
  well phased (`R* N? L*`, as the phase token enforces) and every step's footprint is
  held. Then the reordered trace is serial and equivalent to the original.
- **Proof:** induction on a measure, e.g., the number of out-of-order adjacent pairs,
  using the swap lemmas of Phase 2.
- **Corollary:** rely-guarantee as stated under Goal.
- **Optional:** a lemma that TCB item (a) of `deadlockfree` follows.

**Phase 4: hardware events inside sections (stretch)**
- Model TLB and IOTLB fills, user stores, and DMA as steps with footprints. Reuse
  `usermem` (H1–H7) and `pagesafety`.
- Prove that each event commutes with section steps, or that a flush absorbs it.
- Close or narrow O2 and O3.

**Phase 5: handoff**
- Write the `lib.rs` doc in `deadlockfree`'s format: the theorems, the TCB, and what
  is Argued.
- In Methodology.md, move every proved row from Argued to Checked, and close or
  narrow O4.
- Report the changed files, every added lemma, and the run numbers.

## Known weak points

- **O1:** the L2 and L1 readers take `&PageTableLower` and require no lock.
- Some state changes without a lock: `update_ghost`, `set_total_free_pages_ghost`,
  the membership of `UnLockedMap` and `pt_lower`, and `rt_ctn`, which is written only
  at init and not enforced.
- The IPI lemmas take the invariant after the IPI as a premise, because the IPI runs
  inside the sender's section. The kill IPI returns a remote `cpu_trap_frame` slot.
- The CR3/PCID word ordering is argued only in code comments.

## Environment (macOS)

- Verus is built at `verus/source/target-verus/release`, with Z3 4.16.0.
- The repo scripts need `flock`, bash 4 or later, `systemd-run`, and the Linux
  toolchain. On macOS, run `cargo-verus` directly and bump
  `.verus-log/verify-count` by hand:
  ```
  export RUSTUP_TOOLCHAIN=1.99.1-aarch64-apple-darwin
  # kernel workspace, from the repo root
  verus/source/target-verus/release/cargo-verus focus --workspace --exclude VeriFlat \
    --target-dir target/verus-focus/_workspace -j 8 -- --num-threads 32 --time
  # a proofs crate, from its directory (what verify-deadlockfree.sh runs)
  ../verus/source/target-verus/release/cargo-verus focus --workspace -j 8 -- \
    --num-threads 32 --time
  ```
- macOS has no `timeout(1)`.
- Baseline on 3c9ecc32: run #35003 (workspace: 4922 verified, 0 errors, 114 s) and
  run #35004 (monolith: green, erasure OK).

## Models

- **Main session:** Fable 5.2 at high effort. The user sets this at launch
  (`claude --model fable --effort high`).
- **Subagents:** in every Agent tool call, pass `model: "opus"`, which is Opus 5.5
  and the `AGENTS.md` default.
- **Exception:** for the subagent that writes the Phase 3 reduction proof, pass
  `model: "fable"`. This line is the user's request that `AGENTS.md` allows for
  ("unless the user requests otherwise").
- **Effort:** pass `effort: "high"` in every Agent tool call. The user requests
  this.
