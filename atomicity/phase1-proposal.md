# Phase 1 proposal: step model for section atomicity

Written 2026-12-04 on `proofs` at 701a67ed (`main` a3a4caad merged), from the
brief `VeriFlat-atomicity-brief.md`. No proof code exists yet. Every name,
definition and lemma statement below is a request for approval; the questions
at the end need decisions before Phase 2 starts.

## 1. The one design decision: an abstract section state plus refinement

The brief asks for the state `KernelK`, one `LocalContext` per CPU and the
holder of each lock word, and for the step relation to be each primitive's
existing `requires`/`ensures`. Stated directly on `KernelK` that theorem
cannot be constructive: `LockedMap::view`, `LockedArray` storage and the
`UnLockedMap` views are `closed`, and no spec constructor builds a `KernelK`
with one entry changed. A reduction theorem must construct the serial trace
and its state sequence (no `exists`/`choose`), so it needs a deterministic
`apply`. The design is therefore two layers:

1. **Model layer** (`atomicity/src/model.rs`, `trace.rs`, `reduction.rs`): a
   generic section state `SectionState<O, V>` with a deterministic step
   function, mover classification, footprints, traces, the serialization
   function, and the reduction theorem. Lock state reuses the kernel's own
   `RwLockState` and `LockControl`, so the holder of every lock word is the
   `lock` field of its cell, exactly as `LockCell::locking_thread()` records
   it. The per-CPU `LocalContext` does not appear: its typed maps mirror the
   cells' lock states (`typed_lock_maps_aligned`), and its phase is a property
   of the CPU's step sequence (`well_phased`), which is what P3 enforces.
2. **Refinement layer** (`atomicity/src/refine.rs`): the projection
   `kernel_k_to_section_state(k)` and one lemma per primitive contract,
   `<contract>_implies_<step>`, whose `requires` is that primitive's existing
   `*_ensures` spec (or its inline clauses, verbatim) and whose `ensures` is
   that the projected pre/post states are related by `step_apply` of the
   matching `SectionStep`, enabled and covered. This is where the brief's
   "reuse those spec functions verbatim" happens, once per primitive rather
   than once per object family (24 families, 10 contract families).

Equivalence then means: every section observes the same values in the
interleaved and the serial trace, where an observation is what a primitive
returns from shared state (`borrow`'s `ret == self.view()`, the loaded word,
the refusal of an acquire). Exec code gets shared state only through these
returns, so equal observations give equal exec actions (the Claim in
Methodology.md).

## 2. Model layer

### 2.1 State

```rust
/// Non-ghost image of one lock cell: payload with read-only data, lock holder, kill mark or dynamic owner.
pub ghost struct SectionCell<V> { pub value: V, pub lock: RwLockState, pub control: LockControl }

/// Lock cells by object id, and the hardware cr3/pcid word of each cpu.
pub ghost struct SectionState<O, V> { pub objs: Map<O, SectionCell<V>>, pub words: Map<CpuId, usize> }

/// Object ids that a write hold of another object covers: a 2M window is covered by its table's big lock in Write mode.
pub trait CoveredBy { spec fn parent(self) -> Option<Self>; }
```

`is_init`, `view_ghost` and every tracked ghost map are outside `value` (they
are erased; Methodology.md "Ghost state"). `control` is in the state because
it reaches the lock word: the kill mark and the recorded dynamic owner.

Kernel instantiation (`refine.rs`): `O = KernelObjId`, `V = KernelObjValue`, a
ghost enum with one variant per family holding `(view(), view_rodata())`
(`Container(Container, ReadOnlyNode<ContainerRO>)`, ...,
`PageTableWindow(PageEntry, Option<PageMap>)` for the L2 entry and the L1 page
it owns, `Page(Page)`, `Cpu(Cpu)`, ...). `impl CoveredBy for KernelObjId`:
`parent(PageTableWindow(pt, _)) == Some(PageTable(pt))`, else `None`.
`words[c] == k.cpu_hw_cr3_pcid[c].view()`.

### 2.2 Step kinds

```rust
pub ghost enum Refusal { Killed, DepthConflict { requested: LockOwnerId, observed_owner: LockOwnerId } }

pub ghost enum SectionStep<O, V> {
    /// wlock, rlock, window lock, successful *_unless_killed, dynamic_wlock Acquired (control = DynamicProcess(requested)).
    Acquire { obj: O, mode: TypedLockMode, token: LockToken, control: LockControl },
    /// *_unless_killed returning None, dynamic_wlock returning Killed or DepthConflict: an observation, no change.
    AcquireRefused { obj: O, refusal: Refusal },
    /// try_wlock_and_mark_kill, try_wlock_dynamic_and_mark_kill (success).
    AcquireAndMark { obj: O, token: LockToken, killer: KillerInfo },
    /// wunlock, runlock, window unlock; `dynamic` clears the recorded owner (dynamic_wunlock).
    Release { obj: O, dynamic: bool },
    Downgrade { obj: O, token: LockToken },
    /// borrow, borrow_typed, take, borrow_rodata, L2 entry get, L1 reads.
    Read { obj: O },
    /// borrow_mut over its whole lifetime, put, l2_entry_set_published_{locked,unlocked}.
    Write { obj: O, value: V },
    MarkKill { obj: O, killer: KillerInfo },
    Unkill { obj: O },
    /// insert_with_perm: the entry is born write-held by the inserter.
    Insert { obj: O, cell: SectionCell<V> },
    Remove { obj: O },
    /// TrustedAtomicUsize::load and store.
    WordLoad { word: CpuId },
    WordStore { word: CpuId, value: usize },
    /// update_ghost, set_ghost, set_total_free_pages_ghost, update_lock_id, enter_kernel_view_release, the L1 token moves.
    Ghost,
    /// kernel_step_boundary_raw: the section delimiter.
    Boundary,
    /// The environment events of kernel_env_step_spec.rs; Phase 4 gives them footprints.
    Env,
}

pub ghost enum Mover { Right, Left, Both, NonMover }
```

### 2.3 Mover classification

```rust
pub open spec fn mover<O, V>(s: SectionStep<O, V>) -> Mover {
    match s {
        Acquire { .. } => Mover::Right,
        AcquireRefused { refusal: Refusal::Killed, .. } => Mover::Right,            // marks are monotone except on cpus (Q2)
        AcquireRefused { refusal: Refusal::DepthConflict { .. }, .. } => Mover::NonMover,  // Q1
        AcquireAndMark { .. } => Mover::NonMover,                                   // Right (acquire) then Left (mark): P3's rule
        Release { .. } | Downgrade { .. } | MarkKill { .. } => Mover::Left,
        Unkill { .. } => Mover::Right,                                              // Q2
        Read { .. } | Write { .. } | Insert { .. } | Remove { .. } => Mover::Both,
        WordLoad { .. } => Mover::NonMover,
        WordStore { .. } => Mover::NonMover,                                        // Q3
        Ghost | Boundary | Env => Mover::Both,
    }
}
```

The classification is derived, not assumed: Phase 2 proves each cell of the
mover table from `step_enabled`/`step_apply`, and the three marked rows are
where a contract in `src/` and the derived class disagree (section 4).

### 2.4 Holds, coverage, enabledness, apply, observation

```rust
pub open spec fn write_held_by<O, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    st.objs.dom().contains(obj) && st.objs[obj].lock is Write && st.objs[obj].lock->Write_thread_id == cpu
}
pub open spec fn read_held_by<O, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    st.objs.dom().contains(obj) && st.objs[obj].lock is Read && st.objs[obj].lock->Read_reader_map.dom().contains(cpu)
}
pub open spec fn held_by<O, V>(st, obj, cpu) -> bool { write_held_by(st, obj, cpu) || read_held_by(st, obj, cpu) }

/// P2 as a predicate: a read needs a hold of the object or a write hold of its parent; a write needs a write hold of either.
pub open spec fn read_covered<O: CoveredBy, V>(st, obj, cpu) -> bool {
    held_by(st, obj, cpu) || (obj.parent() is Some && write_held_by(st, obj.parent()->Some_0, cpu))
}
pub open spec fn write_covered<O: CoveredBy, V>(st, obj, cpu) -> bool {
    write_held_by(st, obj, cpu) || (obj.parent() is Some && write_held_by(st, obj.parent()->Some_0, cpu))
}

pub open spec fn step_enabled<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>) -> bool {
    match s {
        Acquire { obj, mode: TypedLockMode::Write, .. } => st.objs.dom().contains(obj) && st.objs[obj].lock is None && !(st.objs[obj].control is Killed),
        Acquire { obj, mode: TypedLockMode::Read, .. } => st.objs.dom().contains(obj) && !(st.objs[obj].lock is Write) && !(st.objs[obj].control is Killed),
        AcquireRefused { obj, refusal: Refusal::Killed } => st.objs.dom().contains(obj) && st.objs[obj].control is Killed,
        AcquireRefused { obj, refusal: Refusal::DepthConflict { requested, observed_owner } } =>
            st.objs.dom().contains(obj) && st.objs[obj].lock is Write && st.objs[obj].control == LockControl::DynamicProcess(observed_owner) && observed_owner < requested,
        AcquireAndMark { obj, .. } => st.objs.dom().contains(obj) && st.objs[obj].lock is None && !(st.objs[obj].control is Killed),
        Release { obj, .. } => held_by(st, obj, cpu),
        Downgrade { obj, .. } => write_held_by(st, obj, cpu),
        Read { obj } => read_covered(st, obj, cpu),
        Write { obj, .. } => write_covered(st, obj, cpu),
        MarkKill { obj, .. } => write_held_by(st, obj, cpu) && !(st.objs[obj].control is Killed),
        Unkill { obj } => write_held_by(st, obj, cpu) && st.objs[obj].control is Killed,
        Insert { obj, cell } => !st.objs.dom().contains(obj) && cell.lock is Write && cell.lock->Write_thread_id == cpu,
        Remove { obj } => write_held_by(st, obj, cpu),
        WordLoad { word } | WordStore { word, .. } => st.words.dom().contains(word),
        Ghost | Boundary | Env => true,
    }
}
```

The `Acquire` cases are the model's reading of P1 (question 5 of the brief):
an acquire step exists only in a state whose lock permits it, which is
exactly `old.locked() == false` in `wlock_ensures`, `old.wlocked() == false`
in `rlock_ensures`, `old.locking_thread() is None` in `window_wlock_ensures`,
and `old.locked() == false` in the dynamic and kill variants. The spin is not
a step. What stays trusted is that `locking_thread()` and `control()` mirror
the physical word (P1), so a refusal or a success observed physically is the
one the model predicts.

```rust
pub open spec fn step_apply<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>) -> SectionState<O, V> {
    match s {
        Acquire { obj, mode: TypedLockMode::Write, token, control } =>
            st.with_cell(obj, SectionCell { lock: RwLockState::Write { thread_id: cpu, lock_id: token }, control, ..st.objs[obj] }),
        Acquire { obj, mode: TypedLockMode::Read, token, .. } =>
            st.with_cell(obj, SectionCell { lock: RwLockState::Read { reader_map: st.objs[obj].lock.readers_or_empty().insert(cpu, token) }, ..st.objs[obj] }),
        AcquireRefused { .. } | Read { .. } | WordLoad { .. } | Ghost | Boundary | Env => st,
        AcquireAndMark { obj, token, killer } =>
            st.with_cell(obj, SectionCell { lock: RwLockState::Write { thread_id: cpu, lock_id: token }, control: LockControl::Killed(killer), ..st.objs[obj] }),
        Release { obj, dynamic } =>
            st.with_cell(obj, SectionCell { lock: st.objs[obj].lock.without_holder(cpu), control: if dynamic { LockControl::Clear } else { st.objs[obj].control }, ..st.objs[obj] }),
        Downgrade { obj, token } => st.with_cell(obj, SectionCell { lock: RwLockState::Read { reader_map: Map::empty().insert(cpu, token) }, ..st.objs[obj] }),
        Write { obj, value } => st.with_cell(obj, SectionCell { value, ..st.objs[obj] }),
        MarkKill { obj, killer } => st.with_cell(obj, SectionCell { control: LockControl::Killed(killer), ..st.objs[obj] }),
        Unkill { obj } => st.with_cell(obj, SectionCell { control: LockControl::Clear, ..st.objs[obj] }),
        Insert { obj, cell } => SectionState { objs: st.objs.insert(obj, cell), ..st },
        Remove { obj } => SectionState { objs: st.objs.remove(obj), ..st },
        WordStore { word, value } => SectionState { words: st.words.insert(word, value), ..st },
    }
}
```

`readers_or_empty` and `without_holder` are the two `RwLockState` helpers
`rlock_ensures`, `runlock_ensures` and `wunlock_ensures` spell out inline
(`(if old is Read { reader_map } else { Map::empty() }).insert(..)`, and
`None` once the reader map is empty); they live in `model.rs`.

```rust
/// What a step returns to exec code from shared state.
pub ghost enum Observation<V> { Unit, Value(V), Word(usize) }
pub open spec fn step_observes<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>) -> Observation<V> {
    match s { Read { obj } => Observation::Value(st.objs[obj].value), WordLoad { word } => Observation::Word(st.words[word]), _ => Observation::Unit }
}
```

An `AcquireRefused` carries its observation in the label (`refusal`), and
enabledness checks it against the state, so it needs no separate observation.

### 2.5 Footprints

```rust
pub open spec fn footprint<O, V>(s: SectionStep<O, V>) -> Set<O>   // the objects the step reads or changes; empty for Ghost, Boundary, Env, and the word steps
pub open spec fn word_footprint<O, V>(s: SectionStep<O, V>) -> Set<CpuId>
```

Per the brief: an ordinary lock is its `KernelObjId`; a window is
`PageTableWindow(pt, w)`; the big lock's mode is in `RwLockState`; an atomic
access is its word; a ghost-only step has an empty exec footprint.
`Insert` and `Remove` have footprint `{obj}`; `AcquireRefused` has `{obj}`
(it reads the word). The commutation lemmas need both `footprint` (disjoint
footprints commute) and coverage (a held footprint excludes the other CPU).

### 2.6 Traces, phases, serialization, equivalence (`trace.rs`)

```rust
pub type Trace<O, V> = Seq<(CpuId, SectionStep<O, V>)>;

pub open spec fn trace_states<O, V>(st0: SectionState<O, V>, t: Trace<O, V>) -> Seq<SectionState<O, V>>   // st0, then step_apply folded; len t.len()+1
pub open spec fn trace_valid<O, V>(st0, t) -> bool   // forall i: step_enabled(trace_states(st0, t)[i], t[i].0, t[i].1)
pub open spec fn cpu_steps<O, V>(t, cpu) -> Seq<SectionStep<O, V>>   // t filtered to cpu, order kept
pub open spec fn sections<O, V>(steps: Seq<SectionStep<O, V>>) -> Seq<Seq<SectionStep<O, V>>>   // split after each Boundary

/// R* N? L*: every step before the commit index is Right or Both, the commit step is any mover, every step after it is Left or Both.
pub open spec fn section_well_phased<O, V>(sec: Seq<SectionStep<O, V>>) -> bool
/// The commit index: the first step whose mover is NonMover or Left; the last step of a section with neither.
pub open spec fn commit_index<O, V>(sec: Seq<SectionStep<O, V>>) -> int
pub open spec fn well_phased<O, V>(t, cpu) -> bool   // every section of cpu_steps(t, cpu) is section_well_phased

/// The global index of the commit step of the section that t[i] belongs to.
pub open spec fn commit_position<O, V>(t: Trace<O, V>, i: int) -> int
/// Stable reorder of t by commit_position: a spec insertion sort with `decreases`.
pub open spec fn serialize<O, V>(t: Trace<O, V>) -> Trace<O, V>
/// Every section occupies a contiguous range.
pub open spec fn serial<O, V>(t: Trace<O, V>) -> bool

/// Each cpu sees the same steps with the same observations in both traces.
pub open spec fn traces_equivalent<O, V>(st0, t1: Trace<O, V>, t2: Trace<O, V>) -> bool {
    forall|cpu: CpuId| #[trigger] cpu_observations(st0, t1, cpu) == cpu_observations(st0, t2, cpu)
}
pub open spec fn cpu_observations<O, V>(st0, t, cpu) -> Seq<(SectionStep<O, V>, Observation<V>)>
```

### 2.7 Theorem statements (Phase 3; names for approval now)

```rust
/// Phase 2, two generic swap lemmas; the per-kind table is their case split (section 3).
pub proof fn right_mover_then_other_cpu_step_implies_swap_equivalent<O, V>(st, c: CpuId, s_c, d: CpuId, s_d)
    requires c != d, mover(s_c) is Right || mover(s_c) is Both, step_enabled(st, c, s_c), step_enabled(step_apply(st, c, s_c), d, s_d),
    ensures step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
pub proof fn other_cpu_step_then_left_mover_implies_swap_equivalent<O, V>(st, d, s_d, c, s_c)   // symmetric, mover(s_c) is Left || Both

/// Phase 3.
pub proof fn well_phased_valid_trace_implies_serialization_valid_serial_and_equivalent<O, V>(st0, t)
    requires trace_valid(st0, t), forall|cpu| well_phased(t, cpu),
    ensures trace_valid(st0, serialize(t)), serial(serialize(t)), traces_equivalent(st0, t, serialize(t)),
        trace_states(st0, t).last() == trace_states(st0, serialize(t)).last(),
    decreases inversions(t)
/// Rely: between two sections of one cpu, no other section changes what that cpu holds.
pub proof fn serial_valid_trace_implies_held_cells_unchanged_across_other_sections<O, V>(st0, t, cpu, i, j, obj)
/// Guarantee corollary: if every section's serial run preserves P, P holds at the start of every section.
pub proof fn every_section_preserves_implies_holds_at_every_section_start<O, V>(st0, t, p: spec_fn(SectionState<O, V>) -> bool)
```

`trace_covered` from the brief is not a separate predicate: coverage is part
of `step_enabled` for `Read`/`Write`, so a trace with an uncovered access is
not valid, and the O1 readers surface as primitives whose refinement lemma
cannot establish `step_enabled`.

## 3. Refinement layer (Phase 2): the contracts the model is derived from

One lemma per contract; `requires` is the contract verbatim. The projection
of a cell is `SectionCell { value: (cell.view(), cell.view_rodata()), lock: cell.locking_thread(), control: cell.control() }`.

| Primitive (file) | Contract reused verbatim | Step |
|---|---|---|
| `wlock`, `wlock_unless_killed` Some, `wlock_object_minor`, array `wlock` (`lock_cell.rs`, `locked_map.rs`, `lock_array.rs`, `token_lock.rs`, `scheduler_lock_t.rs`, `page_allocator_lock_t.rs`, `cpu_offline_flags_lock_t.rs`) | `wlock_ensures`, `lock_ensures` | `Acquire{Write, control: old.control()}` |
| `rlock`, `has_kill_state_rlock`, `rlock_unless_killed` Some | `rlock_ensures`, `rlock_lctx_ensures` | `Acquire{Read}` |
| `l2_entry_lock` (`l2_entry_lock_t.rs`) | `window_wlock_ensures` | `Acquire{Write}` on `PageTableWindow` |
| `dynamic_wlock` | `dynamic_wlock_ensures` (three arms) | `Acquire{Write, DynamicProcess(requested)}` / `AcquireRefused{Killed}` / `AcquireRefused{DepthConflict}` |
| `*_unless_killed` None | the `ret is None` arm | `AcquireRefused{Killed}` |
| `try_wlock_and_mark_kill`, `try_wlock_dynamic_and_mark_kill` | the `ret is Some` arm (inline) | `AcquireAndMark` |
| `wunlock`, `has_kill_state_wunlock`, `wunlock_sti`, `l2_entry_unlock` | `wunlock_ensures`, `window_wunlock_ensures`, `unlock_ensures` | `Release{dynamic: false}` |
| `runlock` | `runlock_ensures` | `Release{dynamic: false}` |
| `dynamic_wunlock` | `dynamic_wunlock_ensures` | `Release{dynamic: true}` |
| `downgrade` | `downgrade_ensures`, `downgrade_lctx_ensures` | `Downgrade` |
| `mark_kill` | inline (`being_killed`, rest unchanged) | `MarkKill` |
| `unkill` (`lock_array.rs`, cpus only) | inline | `Unkill` |
| `borrow`, `borrow_typed`, `borrow_rodata`, `take` | `ret == view()` / `take_ensures` | `Read` |
| `borrow_mut`, `borrow_mut_typed`, `put`, nested `borrow_mut_*` | inline linkage / `put_ensures` | `Write{final view()}` |
| `l2_entry_set_published_locked/unlocked` (`l2_page_map.rs`) | inline | `Write` on the window (the unlocked variant is covered by `parent`) |
| `insert_with_perm`, `remove_with_perm` (`locked_map.rs`, `unlocked_map.rs`) | inline | `Insert`, `Remove` |
| `update_ghost`, `set_ghost`, `set_total_free_pages_ghost`, `update_lock_id`, `enter_kernel_view_release`, `l2_entry_take_l1*`/`put_l1*` | `update_ghost_ensures` etc. | `Ghost` |
| `TrustedAtomicUsize::load`/`store` (`cpu_hw_cr3_pcid_cells_t.rs`) | inline | `WordLoad`, `WordStore` |
| `kernel_step_boundary_raw` | `kernel_step_boundary_framing` | `Boundary`; plus `kernel_step_boundary_framing_implies_held_cells_unchanged` (ties the rely to the boundary contract) |
| `kernel_k_*` events (`kernel_env_step_spec.rs`) | the 13 event specs | `Env` (Phase 4) |

Primitives with no lemma, reported in Phase 2 as O1: `get_entry_l2`,
`get_entry_2m_l2`, `get_entry_l1`, `get_nonempty_entry_l1`,
`get_l2_entry_word` (`pagetable_concurrent_util.rs`): their `requires` has no
hold, so `step_enabled` for their `Read` cannot be established. The IOMMU
table readers of the same names (`iommu_table/`) take `&self` obtained under
the table lock and are covered.

Reads without a lock of data that never changes while the object lives:
`borrow_rodata`, `UnLockedMap::borrow` of an allocator's or scheduler's plain
fields (`owning_container`). The model treats `view_rodata()` as part of
`value`, so such a read is covered only through a hold. Phase 2 lists each
site and the hold that pins the object (the existing boundary frame
`held_owner_rodata_unchanged` names the rule: the owner of a held object);
this becomes an explicit `parent`-like rule or a reported gap, not a patch.

## 4. Where contracts and the derived movers disagree (decisions)

- **Q1 `DepthConflict`.** `dynamic_wlock` returning `DepthConflict` observes
  the write holder's dynamic owner of a lock the caller does not hold. The
  holder may release later, so the observation is a non-mover; the contract
  leaves the phase `Acquire`. All 11 handlers
  (`syscall_alloc_quota.rs:77,370`, `syscall_alloc_quota_1g.rs:78`,
  `syscall_new_endpoint.rs:86`, `syscall_new_container.rs:382`,
  `syscall_kill_container.rs:96`, `syscall_thread_exit_entry_helpers.rs:178`,
  `syscall_cpu_offline_request_child.rs:74`, `syscall_cpu_online_child.rs:71`,
  `unmap_4k_lock_running_thread.rs:169`) release and return at once
  (checked 2026-12-04), which makes the observation the section's commit
  point. Proposal:
  classify `NonMover`, and let Phase 2's refinement lemma require the
  observation to be followed only by `Release`/`Ghost`/`Boundary` steps in
  that section (a per-site audit the theorem's hypotheses make explicit). The
  alternative is a one-clause change to `dynamic_wlock_ensures`
  (`DepthConflict ==> new_lctx is Release`) in `src/`, which the brief
  forbids here; report it.
- **Q2 `unkill` and the CPU kill mark.** Marks are monotone on every family
  except cpus, where `unkill` clears the mark while the killer still
  write-holds the cpu (`cpu_def.rs:675`, inside `ipi_remote_running_to_idle`).
  A refused `wlock_unless_killed` of that cpu observes the mark, so `Unkill`
  is a right mover and not a left mover, in the Release phase: a shape
  violation in the model. The only refused acquirer of a cpu is the target
  itself at step entry (`wlock_own_cpu_enter_step`, `cpu_def.rs:449`; the two
  `wlock_cpu` callers `.unwrap()`), and the IPI protocol (deadlockfree TCB
  (d)) orders its last refusal before the unkill. Proposal: keep
  `Unkill => Right`, prove the table cell `(Unkill, AcquireRefused{Killed})`
  as a reported counterexample, and discharge it by the IPI protocol as a
  stated TCB item of the crate, not by changing the model.
- **Q3 the cr3/pcid word.** `WordStore` in Release is a non-mover against a
  flusher's `WordLoad`. The comments on `load`/`store` argue: a store that
  enters a flushable PCID runs inside the `(cpu, pcid)` needflush entry's
  critical section, which the flusher holds when it loads, so those pairs
  are covered accesses; a store that leaves a PCID (`block_current`, the IPI)
  may give the flusher a stale word and one spurious flush. Strict
  equivalence of observations fails for that load. Options: (a) footprint
  the word by the needflush entry: `WordLoad` by a holder of
  `PcidNeedFlush(cpu, pcid)` and an entering `WordStore` under that entry are
  `Read`/`Write` on that entry; a leaving `WordStore` stays a non-mover and
  the theorem excludes the flusher's load value from `traces_equivalent`
  (the flush decision is then "same or one extra flush", stated as a
  narrowed claim); (b) keep both as non-movers and report the shape violation
  for `switch_to_thread` sections. Recommendation: (a), since it matches the
  argument the code already makes and names exactly what is weaker.
- **Q4 `downgrade`.** A left mover whose contract leaves the phase unchanged.
  Its one wrapper `downgrade_pagetable` has four callers
  (`syscall_mmap_2m_fill_enter.rs:165`, `syscall_mmap_4k_fill_enter.rs:162`,
  `syscall_ipc_pages_prepare.rs:865`, `syscall_ipc_share_caller_4k_fill.rs:896`).
  Checked 2026-12-04: the two mmap sites downgrade after
  `enter_kernel_view_release_preserving_lock_alignments`; the two IPC sites
  downgrade in `Acquire` and enter Release on the next line, then take the
  step boundary. So at every site the downgrade is the section's commit step
  or later and nothing is acquired after it. The model keeps
  `Downgrade => Left`; the refinement lemma records the same per-site
  hypothesis as Q1.
- **Q5 refused acquires on monotone-mark families** (`AcquireRefused{Killed}`
  on container, process, thread, endpoint, cpu set): right movers, proved
  from the absence of `Unkill` on those ids in the model (the kernel has
  `unkill` only on `LockedArray<Cpu, ..>`).

## 5. Answers to the brief's questions

1. Generic over section bodies: yes. The theorem quantifies over any trace
   whose per-CPU projections are well phased and valid; a syscall's exec
   code is one producer of such traces through the refinement lemmas.
2. `PerCpuReaderSlots`: no per-slot model. `RwLockState::Read{reader_map}`
   is the kernel's own abstraction of the slots; two readers' acquires are
   two map inserts of different keys and commute. The writer's pending bit
   affects only progress, which is out of scope (deadlockfree Argued (d)).
3. `update_lock_id`: a `Ghost` step. It changes only `LocalContext`; the
   object's `lock_id_by_key` is a function of `view()`, which changed under
   the write hold in a `Write` step.
4. Successful `try_wlock_and_mark_kill`: `AcquireAndMark`, a right mover
   composed with a left mover, hence a non-mover; the model reproduces the
   contract's `Release` without being told.
5. P1 in the model: the `Acquire` enabledness (section 2.4). Trusted beyond
   it: the ghost mirror of the word, CAS linearization, and acquire/release
   ordering giving per-object sequential consistency.

## 6. Crate layout and TCB statement

```
atomicity/                 own Cargo workspace, like deadlockfree/
  Cargo.toml               deps: vstd, veriflat_kernel_core
  verify-atomicity.sh      copy of verify-deadlockfree.sh with the name changed
  src/lib.rs               doc: 1. What the theorems state, 2. TCB, 3. Argued, 4. Mover table
  src/model.rs             2.1 to 2.5
  src/trace.rs             2.6
  src/movers.rs            Phase 2 commutation lemmas
  src/reduction.rs         Phase 3 theorem and corollaries
  src/refine.rs            projection and per-primitive refinement lemmas
```

TCB of the crate after Phase 3: P1 (the lock words mirror `locking_thread`
and `control`, and the CAS and release stores order each object's accesses);
the model matches the code (every exec access to shared state goes through a
primitive in section 3, and the `&mut KernelK` aliasing argument); the IPI
protocol for Q2; the cr3/pcid word per Q3; hardware events inside sections
(Phase 4). O1 stays reported.

## 7. Phase 0 items for the user

- Verus in the worktree: `VeriFlat-proofs/verus` is an empty submodule
  directory; the gitlink and the built checkout in `VeriFlat/verus` are the
  same commit (820e92f7). The proofs crates and scripts reach
  `../verus/source/...`. Either `git submodule update --init` there (the
  shared `.git/modules/verus` makes the checkout fast) followed by a Verus
  build, or a local, uncommitted symlink `VeriFlat-proofs/verus ->
  ../VeriFlat/verus` (shows as a typechange in `git status`, never committed).
- Crate name `atomicity/`, script `verify-atomicity.sh`.
- Toolchain `1.99.1-aarch64-apple-darwin` is installed; the scripts' macOS
  substitutes are in the brief.

## 8. Amendments (approved 2026-12-04 with Option B)

- Word steps carry the needflush entry that covers them (Q3 option a):
  `WordLoad { word: CpuId, entry: Option<O> }`,
  `WordStore { word: CpuId, value: usize, entry: Option<O> }`. With
  `entry == Some(e)`, `step_enabled` also requires `write_held_by(st, e, cpu)`
  and the mover is `Both`; with `entry == None` the mover is `NonMover`.
  The refinement maps `load_hw_cr3_pcid` to `Some(PcidNeedFlush(cpu, pcid))`
  when the caller write-holds that entry (its `ensures` already states the
  covered reading), and a store that enters a flushable PCID likewise; a store
  that leaves a PCID maps to `None`. The cell (covered `WordLoad`, uncovered
  `WordStore` to the same word) is expected to be a reported counterexample.
- `Remove { obj }` is enabled when `write_held_by(st, obj, cpu)` or
  `st.objs[obj].lock is None`: `LockedMap::remove_with_perm` requires the write
  hold, `UnLockedMap::remove_with_perm` requires each nested lock free or
  write-held by the remover (`nested_locks_free_or_write_held_by`).
- `Unkill` stays `Right`; the cell (`Unkill`, `AcquireRefused { Killed }` on
  the same cpu by another cpu) is a reported counterexample for Phase 3 to
  carry as a trace hypothesis justified by the IPI protocol.
- Commutation lemmas are written one per row of the mover table
  (`<kind>_then_other_cpu_step_implies_swap_equivalent` for right and both
  movers, `other_cpu_step_then_<kind>_implies_swap_equivalent` for left
  movers), each a match over the other step; the two generic lemmas of
  section 2.7 dispatch to them.
