# VeriFlat Verification Methodology

Living document of the high-level ideas used in VeriFlat. Add a new section per
methodological pillar.

## Two views of kernel state

- **Kernel view** (`KernelK`): full ground truth — every counter,
  lock-protected datum, and intermediate state inside the kernel.
- **User view** (`KernelU`, `src/kernel/kernel_u_define_spec.rs`): the
  projection `kernel_k_to_kernel_u(k)` sampled at atomic-section boundaries.
  It includes address-space mappings, scheduler queues, quotas, TLBs, and
  object lock modes (`LockStateU`) and each container's dynamic lock owner
  (`lock_process_owner`); it excludes other lock owners, reader counts, the
  page array, and allocator internals.

We pick atomicity granularity to match each view:

- Kernel-view atomicity → individual atomic sections inside the kernel.
- User-view atomicity → the same sections: each section that changes the user
  projection is one user-visible step.

A syscall may consist of multiple kernel-view atomic sections; its user-facing
spec is the trace of the user steps they record (`SystemCalls.md` §1).

## Kernel-view atomicity

**Goal.** A kernel-view atomic section appears atomic to all other kernel
threads.

**Rule.** Two-phase shape: acquire all locks first, then release. Once any
lock is released, no further lock may be acquired in the same section.

Why it works: while an object is write-locked, no other thread can read it,
and while it is read-locked, no other thread can write it.
The first unlock is the serialization point — every other thread agrees on
"before all unlocks" vs. "after all unlocks". Interleaving `unlock; lock`
would expose `o1` post-state alongside `o2` pre-state, breaking atomicity.
The full argument, with its premises and open items, is in
[Why sections are atomic](#why-sections-are-atomic).

### How `LocalContext` enforces it

`LocalContext` (`src/locks/local_context.rs`) is a tracked ghost value
threaded through every kernel call. It records the thread and CPU ids, one
typed held-lock map per object family (`thread_lock_map()`,
`pagetable_lock_map()`, `iommu_root_table_lock_map()`, …; each entry is a
`TypedHeldLock { lock_id, mode }`, read through `typed_lock_entry` and
`lock_entry_contains`), and `kernel_view_locking_state ∈ {Acquire, Release}`.

State machine:

- `wlock`/`rlock` precondition: state is `Acquire` and
  `lock_id_acyclic(lock_id)` (the new id is strictly above every held id,
  ordered over `LockId { container, process, major, minor }`).
  Postcondition: state stays `Acquire`; the exact entry is inserted into the
  object's typed map (`lock_ensures`, `rlock_lctx_ensures`).
- `unlock` postcondition: state becomes `Release` (regardless of input); the
  entry is removed (`unlock_ensures`).
- `enter_kernel_view_release` (TCB) closes the Acquire phase without changing
  the maps; `update_lock_id` (TCB) replaces a held object's dynamic id during
  `Release`.

`LockId` order is concrete: structural equality and lexicographic comparison
of container owner, process owner, major, then minor, with owners ordered
`High < Some(depth) < None` and no wildcard. Each owner component has an
`OwnerSource` (`Payload`, `Fixed`, or `Dynamic`); `None` is an intentional
ownerless component. `Dynamic` (only a container's process component) is an
acquisition policy: the acquirer requests a concrete owner, a shallower live
holder is reported as a conflict instead of waited for, and the lock records
the requested owner until unlock. The holder may have acquired after the
syscall entered, so the result relations admit the conflict whenever the
caller is running and its container is unmarked; every other result is a
function of the entry state. Per-family owners are in `LockId.md`.

`Release` is a sink within a section. Any `lock; ...; unlock; ...; lock`
pattern fails to verify because the second `lock` requires `Acquire` and the
state is now `Release`. Only the step boundary returns the state to `Acquire`.

Result: every section is statically two-phase. Downstream proofs treat the
section as one atomic kernel-state transition; invariants only need to hold
at the section boundary.

### Why this is unforgeable

`LocalContext` is a tracked ghost type. Three facts constrain it:

1. **Single constructor.** `LocalContext::new_bootstrap` is the only
   constructor; it returns an `Acquire` context with every typed map empty.
   It is `pub` and its callers are boot-time object creation
   (`src/proc/thread_util_t.rs`), so its restriction to boot is by
   convention, not visibility. Syscalls do not construct one: their
   contracts (e.g. `syscall_alloc_quota_4k`) require `Acquire` and
   `no_locks_held()` at entry and ensure `no_locks_held()` at exit.
2. **State fields are only mutated by trusted operations.** The typed maps
   and the locking state are private and have no setters. They change only
   as side effects of the lock primitives, `enter_kernel_view_release`,
   `update_lock_id`, the retype primitives, and the section-boundary trusted
   proof function.
3. **Threading via ownership.** A syscall receives
   `Tracked<&mut LocalContext>` and threads the same value through every
   kernel call; it cannot drop or duplicate it.

Together, these mean the `LocalContext` a syscall presents at exit is the one
it received at entry, evolved exclusively by the lock and section-boundary
primitives. Whatever invariant those primitives maintain about its state is
maintained for the whole syscall.

## User-view atomicity

**Goal.** Every user-visible change appears atomic to user code.

**Mechanism.** An earlier design flipped a per-syscall
`user_view_locking_state` at a manually chosen linearization point; it was
never implemented and has been replaced by the `KernelSteps` ledger.

`KernelSteps` (`src/kernel/kernel_step_wrappers.rs`) is a tracked ledger
`Seq<KernelStep>` of `KernelStep { old_u, new_u }` plus snapshots
`snapshot_k()` and `snapshot_u()`, with type invariant
`snapshot_u() == kernel_k_to_kernel_u(snapshot_k())`. The trusted boundary
`KernelK::kernel_step_boundary_raw` (`src/kernel/kernel_k_define_spec.rs`)
and its verified `kernel_step_boundary_*` wrappers
(`src/kernel/kernel_step_wrappers/boundary.rs`) ensure:

```rust
final(steps).view() == record_user_view_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self))),
final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
```

`record_user_view_change` (`src/kernel/kernel_total_define_spec.rs`) appends
one step when the completed section changed the projection and leaves the
ledger unchanged otherwise (the section stutters). The snapshot is then
refreshed to the post-interleaving state, so the next step's `old_u` reflects
other threads' steps.

A syscall's user-facing contract is a `*_syscall_trace` over the steps it
appended, each step satisfying its `*_step_pre(old_u, ...)` and
`*_step(old_u, new_u, ...)` (`SystemCalls.md` §1–2).
`KernelSteps::nonlock_view` filters out steps that change only lock modes,
for business contracts.

Internal kernel-view-only changes (e.g., bumping a page refcount) appear in
the implementation and the kernel-view spec but not in the user spec.

### Mapping kernel view to user view

The relationship between the two views is given by a single spec function:

```
spec fn kernel_k_to_kernel_u(krnl: KernelK) -> KernelU
```

`kernel_k_to_kernel_u` extracts the user-visible projection of a kernel
state. Two kernel states `k1` and `k2` are user-indistinguishable iff
`kernel_k_to_kernel_u(k1) == kernel_k_to_kernel_u(k2)`.

Each recorded step relates two snapshots:

- **`old_u`** — the projection stored at the previous boundary, after
  interleaving.
- **`new_u`** — the projection at the end of the current section.

### Why this is sound

Within a section the thread holds the lock of every lock-protected object it
reads or mutates, so other threads cannot observe the section's intermediate
states. `KernelU` exposes lock modes, and a step that acquires a U-visible
object requires it `Unlocked` in `old_u`, so steps of different CPUs exclude
each other in the user view (`SystemCalls.md` §1–2).

Across a boundary, `held_*_unchanged` frames every object the thread still
holds, and everything else may change. State of a multi-step syscall that
must survive the boundary lives in the affected object's own (ghost) state,
such as a kill flag, constrained by that object's invariant; invariants are
never keyed on a thread's `SyscallProgress`. The thread's
`syscall_progress` itself is in `KernelU` and records the syscall's phase.

## Invariants between atomic sections

**Goal.** Each kernel-view atomic section starts from a clean slate: it sees
the global kernel invariants as `true`, but it must not carry forward any
specific facts from the previous section about objects it does not currently
hold locks on.

**Rule.** At the boundary between two kernel-view atomic sections:

1. The kernel must check that all global invariants hold. Only then is the
   section permitted to end.
2. `LocalContext` transitions back to `Acquire`, allowing the next section to
   begin acquiring locks. The typed lock maps are unchanged: held locks stay
   held across the boundary.
3. Knowledge about every kernel object the thread does *not* currently hold a
   lock on is wiped — Verus must forget the concrete state of those objects.

Why the wipe matters: between two sections of the same syscall, other threads
can run. They may have legitimately mutated any object whose lock we released.
If Verus carries forward facts learned in the previous section about now-
unlocked objects, those facts are unsound in the new section. The wipe forces
proofs in the new section to re-establish whatever they need from invariants
and freshly-acquired locks.

### What gets wiped

For each unlocked kernel object: its concrete state becomes unknown.

For tracked maps that index kernel objects (e.g., the container map):

- The domain becomes partially unknown. Entries we still hold locks on are
  guaranteed present; everything else is unknown — entries may have been
  added or removed by other threads.
- The values for entries we do not hold locks on become unknown.

The global invariants, by contrast, are *not* wiped — they are exactly the
facts we are allowed to keep, because they hold across all threads and all
sections by construction. The boundary also keeps the fixed-size array
domains, the local CPU's CR3/PCID and running state (`cpu_op`), container and
process read-only data, and the default page table. A held remote CPU that was
running a thread keeps its object but may end in `User` or `Trap`, or in
`Idle` once a killer marked it; every other held CPU keeps its `cpu_op`, and
unlocked CPUs change it only within `cpu_op_wf` (`SystemCalls.md` §15).

### Mechanism

`KernelK::kernel_step_boundary_raw` (`src/kernel/kernel_k_define_spec.rs`,
`external_body`, TCB) performs the invariant check, the wipe, the
`LocalContext` transition back to `Acquire`, and the `KernelSteps` recording
above. Its ensures frame each held object with `held_*_unchanged`. Kernel code
calls the verified wrappers in `src/kernel/kernel_step_wrappers/boundary.rs`.

## Why sections are atomic

This section states the argument behind kernel-view atomicity: the claim,
the premises it rests on, and which parts Verus checks. **Checked** means
Verus proves it, given the contracts of the trusted primitives. **Trusted**
means an `external_body` contract or the boot glue. **Argued** means a prose
argument, here or in a cited code comment. **Open** means no argument exists
yet.

### Claim

Every execution of the kernel on several CPUs is equivalent to one in which
each kernel-view section runs without interruption and every other event
(other CPUs' sections, user code, hardware caches, devices) runs between this
CPU's sections. Equivalent means that every section reads the same non-ghost
values, and so takes the same exec actions, in both executions. The verified
code describes the serialized execution: `kernel_step_boundary_raw` is the
point between two sections, and its contract bounds what the other events
may change there.

### Premises

- **P1 Lock semantics (Trusted).** A write lock excludes every other holder,
  and a read lock excludes writers. The lock words are `external_body`: the
  spin words, per-CPU reader slots, and dynamic and killable words in
  `src/locks/lock_inner_t.rs`, and the 2M window lock bits in
  `src/pagetable_concurrent/l2_entry_lock_t.rs`.
- **P2 Lock coverage (Checked for lock cells).** Exec code reaches the value
  of a lock cell only through accessors that require its lock.
  `LockCell::borrow` needs a matching `LockPerm`, and `borrow_mut` also needs
  `wlocked_by(lctx)` (`src/locks/lock_cell.rs`; both accessors are
  `external_body`). `LockedMap`, `LockedArray`, `LockedArray2D`, and the
  nested-lock accessors `borrow_mut_shard`, `borrow_mut_quota`,
  `borrow_mut_cache`, `borrow_mut_global_pool`, and `borrow_mut_flag` have
  the same requirement. Adding a `LockedMap` entry requires it to be
  write-locked by the caller, and removing one requires its write lock. State
  outside lock cells is covered field by field below.
- **P3 Two-phase shape (Checked).** `LocalContext` allows acquires only in
  `Acquire`. The first release, `enter_kernel_view_release`, a successful
  `try_wlock_and_mark_kill`, and an atomic load of a word no lock covers
  (`TrustedAtomicUsize::load`) each end that phase. Stores to the hardware
  CR3/PCID words and CPU TLB flushes require `Release`.
- **P4 Events between sections (Checked).** Every event that is not a kernel
  section keeps `inv()` and stays within `kernel_step_boundary_framing` of
  every other thread between its sections: trap entry, return, and divert;
  register and return-value writes; CPU TLB, IOTLB, and context-cache fills;
  user stores issued and committed; DMA issued and completed; and the
  running-to-idle and wake IPIs (the `*_implies_inv_preserved` and
  `*_implies_kernel_step_boundary_framing` lemmas in
  `src/kernel/kernel_env_step_spec.rs`). The IPI lemmas take the invariant
  after the IPI as a premise, because the IPI runs inside the sender's
  section.

### Reduction (Checked)

By P1 and P2, an access of a section to an object it holds commutes with
every step of every other section, since no other section can reach that
object until the lock is released. An acquire commutes with later steps of
other sections (a right mover), and a release with earlier ones (a left
mover). By P3, a section is a run of acquires and accesses, one action that
ends `Acquire`, and then accesses and releases. Hence any interleaving can be
reordered, without changing what any section reads, until each section runs
contiguously at the action that ends its `Acquire` phase. This is the
two-phase-locking case of Lipton's reduction.

The crate `atomicity/` on branch `proofs` checks this step on a model of the
lock cells (`atomicity/src/model.rs`, `trace.rs`): a section state maps each
object to its value, lock holder, and kill mark or dynamic owner, and the
steps are the lock primitives, the accesses, and the CR3/PCID word
accesses. `movers.rs` proves the mover class of each step kind, one
commutation lemma per row of its table. A section commits at its first left
mover or non-mover, and the serialization orders the steps stably by the
commit position of their section.
`well_phased_valid_trace_implies_serialization_valid_serial_and_equivalent`
(`reduction.rs`) proves that the serialization is a valid serial trace that
ends in the same state and in which every CPU observes the same values. It
assumes that the trace is valid, that at its start every held 2M window has
its table held by the same CPU, that each CPU's sections are two-phase (right
or both movers before the commit step, left or both movers after it), and
that no pair of steps the serialization reorders is a reported cell (O4).
`refine.rs` proves that each primitive's contract is a model step, except for
the primitives listed in its header (O1, O4).

The mechanization found one place where the kernel's specs claimed more
than any serialization gives. A `dynamic_wlock` refused with `DepthConflict`
observes the owner of another CPU's write hold, and that CPU's section may
not have committed yet, so no serialization explains the observation. The
result specs now admit `ErrorContainerLockOrderConflict` without reference to
the entry state (`SystemCalls.md` R9), and the model treats the refusal as a
both mover that observes no state. That a shallower live holder existed at
the instant of the attempt is Trusted, and the liveness crate takes it as a
witness hypothesis.

An atomic load that ends `Acquire` reads a word that other CPUs store
concurrently, so it is not a mover, and P3 makes it the section's only
non-mover. For the hardware CR3/PCID words, the comments on
`TrustedAtomicUsize::load` and `store` (`src/cpu/cpu_hw_cr3_pcid_cells_t.rs`)
argue the ordering: every store that enters a flushable PCID runs inside the
critical section of that PCID's needflush entry, which every flusher holds
when it loads the word. The model treats a word access covered by its
needflush entry as an ordinary covered access, a both mover. A store that
leaves a PCID (`block_current`, the running-to-idle IPI) is covered by no
entry and stays a non-mover; a flusher's load reordered across it may see a
stale word and flush once more. This pair is a reported cell, and the
argument for it is Trusted.

### Coverage of `KernelK`

| Field | Representation | Guarded by | Status |
|---|---|---|---|
| `irt` | `TokenLock<IommuRootTable>` | root-table lock; the IOMMU reads context entries without it | Checked; hardware reads below |
| `pt_mp` | `LockedMap` with per-CPU reader slots | each table's big lock | Checked |
| `pt_lower` | tracked map of each table's L2 and L1 pages | writers in `subsystem_mutation_pagetable_map.rs` require the big lock and the 2M window lock; readers require no lock | Checked for writes; reads covered by convention only (O1), reported by the refinement: no hold in their contracts |
| `it_mp` | `LockedMap` | each IOMMU table's lock | Checked |
| `pg_arr` | `LockedArray`, fixed domain | each page's lock | Checked |
| `cpu_arr` | `LockedArray`, fixed domain | each CPU's lock; the ghost slot `Option<CpuId>` has none | Checked; ghost below |
| `pcid_needflush` | `LockedArray2D` | each `(cpu, pcid)` entry's lock | Checked |
| `cpu_offline_mp` | `UnLockedMap` of per-container flag tables | per-CPU flag locks; membership has no lock of its own, and removal requires that no other thread holds a flag lock | Checked; membership is ghost |
| `cpu_hw_cr3_pcid` | one atomic word per CPU | no lock: the owner stores in `Release`, and a load ends `Acquire` | Checked for accesses covered by a needflush entry, up to the trace hypothesis on one word (O4); the leaving store is Trusted |
| `cpu_op` | tracked ghost: running state and store buffers | written only by trusted step entry and exit, the IPIs, and events | Trusted; ghost |
| `cpu_regs` | tracked ghost | written only by trap events | Trusted; ghost |
| `cpu_trap_frame` | tracked map of trap-frame permissions | slot `c` moves only with CPU `c`'s own `LocalContext`; the kill IPI returns a remote slot | Checked; IPI Trusted |
| `ctn_mp`, `prc_mp`, `thrd_mp` | `LockedMap` with read-only data and a ghost slot | object lock; read-only data is immutable | Checked; ghost below |
| `ep_mp`, `pcid_allc_mp`, `cpu_set_mp` | `LockedMap` | object lock | Checked |
| `sched_mp` | `UnLockedMap` of schedulers | per-CPU shard locks; membership as for `cpu_offline_mp` | Checked; membership is ghost |
| `allc_4k_mp`, `allc_2m_mp`, `allc_1g_mp` | `UnLockedMap` of allocators | quota, per-CPU cache, and global-pool locks; the ghost `total_free_pages` is set by the trusted `set_total_free_pages_ghost` without a lock | Checked; ghost below |
| `cpu_tlb` | ghost TLBs and paging-structure caches | fills by hardware, no lock; flushes by trusted primitives in `Release` | Argued below |
| `iommu_tlb` | ghost IOTLB, context cache, and pending DMA | fills and DMA by hardware; invalidations require a root-table or IOMMU-table lock | Argued below |
| `rt_ctn` | pointer | written only at init (by inspection) | not enforced |
| `dflt_pt`, `pci_bars` | `&'static` read-only data | immutable | Checked |

### Ghost state (Argued)

Ghost and tracked state is erased, so it cannot change what a section reads
or does, and the reduction above concerns exec actions only. The proofs
therefore describe the serialized execution, and ghost state is defined on
that execution rather than on the real one. This covers the ghost slots of
lock cells (`update_ghost` needs no lock), the membership of `LockedMap`,
`UnLockedMap`, and `pt_lower`, `total_free_pages`, and the ghost hardware
models `cpu_op`, `cpu_regs`, `cpu_tlb`, and `iommu_tlb`. The one condition is
that every exec read returns the same value in both executions, which P2 and
P3 give for lock-covered state.

### Hardware state (Argued)

Hardware runs concurrently with sections, not only between them. The model
places each hardware event at a boundary (P4), which is sound if the event
commutes with the section it actually lands in.

This is the remaining Argued part of the reduction. The model of
`atomicity/` has the events as steps with no footprint (`Env`), and giving
them footprints (its Phase 4) is not done.

- **Trap events and register writes** change only the CPU's own running
  state, registers, and trap-frame slot. Kernel code on other CPUs reaches
  these only as ghost state or not at all, so the events commute with other
  sections.
- **TLB and IOTLB fills** cache only present entries of the table the CPU or
  domain runs (`cpu_tlb_within_may_cache`, `iommu_tlb_within_may_cache`; the
  walker semantics are Trusted). Take a fill inside a section S that writes
  that table. A fill that reads an entry before S's write moves to before S,
  and one that reads the value S leaves moves to after S. A fill of an entry
  that S later removes is stale until S flushes it:
  `pagetable_window_stale_cpus_only_when_locked` and
  `pagetable_table_stale_cpus_only_when_write_locked` allow stale CPUs only
  while the window or table is locked, so S flushes them before it releases
  the lock. The flush contracts let the walker refill at once from the state
  at the flush. Hence a mid-section fill produces a TLB that the serialized
  execution also allows, provided every TLB fact a section's proof carries is
  stable under fills of present entries (O3).
- **User stores and DMA** write memory through cached translations
  (`pending_stores_covered_by_tlb`, `pending_dma_covered_by_iotlb`). A remote
  flush runs in the target's NMI handler, which drains its store buffer, and
  an IOTLB invalidation drains the domain's pending DMA. That a section never
  reads or writes memory that a pending store or DMA can reach is not written
  out (O2).

### Open items

- **O1 Page-table reads below L3.** `get_entry_l2`, `get_entry_2m_l2`,
  `get_entry_l1`, and `get_nonempty_entry_l1`
  (`src/pagetable_concurrent/pagetable_concurrent_util.rs`) take a
  `&PageTableLower` and require no lock. A window holder writes those entries
  while it holds the big lock only in Read mode (`pagetable_map_insert_2m`),
  so a reader is covered only if it holds the big lock in Write mode or the
  window's lock. `mmap_2m_precheck` states this in its doc comment ("under a
  read lock the caller holds the range's 2M windows") but not in its
  `requires`. A hand audit of every call site (2026-12-04) found each one
  covered: it holds the big lock in Write mode, or it locks the windows it
  reads before reading. Verus does not check this, so a new caller that
  skips the window lock would still verify. The refinement reports the gap:
  `refine.rs` has no lemma for these readers, nor for `get_l2_entry_word` and
  `get_l2_entry_word_write_held`, because their `requires` names no hold of
  the window.
- **O2 User memory.** No written argument yet that a section never reads or
  writes memory that a pending user store or DMA request can reach.
- **O3 TLB facts inside a section.** The fill argument needs every TLB fact
  carried inside a section to be stable under fills of present entries. Only
  the flush contracts are known to have this form.
- **O4 Mechanization (closed for the reduction).** The reduction step is
  Checked (see Reduction). Three things stay assumed. First, the trace
  hypotheses for the cells that `movers.rs` reports: word steps on one word
  by two CPUs with a store among them, since the model does not tie a
  needflush entry to its word; id reuse, i.e., a remove and then an insert of
  one id; an insert or a removal of an object against another CPU's refusal,
  release, or covered access of it; and `unkill` against a refused acquire of
  the marked CPU, which the IPI protocol orders. Second, that the model
  matches the code: every exec access to shared state goes through a
  primitive that refines to a step. The header of `refine.rs` lists the
  primitives with no lemma (besides O1: `borrow_rodata`, `UnLockedMap::borrow`
  and `insert_with_perm`, and the remote store of the running-to-idle IPI)
  and two contract gaps (`LockedArray::unkill`, `LockedMap::mark_kill`).
  Third, P1.
- **O5 Connection to the boundary contract.** The rely and guarantee
  corollaries in `reduction.rs`
  (`serial_valid_trace_implies_held_cells_unchanged_across_other_sections`,
  `every_section_preserves_implies_holds_at_every_section_start`) are proved
  on the model only. They are not yet connected to the contract of
  `kernel_step_boundary_raw`, which needs a projection of the whole `KernelK`
  to a section state. The refinement stops at the cell level: `refine.rs`
  defines `kernel_k_cell` but not `kernel_k_to_section_state`.

## Killing objects

Some kernel objects can be destroyed (containers, processes, threads,
endpoints, ...). Their lifecycle ends with the underlying memory being
retyped back into a raw page permission (2 MiB for a container, 4 KiB for
most others) and returned to the allocator.

### Lifecycle

A kill spans several kernel-view atomic sections (see `SystemCalls.md`
§17–19):

1. **Mark.** `try_wlock_and_mark_kill` takes the wlock of an unmarked
   object and stamps `killer_info` in one runtime step; it fails if the
   object is already marked. `mark_kill` marks an object the caller already
   write-holds. From this point, every other thread's `*_unless_killed` lock
   on this object fails.
2. **Sink the id.** A marked object reports the minimal lock id
   `(High, High, KILLED_LOCK_MAJOR = 0, minor)` (`src/define/lock_id.rs`);
   the caller moves its typed-map entry with `update_lock_id`. The killer can
   therefore keep it held across sections and still acquire every ordinary
   lock afterwards.
3. **Cleanup.** The killer runs the kill logic over several sections while
   the marked object stays write-held.
4. **Retype.** A trusted `retype_*_rwlock_to_*_page_perm` primitive (e.g.
   `src/proc/thread_util_t.rs`) consumes the rwlock storage, returns a raw
   page perm, and removes the held entry from `lctx`. The address that used
   to be an `RwLock<T>` is no longer one.

### Mark and retype are both Release operations

Two distinct events in this lifecycle change what other threads can
observe.

- **Mark** is a Release transition. It flips `*_unless_killed` from
  "succeeds" to "fails", which is externally observable:
  `try_wlock_and_mark_kill` ends in `Release`, and `mark_kill` requires
  `Release`.
- **Retype-from-object** requires `Release`. It consumes the rwlock storage
  and produces a raw page perm. By the time it runs, cleanup has already
  removed every pointer to the object, so retype itself doesn't expose new
  information — it's a resource-consumption operation that lives inside the
  Release phase, not a fresh Release transition.

The mark is U-visible as the object's `killed` field in `KernelU` and is
recorded at the next boundary like any other change.

Note: **retype-to-object** (raw page → new `RwLock<T>`,
`retype_page_perm_to_rwlock`) is *not* a Release. The new object is born
wlocked by the caller, reachable only through wlocks the caller already
holds, so no other thread can observe it. It first becomes externally
visible at the eventual unlock, which is a normal Release in the existing
sense. Retype-to-object requires the `Acquire` phase and preserves it.

So the contract for the verified `LockedMap::try_wlock_and_mark_kill`
wrapper (`src/locks/locked_map.rs`) is:

```text
requires:
  wlock_requires(obj, lctx)        // !obj.locked_by(lctx), lctx Acquire
  !obj.being_killed() ==> lctx.lock_id_acyclic(lock_id_by_key(key))

ensures (failure): obj was already being_killed; obj and lctx unchanged
ensures (success):
  !old.being_killed(), !old.locked()
  new.being_killed(), new.killer_info() == Some(killer_info)
  new.locking_thread() is Write{thread_id, lock_id}
  view, view_rodata, view_ghost unchanged
  lock_id_by_key(key) == (High, High, KILLED_LOCK_MAJOR, [key])
  new(lctx).kernel_view_locking_state() is Release   // mark IS the release
  typed map gains (old lock id, Write)               // caller then update_lock_id
  lock_perm minted
```

Note the asymmetry with `wlock`: a successful `try_wlock_and_mark_kill`
acquires the wlock perm *and* flips kernel-view to `Release`, so within
the same section the killer cannot acquire any further locks.

The retype-from-object primitives run in Release phase and do not flip
the phase further:

```text
requires:
  object write-held by lctx, lock_perm matches the wlock
  old(lctx).kernel_view_locking_state() is Release

ensures:
  the RwLock<T> storage is consumed
  a raw page perm is produced
  the held entry is removed from lctx
  new(lctx).kernel_view_locking_state() unchanged
```

### Temporal safety of pointers

The protocol guarantees no other thread holds a pointer to the killed
object when retype runs. The argument has three pieces:

1. **inv() at section end.** The kernel invariant says every reference in
   the kernel points to a live object. After retype the killed object no
   longer exists, so any thread that still held a reference to it would
   leave the inv unsatisfiable. The mandatory inv() check at the section
   boundary therefore enforces cleanup completeness.
2. **Marked objects reject new holders.** After the mark, every other
   thread's `*_unless_killed` lock on the object fails, so no other thread
   starts using it.
3. **Cross-section pointer leakage is blocked by the section-boundary
   wipe.** No raw pointer survives across sections without re-derivation
   from current kernel state, and the post-kill kernel state has no
   entry for the killed object.

So the temporal safety guarantee — "no use-after-free" — falls out of the
existing inv mechanism plus the section-boundary wipe. There is no kill-
specific runtime check.

### Once marked, the object cannot be revived

`killer_info.is_some()` is one-way except on CPU locks: only
`LockedArray::unkill` on a CPU clears a mark (remote cpu to idle); every other
object keeps its mark until it is destroyed (`src/locks/lock_array.rs`).
`wunlock` does not require an unmarked object and preserves the mark; the
kill paths keep each marked process or thread write-held until its retire or
reclaim step (`SystemCalls.md` §18). There is no "abort kill, restore
object" path.

### Lock-id continuity

`LockId.minor` is `addr` for most objects (see `LockId.md`). After retype
the address is recycled and may later host a fresh, unrelated object with
the same `LockId.minor`. Lock IDs are therefore unique only across
simultaneously-live objects, not across time. Proofs that say "this is
the same `LockId` I had earlier" must be backed by continuous lock
holding (which the typed lock maps and the boundary's `held_*_unchanged`
framing provide within a syscall) rather than by ID equality alone.


## Bi-directional relations

Most kernel invariants are bi-directional relations between two object
collections (e.g., container ↔ process, thread ↔ endpoint, page ↔ thread).
The standard skeleton:

```rust
forall|c_ptr|
    container_map.contains(c_ptr) ==>
    /* forward: c.owned_processes ⊆ process_map.dom(),
                cross-link to root_process, etc. */

forall|c_ptr, p_ptr| where c.owned_processes.contains(p_ptr) ==>
    /* derived field consistency: p.owning_container == c_ptr,
                                  p.container_depth == c.depth, etc. */

forall|p_ptr|
    process_map.contains(p_ptr) ==>
    /* backward: p.owning_container ∈ container_map.dom(),
                 c[p.owning_container].owned_processes.contains(p_ptr) */
```

Three clauses, two directions. Each side independently asserts both
directions, which is what makes the relation bi-directional.

Structural pattern:

- **Forward link** = ghost set/seq on the parent, often in the lock-free
  `view_ghost()` (e.g.,
  `ContainerGhost.owned_processes: Ghost<Set<RwLockProcessPtr>>`).
- **Back link** = pointer/seq on the child, often in `view_rodata()` for
  immutability (e.g., `ProcessRO.owning_container: RwLockContainerPtr`).
- **Triggers** match the lookup chain: when the formula does
  `m.spec_index(k).view().some_field`, that's the trigger.

Special cases worth knowing:

- **Page state-as-link.** When one side is a `Page`, the page's *address*
  is the link. `container_map.contains(addr_of_page)` says "the container
  exists at exactly this page's address." See `pages_container_spec.rs`
  for the canonical shape.
- **Page state with payload.** `Owned4k{thread_ptr}` is read as
  `state is Owned4k && state->Owned4k_thread_ptr == ...` (e.g.,
  `page_object_owner_spec.rs`). Verus auto-generates the `_thread_ptr` accessor
  from the variant.
- **Multi-hop / tree relations.** `container_thread_spec` uses both
  `owned_threads` (direct) and `owned_indirect_threads` (transitive
  closure). The back-link is a `Seq<RwLockContainerPtr>` (the thread's
  ancestor list), not a single pointer.

## Opaque spec functions

Spec functions whose bodies should not be auto-unfolded by the SMT solver
are marked `#[verifier::opaque]`. Callers who need the body unfolded write
`reveal(spec_name);` inside a proof block.

```rust
#[verifier::opaque]
pub open spec fn FOO(...) -> bool { /* body */ }

// elsewhere:
assert(FOO(...)) by { reveal(FOO); };
```

This is a performance/automation control mechanism — a heavy `forall` body
unfolding everywhere causes quantifier blow-up. It's *not* about modular
abstraction (`closed` is for that).

When an exec function needs many specs unfolded, batch the reveals at the
top:

```rust
{
    proof {
        reveal(spec_a);
        reveal(spec_b);
        reveal(spec_c);
    }
    // function body — all reveals stay in scope
}
```

Use opaque on:

- Bi-directional relations (`container_process_wf`, etc.)
- Tree-shape predicates (`container_root_wf`, `container_uppertree_seq_wf`)
- Anything with quantifier-heavy body that's used as a kernel-inv constituent

Do NOT use opaque on:

- Top-level conjunction wrappers like `container_tree_wf` (just ANDs the
  parts together — the parts are opaque, the wrapper is open).
- Simple structural predicates (auxiliary helpers that should unfold freely
  inside their module).


## Trusted IOMMU boundary

The verified model treats the VT-d hardware through a few trusted
(`external_body`) operations and boot checks; everything else about DIDs,
anchors, and caches is proved. The anchor-DID items below come from
Batch 3 (workspace run #34166, noninterference run #34165, monolith run
#34167).

- Context-entry stores (`src/iommu/root_table.rs`):
  `IommuRootTable::publish_context_entry` writes a context entry as two
  aligned volatile 64-bit stores, the upper word (DID, address width) first
  and the P-carrying lower word last, so a remapping unit never sees P with a
  stale upper word; `clear_context_entry` clears the lower word first. The
  compile-time layout assertions pin the word offsets.
- Cache model (`src/iommu/iotlb.rs`): `IommuTLB` is ghost state, one IOTLB
  per DID and one context cache keyed by B/D/F with the cached `(root, DID)`;
  `IommuTLB::inv` requires exactly the valid DIDs as domains and only valid
  B/D/F keys with valid DIDs in the cache.
- `IommuTLB::invalidate_domain(did)` (FFI `veriflat_iommu_invalidate_domain`,
  root-table lock held): drops every cached B/D/F tagged `did`, then empties
  domain `did`; the hook issues a domain-selective context-cache
  invalidation, then a domain-selective IOTLB invalidation, on every unit,
  each awaited.
- `IommuTLB::invalidate_iotlb_domain(did)` (new; FFI
  `veriflat_iommu_invalidate_iotlb_domain`, an IOMMU-table lock held):
  empties domain `did` only and keeps the context cache. A platform spinlock
  serializes the two hooks. The global IOTLB flush primitive is gone.
- The step boundary keeps `iommu_table_tlb_entries_present` for write-held
  IOMMU tables: hidden leaves are never re-cached (`CAP.CM = 0`).
- Boot (`boot/kernel/src/iommu.rs`, unverified Rust) fails closed: each unit
  must report `CAP.CM = 0`, `CAP.RWBF = 0`, `CAP.ND >= 6` (16-bit DIDs),
  4-level SAGAW, `ECAP.QI`, and `ECAP.IR`, keep its registers inside the
  mapped page, and start with translation and interrupt remapping off; the
  root table address must be 4 KiB-aligned below 48 bits (RTADDR, legacy
  mode). Every invalidation goes through the unit's invalidation queue, and
  `domain_id` panics on a DID at or above 2^16 instead of masking it. Every
  IOTLB invalidation drains the domain's pending DMA reads and writes (DR,
  DW), so each unit must also report `CAP.DRD` and `CAP.DWD` (bits 55 and
  54). A unit with `ECAP.C = 0` gets every store into a structure it reads
  written back (`veriflat_iommu_flush_to_memory`).
- Pending writes (K only, not user-visible): `CpuOpArray::store_buffers`
  holds each cpu's issued and uncommitted user stores (`PendingStore`) and
  `IommuTLB::pending_dma` the translated and uncompleted DMA requests
  (`PendingDma`). The environment events `kernel_k_user_store_issued` /
  `_committed` and `kernel_k_dma_issued` / `_completed` add and remove them.
  The trusted contracts drain them: granting a cpu its own cpu lock
  (`enter_step`), a remote flush taken in the NMI handler
  (`flush_remote_pcid`, `flush_remote_va_range`), and the IPI of
  `ipi_remote_running_to_idle_raw` empty that cpu's store buffer; an IOTLB
  invalidation of a domain (DR and DW set) drops that domain's pending DMA.
  `KernelK::inv` keeps every pending write behind a cached translation
  (`store_buffers_empty_in_step_or_off`, `pending_stores_covered_by_tlb`,
  `pending_dma_covered_by_iotlb`), and
  `kernel_inv_implies_pending_writes_target_mapped_or_bar_pages` concludes
  that each pending store reaches a mapped page of its size or a PCI BAR
  page and each pending DMA request a Mapped4k page.

## Open items

- The `ipi_remote_running_to_idle_raw` IPI wait is `external_body`; TODO at
  `src/cpu/atomic_pcid_cr3.rs:62` to model it as a virtual lock in the lock
  order.
- 2M/1G user mappings are not modeled; kill and thread_exit reclaim remove
  only 4K leaves (`src/kernel/memory_management/process_emptied_tables_spec.rs:6`).
- Demand paging: `PageFault { vaddr }` IPC payload TODO
  (`src/proc/thread_def.rs:1004`).
- `wlock`/`wunlock` on `PPtr<RwLock>` in `src/locks/locked_points_to.rs`
  (lines 37–39, 60–62) are `external_body` raw-pointer glue (TCB).
