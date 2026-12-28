# Lock model

- `LocalContext` has typed held-lock maps plus one exact pair ledger:
  `Set<(LockId, KernelObjId)>`. Do not add object-only sets, scalar lock-id
  sets, or another pair ledger.
- `typed_lock_maps_aligned(k, lctx)` aligns each physical object family with
  its typed map. The typed maps are the only held-lock ledger; lock mode and
  the exact dynamic id are both represented there. `lock_id_acyclic` and
  `held_lock_majors_lt` quantify directly over every typed map.
- Acquire inserts the exact typed entry and current pair; unlock removes both;
  a dynamic-id change overwrites the typed entry and replaces the pair during
  the transition. Producers close both alignments at their wrapper boundary.
- Lock membership, counts, scopes, and finish conditions read typed maps.
  Deadlock checks and major bounds quantify only the exact pair set. Syscalls
  and transitions do not reveal either alignment or rebuild it manually.
- Upper-layer contracts, assertions, and loop invariants express thread-held
  ownership through typed-map membership and `typed_lock_map_contains_mode`.
  This includes `locked_by`, `rlocked_by`, `wlocked_by`, and their `_thread`
  variants. Alignment and lock-order (acyclic) reasoning belongs in lock
  (locker/unlocker) and update wrappers: they derive physical ownership from
  alignment locally and may export physical `locking_thread()` facts, and
  callers may pass such physical facts on instead of re-deriving them. Callers
  do not re-prove lock order that a lock wrapper already checks. Preserve the
  distinction between absence and non-Write mode.
  Physical predicates remain in the lock model, alignment definitions, and
  low-level operation proofs, including `all_objects_unlocked` below.
  Permission-token matching remains separate from typed ordering-lock ids.
- Do not restore the deleted per-object `*_objects_unlocked` and
  `*_unlocked_except` families, exact held-lock-set wrappers, or CPU-context
  bundles over facts available directly from typed maps and object fields.
- Keep the approved `all_objects_unlocked`, `no_locks_held`,
  `holds_no_allocator_locks`, and `allocator_caches_unlocked` predicates.
  `allocator_caches_unlocked` describes physical cache locks; the allocator
  predicate on `LocalContext` describes that context's held quota, cache, and
  pool locks. These are distinct guarantees, not interchangeable empty-map facts.
- Preserve the approved held-object, read-only-field, invariant-field, quota,
  and operation relations, low-level map/array `unchanged_except` relations, and
  existing EOF optimizations. Judge each by its meaning and consumers, not its
  name. New framing specs and framing lemmas require approval; ordinary edits
  to function `requires`/`ensures`, including typed-map preservation clauses,
  do not. Approval to retain an existing abstraction does not authorize a new one.
- `LockId` equality is structural and its order is concrete and
  lexicographic: container owner, process owner, major, minor. `LockOwnerId`
  is `Min < Some(depth) < None`; there is no wildcard. `None` is an
  intentional ownerless component, not a fallback. Owner components come from
  `OwnerSource::{Payload, Fixed, Dynamic}`; the live per-family mapping is
  summarized in `LockId.md`.
- `Dynamic` is only the container's process component and is an acquisition
  policy, never a final owner. A dynamic write acquisition requesting `r`
  reports the kill record first, returns `DepthConflict` at once for a live
  holder `h < r`, waits and rechecks for `h >= r`, and on a free lock records
  `r`; unlock clears it. Ordinary container locks request the current process
  depth and stutter with `ErrorContainerLockOrderConflict`; marking a deeper
  container requests `Min`; a new child container is published with
  `Some(0)`. `ContainerU.write_owner` projects the recorded owner.
- Lock-free-visible words change only at commit points. This covers a word that
  another cpu reads without holding the lock that protects it when the value
  read decides a return value or U-visible state; spinning until a lock is free
  decides neither. A store that makes the word show a value such a reader acts
  on (a kill mark, a recorded container owner) is made by a trusted primitive
  that ends the Acquire phase (`dynamic_wlock`, `try_wlock_and_mark_kill`) or
  requires the Release phase (`mark_kill`), so the section acquires nothing
  after it. A store that withdraws such a value (clears the mark or the owner)
  is made by a trusted primitive that requires the Acquire phase
  (`dynamic_wunlock`, `unkill`, and the running-to-idle IPI that opens the
  `unkill` section), so the section releases nothing before it. A set and its clear
  therefore never share a section: a step boundary lies between them, and the
  state there shows the word set. When a reader acts on the word's absence
  without the lock (the hardware walker on a page-table entry), absence is such
  a value: the store that ends it requires the Acquire phase, and the store
  that restores it ends the Acquire phase. A reader's acting load happens in
  its own Acquire phase (a hardware reader acts in one atomic event), and when
  the value it acts on can be withdrawn, the reader acquires nothing after that
  load. A word no other cpu can read yet (an object born write-held by a
  retype) is exempt until it can be read. The pending vectors of a cpu
  (`CpuInterruptState.pending`) decide no return value, but the cpu's own
  hardware reads them without a lock and the halting invariants depend on
  them, so they follow the same rule: a delivery acts on presence, so the
  wake-up sends (`ipi_wake`, `ipi_wake_for_work`) require the Release phase;
  `sti; hlt` may halt in the model with a vector still on its way
  (`kernel_k_sti_hlt_executed`), so nothing acts on absence; only the cpu's own
  delivery clears a vector. A trusted primitive that cannot meet this is
  listed in `TrustedBase.md` with the assumption it rests on; TrustedBase §9
  lists every word this rule covers, the pending vectors included.
- Thread ownership metadata never disappears. Running, scheduled, and blocked
  states use their established dynamic lock-id majors; a `None` owner
  component changes only lock ordering and does not restrict IPC topology.
- Container-scoped transitions may hold a non-empty set of CPU locks when every
  CPU belongs to that container. Process/thread scopes require at least one CPU
  carrying the target process; the remaining held CPUs are contextless or carry
  that same process. Exclude `Off` CPUs from these ordinary scopes.
- Container CPU membership and closed slots live in `KernelK.cpu_set_mp`;
  `ContainerRO.cpu_set` discovers the independently locked 4K object. CPU-set
  locks follow mapped pages and precede schedulers. Their owner components
  are `None`; acquire multiple CPU sets in increasing pointer order.
- `CPU_LOCK_MAJOR_OFF` is the terminal major. `wlock_off_cpu` requires the
  owning CPU-set write lock and a closed slot in that set. Keep it above the
  ordinary object-lock majors; do not use it to justify acquiring another
  ordinary object lock afterward.
- An Off CPU has no current process or thread and no dirty records for valid
  non-default PCIDs. A shutdown transition must establish this before
  publishing Off; CPU ownership transfer preserves the cleared state.
- Do not infer local lock state backwards from alignment. Lower-level lock
  operations should expose target state, id changes, ledger changes, and
  unchanged fields directly.
- At a kernel-step boundary, frame held objects explicitly. Preserve
  `all_objects_unlocked` directly rather than deriving it from an empty ledger.
  Besides held objects, the trusted boundary keeps only own-cpu hardware state
  while that cpu is `InStep`: its hardware cr3/pcid word, its `cpu_trap_frame`
  slot, and its extended registers `cpu_fp[own]`.
- Extended registers (FP) move only inside a step that write-holds the own
  cpu: a leaving thread that uses FP is saved into its area (`fp_save_own`,
  not for a thread that never runs again), and the cpu either restores the
  entering FP thread's area or resets and disables (`fp_switch_own`,
  `fp_off_own`); `cpu_fp_wf` keeps every cpu without a thread disabled and
  every disabled cpu in the initial content, and `thread_cpu_wf` ties a running
  thread's `uses_fp` to its cpu's `fp_on`. The running-to-idle IPI resets and
  disables the target without saving. U shows the content as `ThreadU.fp`
  (`cpu_fp[c]` for a thread RUNNING on `c`, its area otherwise, `None` without
  FP and for KILLED or ZOMBIE threads); user code writing it is the env event
  `kernel_k_fp_regs_written`. A switch step keeps each thread's `fp`, so its K
  step relation states the `cpu_fp` change and the leaving thread's saved area.
- The PCID allocator lock and the PCID counter-cell locks are step-internal:
  every path acquires them (new_container creates its allocator write-held) and
  releases them (kill_container's retire consumes them with the allocator page)
  inside one kernel step, before the next `kernel_step_boundary_*` or
  `end_kernel_step_*`. That is why `KernelU` does not project them and their
  mode changes fold into the enclosing step; holding either across a step
  boundary would make it user-visible and is a model change. Every
  step-boundary wrapper and `end_kernel_step_raw` requires
  `pcid_allocator_lock_map()` and `pcid_counter_lock_map()` empty, so helpers
  that reach a boundary carry both facts in their `requires`.
- Never key an invariant on a thread's `SyscallProgress`
  (`thread.syscall_progress is X ==> <facts about other objects>`). What a
  multi-step syscall leaves behind across a step boundary is recorded in the
  affected object's own (ghost) state, for example a container or process ghost
  kill flag, and that object's invariant constrains it. `SyscallProgress` stays
  in step specs, trace lemmas, and exec contracts.
- U step boundaries follow the coarsest-span rule in `AGENTS.md`.
- A CPU offline request cell has the fixed owner `(Some(container depth),
  None)`, so it follows the process and thread locks of that container. The
  self-offline check probes the cell under the cpu lock and releases it, holds
  the cpu across a boundary (Hold step), then locks the process and thread
  unless killed and reacquires and rechecks the cell. Its trace is empty on an
  early Continue, otherwise Hold plus Release or Hold plus went-off; the
  decision and the flush label read the post-boundary state.
- `KernelU` projects the outer physical lock mode as
  `LockStateU::{Unlocked, ReadLocked, WriteLocked}` on containers, processes,
  threads, endpoints, CPUs, and both page-table views, and each container's
  CPU-set lock as `ContainerU.cpu_set_lock`, plus the container's dynamic
  `write_owner`. Complete snapshots and traces retain these; record
  changes only at existing kernel boundaries and syscall finish.
  `kernel_u_nonlock_fields` normalizes only these lock fields,
  and `KernelSteps::nonlock_view` filters lock-only transitions for business
  contracts. Never use the normalized projection for actual snapshots or
  recording. The strict no-step wrapper also requires equal observable modes.
