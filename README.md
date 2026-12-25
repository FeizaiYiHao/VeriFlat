# VeriFlat

VeriFlat models kernel objects, locking, memory management, and syscall
transitions in Rust and verifies their contracts with Verus.

## Source layout

- [`KernelK`](src/kernel/kernel_k_define_spec.rs) holds concrete kernel state.
- [`KernelU`](src/kernel/kernel_u_define_spec.rs) projects CPUs, containers,
  processes, threads, endpoints, the IOMMU root table, CPU TLBs, and IOTLBs
  into the abstract user state.
- [`K wrappers`](src/kernel/kernel_step_wrappers.rs) prove how concrete
  operations change that projection and record the resulting kernel steps.
- [`Kernel implementations`](src/kernel/implementation/) contain allocation,
  mapping, object creation, and syscalls; [`locks`](src/locks/) contains the
  lock primitives and `LocalContext`.

The monolith and split Cargo workspace use the same sources. Shared definitions
and primitives belong to kernel core; allocation, mapping, and syscall crates
follow the dependency boundaries in the
[build skill](.codex/skills/veriflat-build/SKILL.md).

## Branches

- `main`: the kernel (`src/`, `crates/`), what it needs to boot under QEMU or
  on hardware (`boot/` loader, kernel glue, serial driver, `vsys`), and the
  small `boot/dom0`, which says hello and runs one short self-test per syscall
  (`boot/run.sh`).
- `proofs`: `main` plus the theorem crates `noninterference/`, `liveness/`,
  `usermem/`, `deadlockfree/`, and `pagesafety/` (page partition and TLB
  safety from the kernel invariant), each verified by its own script
  (`<crate>/verify-*.sh`) or all five by `./verify-theorems.sh`, and the
  step-bound clauses in `src/`.
- `bench`: `main` plus the benchmark dom0 (`boot/dom0-bench`), the device
  drivers (`boot/ice`, `boot/ice-linux`), and the benchmark scripts
  (`boot/bench/`).

## Verification

The `verus` submodule tracks the `veriflat-verus-perf-series` branch of
[FeizaiYiHao/verus](https://github.com/FeizaiYiHao/verus), upstream Verus plus
front-end, SMT-scheduling, and pipelined-erasure performance changes. It needs
Rust 1.99.1 and Z3 4.16.0 at `verus/source/z3`:

```sh
git submodule update --init verus
cd verus/source && source ../tools/activate && vargo build --release
```

```sh
./verify-workspace.sh
./verify.sh --num-threads 32 --time
python3 -B -m unittest discover -s tests -p 'test_*.py'
```

See [AGENTS.md](AGENTS.md) and the repository-owned skills it routes to for
proof discipline, focused verification, performance comparisons, and handoff.

## Concurrent interleaving between kernel sections

[`KernelK::kernel_step_boundary_raw`](src/kernel/kernel_k_define_spec.rs) models
concurrent interleaving between a completed `Release` section and the next
`Acquire` section. Its contract preserves objects whose locks remain held and
allows other state to change subject to the boundary's explicit guarantees.
Proofs across this boundary use those guarantees and subsequent lock contracts
to determine which earlier facts remain available.

[`LocalContext`](src/locks/local_context.rs) records held locks in typed maps, one per
object family, holding the exact dynamic `LockId` and mode. `typed_lock_maps_aligned`
relates the typed maps to the kernel objects, and the acyclicity check for a new lock
quantifies over those maps directly. Lock operations maintain the alignment, and the
boundary preserves it.

## Invariant obligations and trusted boundaries

The caller must establish `KernelK::inv()` and both lock alignments before
the raw boundary. The boundary guarantees them again after the modeled
interleaving and restores the `Acquire` phase. It is an `external_body` proof
function: preservation by concurrent execution is part of the trusted model.
The current source contains no explicit `assume(...)` or `admit()` calls.

[`KernelSteps`](src/kernel/kernel_step_wrappers.rs) records changes to the
user projection, `kernel_k_to_kernel_u`. At a boundary, it records the completed
section's change before refreshing the snapshot after interleaving. At syscall
exit, the `end_kernel_step_*` wrappers record the final section without introducing another
interleaving point. Sections whose user projection is unchanged add no user step.
The recording and operation-specific projection proofs are verified in the K
wrappers. The raw interleaving boundary remains trusted; callers use K-state
conditions to establish each wrapper's user-visible transition.

The trusted code also includes low-level lock and memory primitives and permission
construction using `Tracked::assume_new()` inside `external_body` functions; the one
`#[verifier::external]` function, `LockCell::new_wlocked_for_retype`, uses
`Ghost::assume_new()` (the
[cardinality](src/kernel/lemma/kernel_cardinality_lemmas.rs) lemmas and the fold lemmas in
`src/kernel/lemma/kernel_fold_lemmas.rs` are proven). Verification
results depend on these contracts. [TrustedBase.md](TrustedBase.md) lists every trusted
item, the boot, hardware, and environment assumptions, the unverified components, and the
hypotheses of the theorems on `proofs`, with counts.

## Known limitations

- A cpu can halt with runnable threads in its own run queue. A kill from another
  cpu marks the cpu's lock in one section and, in a later one, forces the cpu to
  idle with the running-to-idle IPI and unmarks the lock. If the cpu's schedule
  step runs before the killer unmarks the lock, the step is refused on the mark and returns Idle without clearing the glue's
  `wake_seen` flag; the killer then unmarks and releases the lock without an
  IPI; `rebalance_pull` and the orphan pull take the cpu's own lock, which
  clears `wake_seen`, and return Nothing because its own queue is not empty; and
  `veriflat_halt_until_ipi` halts the cpu (`run_idle` in
  `boot/kernel/src/syscalls/mod.rs`). The same happens when the head of the
  cpu's queue is a marked thread (`schedule_lock_queue_head` returns `None`).
  The cpu runs the threads at its next interrupt: the next tick (5,000,000 LAPIC
  timer counts, about 10 ms under KVM) or an IPI; in the `no-timer` build only
  an unrelated interrupt ends the halt. Measured with a probe build of efa58cad1:
  63-84% of the cross-cpu kills at SMP 4 delayed a queued thread by about a tick,
  and the `no-timer` build hung at the first or second kill in 6 of 6 boots. Not
  fixed on this revision.
- No IPI wakes an idle cpu for a woken or new thread. A thread woken by IPC, a
  reply, or a kill, or created by `new_thread`, joins the run queue of the
  acting cpu (for a cross-container IPC wake, the queue of the peer's
  `last_cpu`); only `cpu_online` sends a wake-up IPI (`ipi_wake` in
  `src/cpu/cpu_ipi.rs`). An idle, halted cpu notices such a thread at its next
  tick, so a cross-core wake can wait up to one tick; in the `no-timer` build it
  waits for some other interrupt.
- dom0's self-test fails in the `no-timer` build (`NO_TIMER=1 boot/run.sh`, the
  known-failing variant `no-timer` of `boot/run-all.sh`). An offline request
  sends no IPI, so it completes on an idle cpu only when the cpu wakes for
  another reason (the target goes Off at its next `sys_schedule`, user-mode
  tick, or idle-loop iteration), and the self-test's waits for a cpu to go Off
  time out: at SMP 4, `zombie_stress` times out waiting for cpu 2 to go Off
  (reproduced on efa58cad1 and on c6d56db24). The first item can also halt a
  cpu for ever in this build.
- Interrupts are not modelled: the model has no timer, no halted cpu and no
  wake-up (a timer tick is an entry event that carries no cause, followed by
  whatever kernel step the glue calls), so a missing wake-up cannot be found by
  verification. Besides the three items above, `kill_container` moves an idle
  cpu to the container that takes it over without waking it, although that
  container's shard for the cpu may already hold threads, and the orphan pull
  of one idle pass looks at one orphan shard only. That every online cpu
  eventually runs its scheduling entries is only hypothesis (1) of the
  liveness theorem. NMIs (remote TLB flushes) and the running-to-idle IPI are
  modelled, as effects of the sender's step. Modelling interrupts is an open
  item of [Methodology.md](Methodology.md#open-items).
- Fixed in c6d56db24: the `ds`/`es`/`fs`/`gs` selectors were neither saved nor
  reset across a thread switch, so a thread could read what a thread of another
  container had left on its cpu. The trap layer now loads the null selector into
  all four at every return to ring 3 and keeps the FS and user GS bases 0
  (trusted, `boot/kernel/src/syscalls/mod.rs`; [TrustedBase.md](TrustedBase.md)
  §6.3), and dom0's self-test `segment_selectors` checks it. The selectors and
  bases are still not modelled.
- Fixed in c6d56db24: the trusted contract `dynamic_wlock_ensures`
  (`src/locks/lock_cell.rs`) stated a refused container-lock acquisition
  (`ErrorContainerLockOrderConflict`) as a fact of the call's entry state,
  which real runs did not guarantee. A successful dynamic acquisition now ends
  the Acquire phase and `dynamic_wunlock` requires it, so every container hold
  spans a recorded step boundary (the `ContainerLock` and `ContainerRelease`
  steps of [SystemCalls.md](SystemCalls.md)) and a refusal is true of a recorded
  state. A deeper process's container-lock calls can still be refused while a
  shallower process holds the container: that is by design, and the model now
  says exactly when.
- The AVX-512 save, restore and reset paths have never run. The kernel enables
  the three AVX-512 state components only when the boot cpu has AVX-512F and all
  three (`init_user_fp` in `boot/kernel/src/cpu.rs`), and the FP self-test
  checks the `zmm` and opmask registers only then; every FP boot so far ran
  under KVM on hosts without AVX-512.
- Fixed in c6d56db24, not yet tested on a real CloudLab c6320: the loader
  panicked there ("BAR range overflows") because the Haswell-EP power control
  unit reads a constant at its BAR0. The loader now skips a BAR register whose
  sizing is not that of a memory BAR, with a warning line
  ([TrustedBase.md](TrustedBase.md) §4).
- Liveness (`liveness/`, branch `proofs`) is not linked to the kernel: no lemma
  derives its start-state hypotheses (`world_quiescent`, `queue_inv`,
  `no_kill_container_marks`) from the boot state, or its behaviours from runs of
  the exec code. Its world excludes steps that the U specs allow and the proofs
  cannot yet handle: the open coverage gaps G26 (`share_directory_room`) and G36
  to G38 (`kc_pages_backed`, `kc_retire_room`, `kc_root_parentless`) of
  `liveness/u_gaps.md`; for G37 and G38 the kernel side is proved
  (`liveness/src/kc_kernel.rs`), but they stay restrictions of the world. The theorem that a queued thread eventually runs assumes
  that timer ticks arrive infinitely often (`timer_ticks_infinitely_often`), so
  it says nothing about the `no-timer` build. [TrustedBase.md](TrustedBase.md)
  §8 lists every hypothesis.
- The debug and information syscalls of the trap layer (`NR_DEBUG_PRINT`,
  `NR_DEBUG_EXIT`, `NR_DEBUG_DMA_DEVICE`, `NR_DEBUG_DMA_PROBE`, `NR_DEBUG_NULL`,
  `NR_PCI_INFO`, `NR_PCI_BAR` in `boot/kernel/src/syscalls/mod.rs`) are outside
  the verified model and check no caller: any thread of any container can stop
  or reset the machine (`NR_DEBUG_EXIT`), start the DMA test device's probe, and
  read the loader's PCI and BAR records.

## License

VeriFlat is released under the [MIT NON-AI License](LICENSE): the MIT terms plus a restriction against using the software to train or improve machine-learning or AI systems. Versions published before this change remain available under the MIT License.

The MIT NON-AI License covers VeriFlat's own code. The third-party portions listed in [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md) remain under their original licenses.
