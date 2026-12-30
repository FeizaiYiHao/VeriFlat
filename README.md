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
[build skill](.agents/skills/veriflat-build/SKILL.md).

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

- Only work a cpu must take itself comes with a wake-up IPI. A step that gives
  a cpu a thread on its own shard (a cross-container IPC wake onto the peer's
  `last_cpu`) or its offline request bit, or that moves an idle cpu to a
  container whose shard for it may hold threads (`kill_container`), sends that
  cpu the wake-up IPI in the same section, as `cpu_online` does, and the
  kernel invariant proves that a cpu with such work does not halt without a
  vector pending to end the halt. Work that another cpu could take is not
  announced: a thread queued on a busy cpu's own shard (a same-container IPC
  wake, a reply, `new_thread` / `new_process`, a kill or exit that wakes a
  caller), which an idle, halted cpu of the container could pull, and a thread
  on an orphan shard (the shard of a cpu that is Off or serves another
  container), which only an orphan pull takes, one orphan shard per idle pass.
  A halted cpu finds such a thread at its next tick; in the `no-timer` build
  it waits until a cpu of its container schedules or passes through its idle
  loop, which a halted cpu does only after some other interrupt, so it can sit
  queued while sibling cpus of its container are halted. The `no-timer` build guarantees
  only that a halted cpu resumes for its own shard, its offline request and
  `cpu_online`; a cpu that runs a thread in user mode acts on an offline
  request only when that thread next enters the kernel through a path that
  schedules ([TrustedBase.md](TrustedBase.md) §6.7). dom0's self-test passes
  in the `no-timer` build because it skips `orphan_pull` and `kill_stress`
  there.
- The interrupt model (each cpu's pending vectors, interrupt flag, halt state
  and halt decision in `CpuOpArray`; the timer, deliveries, `sti; hlt`, the
  end of a halt without a modelled delivery and the boot `sti` as environment
  events) lives in K only: U shows no interrupt state, no theorem on `proofs`
  uses it, and the liveness theorem keeps hypothesis (1),
  `timer_ticks_infinitely_often`, which rests on stated hardware facts and
  glue duties. The model is faithful only under the hardware facts, glue
  duties and platform assumptions of [TrustedBase.md](TrustedBase.md) §6.7,
  which no tool checks. KVM delivers no NMI between the `sti` and the `hlt` of
  a halt and never dispenses the spurious vector, so the NMI handler's skip of
  such a `hlt` runs only in the boot's self-check, on a frame made up for it
  (the `nmi-storm` variant of `boot/run-all.sh`, which sends a flush NMI after
  every wake-up IPI, cannot place one there either, and no claim is made for
  that build), and the spurious-vector gate never runs; QEMU's TCG, which
  could deliver such an NMI, cannot boot the kernel (no INVPCID or PCID). NMIs
  (remote TLB flushes) and the running-to-idle IPI stay outside the pending
  vectors, modelled as effects of the sender's step.
- A machine check is fatal: its handler logs it and ends the machine through
  QEMU's exit device or a `ramlog=` reset, or else stops its own cpu for good,
  after which nothing is claimed (tested under KVM with the QEMU monitor's
  `mce`); before the boot sets CR4.MCE, or
  during a second one, the processor shuts down
  ([TrustedBase.md](TrustedBase.md) §6.7, P3). The boot refuses a machine
  whose DMAR device scopes miss a PCI function or an I/O APIC, or whose MCFG
  names a PCI segment other than 0 (that the DMAR table is right is assumed,
  P4), and a timer build refuses a cpu without ARAT, whose APIC timer may stop
  while it halts (HW6).
- Fixed in 44f7db668: a cpu could halt with runnable threads in its own run
  queue after a kill from another cpu. The kill marks the cpu's lock in one
  section and unmarks it in a later one; an idle-loop step that met the mark
  returned Idle or Nothing, so the trap layer halted the cpu with its queue
  not empty, until its next tick (for ever in the `no-timer` build). Now the
  idle-loop entries (`syscall_schedule`, `rebalance_pull`, the orphan pull,
  `cpu_offline_check`, and the Off wait's `cpu_online_resume`) report a step
  refused on a kill mark (of the cpu, or of the queue head they would take) as
  the result `Refused`; the trap layer retries at once on `Refused` and alone
  decides to halt, clearing `wake_seen` once per idle-loop iteration; no
  verified code halts and the lock code no longer touches `wake_seen`. Since
  the interrupt model `wake_seen` is gone: the trap layer halts only right
  after the verified step `cpu_halt_check` found no work and left interrupts
  off ([TrustedBase.md](TrustedBase.md) §6.2).
  Measured with a probe of 2000 cross-cpu kills per boot: on c6d56db24, 1593
  (SMP 4) and 686 (SMP 16) of the kills delayed a queued thread by 4M TSC
  cycles or more, and the `no-timer` build hung at the first kill; on the fix,
  none, and no hang.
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
  (`kc_pages_backed`) of `liveness/u_gaps.md`. G37 and G38 are closed by a
  per-state condition that the kernel invariant proves
  (`kernel_u_kill_container_facts`, `liveness/src/kc_kernel.rs`), like
  `kernel_u_ownership_wf`. The theorem that a queued thread eventually runs assumes
  that timer ticks arrive infinitely often (`timer_ticks_infinitely_often`), so
  it says nothing about the `no-timer` build. [TrustedBase.md](TrustedBase.md)
  §8 lists every hypothesis.
- The debug and information syscalls of the trap layer (`NR_DEBUG_PRINT`,
  `NR_DEBUG_EXIT`, `NR_DEBUG_DMA_DEVICE`, `NR_DEBUG_DMA_PROBE`, `NR_DEBUG_NULL`,
  `NR_PCI_INFO`, `NR_PCI_BAR` in `boot/kernel/src/syscalls/mod.rs`) are outside
  the verified model and check no caller: any thread of any container can end
  the machine (`NR_DEBUG_EXIT`: QEMU's exit device, a `ramlog=` reset, or else
  its cpu stops for good while the others go on, and nothing is claimed from
  then on, [TrustedBase.md](TrustedBase.md) §6.2), start the DMA test device's
  probe, and read the loader's PCI and BAR records. `NR_DEBUG_NULL` with a
  nonzero first argument also writes `rcx` in the caller's trap frame (to force
  the return through `iretq`), one register more than the `rax`, `rdx` and `rsi`
  that the event `kernel_k_trap_return_values_written` lets the glue write, so a
  run that issues it is not a behaviour of the model.

## License

VeriFlat is released under the [MIT NON-AI License](LICENSE): the MIT terms plus a restriction against using the software to train or improve machine-learning or AI systems. Versions published before this change remain available under the MIT License.

The MIT NON-AI License covers VeriFlat's own code. The third-party portions listed in [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md) remain under their original licenses.
