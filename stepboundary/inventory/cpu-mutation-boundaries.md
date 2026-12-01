# CPU mutation boundaries

The table `cpu-mutation-boundaries.tsv` records source keys and the
appropriate proof scope. A checked owner contract is evidence about the
whole operation it specifies. The table identifies where that contract
contains several source writes.

## Locally owned CPU writes

The fixtures in `cpu_transition_writebacks.rs` call the actual CPU writeback
operations with the actor CPU or target CPU physically write-held. They cover
blocking, switching, same-process switching, publishing Idle and Off, and
transferring ownership of an already idle or off CPU. The same-process switch
and the Idle/Off publication fixtures have exactly one CPU payload writeback.

`CpuCr3Pcid::write`, `BitMap::update`, and the scalar assignments in
`block_current` and `switch_to_thread` run within an exclusive
`CpuLockedArray::borrow_mut_typed`. The verifier-only fixtures in
`stepboundary/src/private_cpu_payload_writebacks.rs` use the same typed
borrow and end it immediately after the actual private call or one scalar
assignment. They prove R across each of the CR3 write, bitmap update, and
five scalar payload writes. The original CPU module includes the fixture
source only under `cfg(verus_keep_ghost)`; normal compiler output excludes
these fixture bodies. The include and fixture source travel together on the
proof branch. Omit the include from a kernel-only migration because that
tree does not contain the `stepboundary` source it names.

A separate fixture ends the borrow at `CpuTLB::write_cr3_pcid` itself. Its
CPU argument is the actor's CPU, its TLB effect is limited to that CPU and
PCID, and R has no CPU-TLB projection. The fixture also verifies that the
hardware pair has the requested values while the cached pair still has its
old values. Before the cached copy is updated, a changed pair therefore
violates `CpuCr3Pcid::wf`. R remains applicable because the affected CPU
is actor-held. The hardware call's implementation remains trusted.

The local `TrustedAtomicUsize::store` is exposed at the real
`AtomicPcidCr3::store` operation boundary. That checked producer requires
the word's owner to be the executing CPU. The exact single-publication
fixture in `unlocked_cpu_carry.rs` carries R through that call. The generic
atomic store's own contract has no own-CPU guard. The local
`cpu_array_flush_current_tlb` fixture calls the real producer and proves R
across the CPU/TLB writeback independently of needflush clearing.

## Remote hardware events

The running-to-idle IPI's trusted event
`AtomicPcidCr3::ipi_remote_running_to_idle_raw` requires the target to be
outside a kernel step, changes only that target's operation, hardware word,
and trap-frame slot, and returns its frame permission. The source caller
holds the target CPU lock, marks it, invokes the event, and restores the
CPU payload and its mark before returning. The raw park fixture invokes the trusted event directly and ends at that
return, before unmarking or changing the CPU state. The real owner operation
and the runtime park caller also have checked R, and the ordinary mark and
unmark operations have their own direct fixture proofs. The internal remote
`TrustedAtomicUsize::store` and `CpuOpArray::ipi_running_to_idle` are
statements inside the external-body event and have no separate verified
post-state. Between clearing the mark and publishing Idle, the payload
still says Running while the operation says Idle, which fails the
`cpu_op_wf` Running/Idle rule.

Both CPU-online paths call `CpuLockedArray::wake_remote`. The fixtures
check the real owner operation and `ipi_wake` itself as separate cuts.
The production guard requires a write-held target whose modeled operation
is Off. The event moves that operation to Idle; the erased
`mark_idle_after_wake` invocation is inside its trusted body.

## Own CPU step entry and exit

`wlock_own_cpu_enter_step` and `exit_step_wunlock_own_cpu` are existing
external-body events. In the acquisition, `wlock_unless_killed_cli`
obtains the own-CPU lock, then the code records the actor, takes the
kernel-call permission into the local context, and enters the step.
The exit changes the operation state back, returns the permission, clears
the holder, and calls `wunlock_sti`. The standalone CLI/STI fixtures check
the corresponding operation contracts. The standalone holder-record
fixture invokes the same `LockedArray::set_ghost` that the ordinary
CPU lockers and unlocker use. The actual `wlock_own_cpu` and
`wunlock_own_cpu` contracts prove R at the event boundaries. The internal
take/put, `set_ghost`, and marker calls are part of the trusted event.

`successful_own_cpu_lock_implies_step_boundary_framing_transitive` calls the
production `KernelK::wlock_own_cpu`, derives membership of the own CPU in
the observer's lock map on success, then applies
`kernel_step_boundary_framing_trans` to two already-proved transitions
for that context. This discharges the composition side condition for a
genuinely entered step with the observer context retained. It does not
infer physical ownership for every arbitrary aligned context satisfying K's
state invariants.

The initial CPU array, hardware word array, empty TLB, and initial operation
table are installed before K's first publication. In this upstream base,
the unverified boot glue passes the per-CPU kernel-call permissions to
`Cpu::new_boot_array` and the running-state and register arrays to
`finish_init_from_boot` as tracked arguments. Their contracts check the
required CPU IDs, initial states, empty store buffers, and initial register
contents. The deleted standalone boot token constructors are outside this
revision's trusted interface. See `retirement-deletions.md` for the scope of
initialization.

The CPU binding extractor validates the terminal sites against the current
checkout and successful selected-function profiles. It can also match
normalized THIR sites where the compiler preserves the call or assignment.
Trusted event internals and boot construction keep distinct classifications.
