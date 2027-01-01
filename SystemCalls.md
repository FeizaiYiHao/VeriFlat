# System call step specification

This document defines each syscall as a sequence of transitions of the
user-visible kernel state machine `KernelU`. It is the target for the Verus
step specs (`*_step_pre`, `*_step`, `*_syscall_trace`) in the syscall
`*_spec.rs` files. The 59 numbered syscall entries and the page-fault trap
adapter each have a named postcondition: `*_syscall_spec` combines the result
and the complete trace on `KernelU`, and `*_syscall_ensures`, where the entry
also guarantees physical-state facts, adds them to the `_spec` on the
projected states. The live code is authoritative for everything else.
Each section ends with the known differences between this target and the
current specs; remove a section's differences list once that syscall conforms.
The `noninterference/` paths cited below live on branch `proofs`.

## 1. Model

- `KernelU` is the projection of `KernelK` sampled at atomic-section
  boundaries. It shows object lock modes (`LockStateU::{Unlocked, ReadLocked,
  WriteLocked}`) on CPUs, containers, processes, threads, endpoints, and page
  tables, plus each container's dynamic lock owner `write_owner`
  (R9), but no other lock owners, reader counts, or allocator internals. The
  process PCID and the global `kernel_l4_end` are in U (§15).
- PCI ownership (§15, phase 2): every PCI function is owned by at most one
  process. `iommu_root_table.owners[b][d][f]` is `Some(p)` or `None`, and a
  process's page table lists the functions it owns in
  `PT(p).pci_functions: Map<PciBdf, nat>` (each function's number of BAR
  mappings in that table, one per 4K or 2M IO leaf, §13a). Every function starts unowned at boot;
  only the root process of the root container claims one (§4e); IPC moves one
  between processes (§11); a process that exits (§17) or is killed (§18, §19)
  leaves its functions unowned.
- A `KernelStep` is `{ old_u, new_u }`. An atomic section whose U projection
  does not change records no step (it stutters). Every recorded step is one
  transition of the whole machine and may interleave with steps of other CPUs.
- A step fires only when its `*_step_pre(old_u, ...)` holds, and then
  `*_step(old_u, new_u, ...)` fixes `new_u`. Lock modes in U give mutual
  exclusion between CPUs: a step that acquires an object requires it to be
  unlocked, so a pagetable write-locked by one mmap blocks another CPU's mmap
  enter step on that pagetable.
- A thread's `syscall_progress` is `Some` exactly while its running syscall
  holds its write lock. It records the syscall's phase and is the holder
  credential for every step after the first, except right after the container
  lock step (R10), where the cpu and its container held by the cpu are the
  credential.

Notation used below, for a state `u` and the step's `cpu_id`:

| Name | Definition |
|---|---|
| `cpu` | `u.cpu_arr[cpu_id]` |
| `T`, `thr` | `cpu.current_thrd->Some_0`, `u.thrd_mp[T]` |
| `P`, `C` | `thr.owning_prc`, `thr.owning_ctn` |
| `PT(p)` | `u.prc_mp[p].pt->Some_0` |
| `E(i)` | `thr.edp_descriptors[i]->Some_0` |
| `prog` | `thr.syscall_progress` |
| `UserVa(u, r)` | `user_va_range(u, r)`: `spec_v2l4index(r.start) >= u.kernel_l4_end` |
| `Unlocked(x)`, `W(x)` | `x.lock_state is Unlocked`, `x.lock_state is WriteLocked` |
| `CS(c)` | the CPU-set lock of container `c`: `Unlocked(CS(c))` is `u.ctn_mp[c].cpu_set_lock is Unlocked` |

`Caller(u, cpu_id)` abbreviates `index_valid(NUM_CPUS, cpu_id)`,
`cpu.state is Running`, `cpu.current_thrd is Some`, and `T`, `P`, `C` in
their maps' domains.

## 2. Rules for every step spec

**R1 Parameters.** A step spec takes only:

- `cpu_id`;
- the syscall's user arguments, on the first step of the syscall (for example
  `va`, `range`, `endpoint_index`, a new thread's initial `regs`, an amount,
  or the IPC payload);
  later steps read them from `prog`;
- K-internal choices that U cannot determine, such as schedule's
  `flushed_pcid` and IPC's `flushed_default_pcid`.

A step spec never takes a thread, process, container, endpoint, or pagetable
pointer. Objects created by a step are named through `new_u` (for example the
last element of the parent's `children` or of a process's `owned_thrds`).
When U determines a step's outcome (success or a particular error), the spec
computes it from `old_u` instead of taking it as a parameter.

**R2 Derivation.** Every object is reached from `cpu_id` through U: the
caller `T`, then `P`, `C`, `PT(P)`, `E(i)`, an endpoint queue head, a parent's
last child, or a pointer recorded in `prog`. Each derivation must stay valid
until the last step that uses it; the section states which held lock keeps it
stable. When no such chain exists, the pointer is recorded in `prog`.

**R3 First step.** Its pre contains:

- `Caller(u, cpu_id)` and `prog is None`;
- `Unlocked(x)` for every U-visible object `x` the step acquires (a read
  acquire would need only `!W(x)`);
- `!x.being_killed` for every object the implementation acquires with a
  `*_unless_killed` lock;
- every argument, quota, and state check the implementation performs before
  its first recorded step, stated over U.

A single-step syscall acquires and releases its locks inside the step, so its
pre also requires `Unlocked` for every U-visible object it locks. The calls of
R9 are never single-step: their first step is the container lock step (R10).
alloc_quota_4k and schedule are not issued under a syscall progress: their
pres name `cpu.current_prc` and `cpu.owning_ctn` directly instead of
`Caller` and `prog is None` (§3, §4).

**R4 Later steps.** Each pre contains:

- `prog` in the phase the step consumes;
- `W(x)` for every object the step reads, mutates, or releases under the
  caller's retained locks;
- `Unlocked(x)` for every U-visible object the step newly acquires;
- the phase condition (for example `mapped < len`).

**R5 Locks outside U.** Allocator quota/cache/pool, scheduler shard,
PCID-needflush, and page locks are invisible in U. The U fields they guard are
container `quota_*` (allocator quota), container `run_queues` (one run queue
per cpu, `run_queues[c]` guarded by shard `c`), and `cpu_tlb` (PCID
needflush). `cpu_tlb` shows what a cpu may still use (`cpu_tlb_usable`): its
entries under a user PCID are shown empty while that key is marked for a flush
and is not the cpu's current PCID, since the kernel flushes the key before the
PCID runs there again; the default PCID is always shown as cached. The CPU-set lock is visible as `ContainerU.cpu_set_lock` (`CS(c)`)
and guards the `owning_ctn` of the container's Off CPUs. The PCID allocator
lock and the per-PCID counter-cell locks are invisible in U and
step-internal: every path takes and releases them inside one step, so the
changes they guard (`free_pcids`, a PCID's holders) fold into that step.

- A step may change such a field without a U-visible lock only when the
  change happens inside that one step. Its pre still states the field's
  precondition (for example a non-empty `free_pcids`).
- When a non-U lock stays held across steps, a U-visible lock that the caller
  holds over the same interval must also cover the guarded fields.
- The PCID counter cells (major 20005, minor the PCID) and then the
  ownerless PCID allocator (20006) follow every quota lock: new_process claims
  a PCID after its windows, a process's last exiting thread releases it after
  its 4K quota, and a retiring container takes them after its quotas. No path
  holds either across a step boundary: every step-boundary wrapper requires
  both held-lock maps empty.

**R6 Errors.** A rejection before any recorded change stutters: the trace is
empty and `post == pre`. A rejection with a visible effect is an explicit step
(an IPC peer dequeued and scheduled with the error).

**R7 Traces.** A `*_syscall_trace` is the first step, the phase steps with
exact length bounds, and the exit step, each with its pre and transition.

What a U trace does not say:

- It does not chain its steps. No clause states
  `trace[i + 1].old_u == trace[i].new_u`, since other cpus take steps in
  between. What the call may rely on across a step boundary is what its held
  locks protect, and each later pre repeats the part it needs (R4). Where the
  entry state matters, the spec names it (`trace[0].old_u == pre`,
  `second_section_state` of R9).
- It does not express conservation of quota. A refund step of an unmap, exit or
  kill says that one container, process or thread ends with more quota than it
  had (for example `kernel_u_container_quota_4k_increased`), not how much: U does
  not show the pending amounts, and no clause bounds a refund from above by what
  the call unmapped (only the thread's quota has a cap,
  `THREAD_QUOTA_4K_REFUND_CAP`). That the amounts add up follows from
  `container_allocator_quota_sum_wf`, a K invariant.
- It does not state the functional end state of a call that takes several
  steps. That a successful unmap has hidden and flushed its whole range is
  derived from the progress recorded in `prog`: the exit pre holds only in the
  last phase, and each phase step advances `prog` by the change it makes. That
  its refunds are complete does not show in U at all: the pending amounts are K
  fields of the thread. Some syscalls state part of the end state separately
  over K, for example `unmap_4k_syscall_ensures` (no page of the range is mapped
  at return).

**R8 Idle cpu.** Every syscall entry starts on its cpu's trap path
(`cpu.op is Trap`, so the cpu is Running), write-locks its cpu first
(`wlock_cpu_if_running`, which enters the kernel call, §15), and returns
`CpuIdle` with an empty trace and `post == pre` when the cpu is `being_killed`: a
killer holds the cpu marked while it forces the cpu to idle (§18). The mark is set
at the end of one recorded step and cleared at the start of a later one, so an
entry that finds its cpu marked starts from a recorded state that shows the mark. The result
specs keep the disjunct `!(cpu.state is Running)`, which the Trap entry rules
out. A marked cpu is never waited for: the lock returns at once, so the cpu
leaves its trap path for the idle loop and takes the running-to-idle IPI
wherever it runs with interrupts on (§15). Entries that check their arguments
before locking (mmap_4k, unmap_4k, new_process, new_container, the hotplug
`target` index, the IPC
pages range) report argument errors first. The result specs and traces
state this as their first branch (after the argument checks); IPC traces that
classify `CpuIdle` as a block step take that branch only when the cpu is
Running at entry.

**R9 Dynamic container lock.** A syscall that write-locks the caller's
container (`C`; on the hotplug child variants the caller's container is the
parent `P` of the target's container) requests the caller process's depth
`r = Some(depth)`; `ContainerU.write_owner` is the owner recorded by the live
write acquisition, `None` when there is none. A killed container reports
ContainerKilled first. Otherwise a holder owner `h < r` makes the syscall
stutter with ContainerLockOrderConflict (`ErrorContainerLockOrderConflict`,
ABI error index 49) instead of waiting; a holder with `h >= r` is waited for.
Other cpus read the owner in the lock word without the lock, so both writes of
it are commit points of their sections: a successful acquisition ends the
section's Acquire phase (`dynamic_wlock_ensures`), and the release
(`dynamic_wunlock`) must be the first release of its section. Hence every
hold of a container spans a step boundary and is visible in U: the call's
first section write-locks the cpu and `C` and ends with the container lock
step (R10), and every later section that releases `C` releases it first. The
result specs place the conflict branch right after ContainerKilled and read
it, like the checks before it, from the state at entry; the checks the call
makes after the container lock step read the state its second section starts
from (`second_section_state`). The calls: alloc_quota_4k/2m/1g,
return_quota_4k/2m/1g, cpu_offline_request_child, cpu_online_child,
new_endpoint, iommu_unmap_4k, new_container and its endpoint variant,
kill_container, and thread_exit of a root process (which requests `Some(0)`,
its own depth). A killer marking a deeper container requests `Min` and marks
it in the same acquisition; a published child container is write-held with
owner `Some(0)`.

**R10 Container lock step.** The first recorded step of every call in R9 is
`container_lock_step`: from `container_lock_step_pre` (the cpu Running,
unmarked, running a process, the cpu and its container unlocked, the
container unmarked, the thread the cpu runs not write-held by the cpu) it write-locks the cpu, which enters its kernel step, and
the container with `write_owner == Some(Some(depth of the running
process))`, and changes nothing else. Until the call releases them the cpu
and `C` are held by the cpu (`cpu_and_container_held`); the call's next step
is recognised by this holder, not by a syscall progress, so the quota calls
need no thread lock. A rejection after the container lock step (a zombie
container, a killed process or thread, an argument or quota check) records
`container_release_step`, which unlocks the cpu and `C` (`write_owner` back to
`None`) and changes nothing else. Its pre, like the pres of the quota steps and of
the hotplug child steps, asks that the thread the cpu runs, if any, is not
write-held by the cpu (`cpu_thread_not_held`): a call that write-locks its running
thread after the lock step (kill_container, new_container, new_endpoint, the exit
of a root process) holds the cpu and `C` in the same way until its last step, and
this keeps U from letting it release `C` or move quota in between (new_container's child release step asks the same). A rejection before it (argument checks made
before locking, CpuIdle, ContainerKilled, ContainerLockOrderConflict) records
no step.

**Batch 2 validation.** R9 and the cpu_offline_check Hold/Release protocol
(§4b) are covered by the Batch 2 final runs: cold split workspace run #34945
(3189 verified, 0 errors), cold noninterference run #34944 (266 verified,
0 errors: 265 noninterference + 1 u_facts), and monolith run #34946 (3189
verified, 0 errors). Earlier run numbers in this document predate Batch 2.

## 3. alloc_quota_4k, alloc_quota_2m, alloc_quota_1g — lock, quota (or release)

Status: conforms, including R9 and R10.

- Arguments: `amount`.
- Steps: the container lock step (R10), then the quota step, or the release
  step when a check after the lock fails or `amount` is zero.
- U locks: `cpu` and container `cpu.owning_ctn` from the lock step to the
  last step; process `cpu.current_prc` inside the last step. Non-U: the
  container's 4K allocator quota.
- alloc_quota_2m is the same over `quota_2m`
  (`kernel_u_container2process_quota_2m_moved`) with the same locks and steps.
- alloc_quota_1g (syscall 51, `syscall_alloc_quota_1g.rs`) is the same over
  `quota_1g`. The root container's `quota_1g` is the number of free 1G blocks
  found at boot (0 without CPUID pdpe1gb).

**Quota step**

- Pre: `cpu_and_container_held`, `cpu_thread_not_held` (R10), `cpu.state is Running`; `!being_killed` and
  `!zombie` for the container; the process `Unlocked` and `!being_killed`;
  `container.quota_4k >= amount`; `process.quota_4k + amount <= usize::MAX`;
  `amount > 0`.
- Effect: the cpu and the container are released (`cpu_and_container_unlocked`),
  the container's `quota_4k` decreases by `amount` and the process's increases
  by it (`kernel_u_container2process_quota_4k_moved`).

Result (`alloc_quota_4k_syscall_result(pre, mid, ..)`): CpuIdle (cpu not
Running or killed), ContainerKilled, ContainerLockOrderConflict (R9) on the
state at entry, no step; ContainerZombie, ProcessKilled,
ContainerQuotaInsufficient on `mid`, the state the second section starts
from, with the lock and release steps. The process quota cannot overflow:
`container_process_quota_sums_bounded` bounds the container's allocator quota
plus the process quota by `usize::MAX`.

## 3a. alloc_thread_quota_4k, alloc_thread_quota_2m, alloc_thread_quota_1g — one step each

Status: conforms (alloc_thread_quota_4k workspace run #28692, noninterference
run #28688; alloc_thread_quota_2m workspace run #28754, monolith run #28755,
noninterference run #28756).

- Arguments: `amount`. A zero amount succeeds with no step.
- U locks acquired and released in the step: `cpu`, process `cpu.current_prc`,
  thread `cpu.current_thrd`. The container is not locked.
- alloc_thread_quota_2m is the same step over `quota_2m`
  (`kernel_u_process2thread_quota_2m_moved`) with the same locks and
  stutters.
- alloc_thread_quota_1g (syscall 52) is the same step over `quota_1g` with the
  same locks and stutters.

**Step**

- Pre: `index_valid`, `cpu.state is Running`, `cpu.current_prc is Some`,
  `cpu.current_thrd is Some`, both objects present; `!being_killed` for the process
  and thread; `Unlocked` for `cpu`, the process, and the thread;
  `process.quota_4k >= amount`; `thread.quota_4k + amount <= usize::MAX`;
  `amount > 0`.
- Effect: the process's `quota_4k` decreases by `amount` and the thread's
  increases by it (`kernel_u_process2thread_quota_4k_moved`).

Stutters: CpuIdle (cpu not Running or killed), ProcessKilled, ThreadKilled, NoQuota (`process.quota_4k < amount`). The
thread quota cannot overflow: `container_process_thread_quota_sums_bounded` bounds the container's allocator quota
plus the process and thread quotas by `usize::MAX`.

## 3b. return_quota_4k, return_quota_2m, return_quota_1g — lock, quota (or release)

Status: conforms, including R9 and R10.

The inverse of alloc_quota: the process running on the cpu gives quota of one page size back to its container's
pool, the container's allocator quota (syscalls 75, 76, 77; `syscall_return_quota.rs`, `syscall_return_quota_1g.rs`).

- Arguments: `amount`.
- Steps: the container lock step (R10), then the quota step, or the release
  step when a check after the lock fails or `amount` is zero.
- U locks: `cpu` and container `cpu.owning_ctn` from the lock step to the last step; process `cpu.current_prc`
  inside the last step. Non-U: the container's 4K allocator quota, taken after the process quota check.
- return_quota_2m and return_quota_1g are the same over `quota_2m` and `quota_1g`
  (`kernel_u_process2container_quota_2m_moved`, `kernel_u_process2container_quota_1g_moved`).

**Quota step**

- Pre: `cpu_and_container_held`, `cpu_thread_not_held` (R10), `cpu.state is Running`; `!being_killed` and
  `!zombie` for the container; the process `Unlocked` and `!being_killed`;
  `container.quota_4k + amount <= usize::MAX`; `process.quota_4k >= amount`; `amount > 0`.
- Effect: the cpu and the container are released, the process's `quota_4k`
  decreases by `amount` and the container's increases by it
  (`kernel_u_process2container_quota_4k_moved`).

Result: CpuIdle, ContainerKilled, ContainerLockOrderConflict (R9) on the state at entry, no step; ContainerZombie,
ProcessKilled, NoQuota (`process.quota_4k < amount`) on `mid`, with the lock and release steps. The container quota
cannot overflow: `container_process_quota_sums_bounded` bounds the container's allocator quota plus the process quota
by `usize::MAX`. The container stays write-locked with `!being_killed`, so a retiring container (whose allocator quota
must be 0) never receives quota.

## 3c. return_thread_quota_4k, return_thread_quota_2m, return_thread_quota_1g — one step each

Status: conforms (workspace run #42444, monolith run #42445).

The inverse of alloc_thread_quota: the running thread gives quota of one page size back to its process (syscalls 78,
79, 80). Before these calls only thread_exit and kill_process moved a thread's quota to a process.

- Arguments: `amount`. A zero amount succeeds with no step.
- U locks acquired and released in the step: `cpu`, process `cpu.current_prc`,
  thread `cpu.current_thrd`. The container is not locked.
- return_thread_quota_2m and return_thread_quota_1g are the same step over `quota_2m` and `quota_1g`
  (`kernel_u_thread2process_quota_2m_moved`, `kernel_u_thread2process_quota_1g_moved`) with the same locks and stutters.

**Step**

- Pre: `index_valid`, `cpu.state is Running`, `cpu.current_prc is Some`,
  `cpu.current_thrd is Some`, both objects present; `!being_killed` for the process
  and thread; `Unlocked` for `cpu`, the process, and the thread;
  `process.quota_4k + amount <= usize::MAX`; `thread.quota_4k >= amount`; `amount > 0`.
- Effect: the thread's `quota_4k` decreases by `amount` and the process's
  increases by it (`kernel_u_thread2process_quota_4k_moved`).

Stutters: CpuIdle (cpu not Running or killed), ProcessKilled, ThreadKilled, NoQuota (`thread.quota_4k < amount`). The
process quota cannot overflow: `container_process_thread_quota_sums_bounded` bounds the container's allocator quota
plus the process and thread quotas by `usize::MAX`.

## 4. schedule — one step

Status: conforms (focused run #27374).

- Arguments: none. K-internal label: `flushed_pcid`
  (`context_switch_flushed_pcid`): `None` when `next` belongs to the cpu's
  current process, which keeps its page table, PCID, and flush flag;
  otherwise `next`'s PCID when its flush is pending or its dirty slot names
  another process or page table.
- U locks acquired and released in the step: `cpu`, the current process and
  thread when present, and the next thread. Non-U: shard `cpu_id` of the
  container scheduler and, when `next` belongs to another process, the
  PCID-needflush entry.

**Step**

- Pre: `!(cpu.state is Off)`; shard `cpu_id` of the container's scheduler is
  non-empty and its head `next` is present, `!next.being_killed`, `SCHEDULED`, owned
  by that container, and whose process is present; `current_prc is Some`
  iff `current_thrd is Some`; when a thread runs: it differs from `next`,
  is `RUNNING { cpu_id }`, `!being_killed`, belongs to the current process, and that
  process is present and `!being_killed`; `Unlocked` for `cpu`, `next`, and the
  running thread and process when present.
- Effect: `kernel_u_context_switch_changed`: `cpu` runs `next` with
  `next.last_cpu = cpu_id`, the previous thread is requeued at the tail of
  shard `cpu_id` as `SCHEDULED { cpu_id }`, and at most the
  `(cpu_id, flushed_pcid)` TLB entry is flushed; the cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush at its next activation.

Stutters: Off, a `being_killed` cpu (Refused), a killed running process or thread (Continue), an empty shard
`cpu_id` (Idle or Continue), a killed head (Refused on an Idle cpu, Continue on a running one). After Idle the trap
layer runs `rebalance_pull` (§4c); after Refused it looks again (a killer drops the mark or dequeues the head without
waking the cpu).

## 4a. cpu_offline_request, cpu_online, and their child variants — one step; the child variants lock, then step or release

Status: conforms, including R9 and R10 on the child variants.

All four are issued by a running thread of container `P`
(`cpu.owning_ctn`). The own variants `cpu_offline_request(target)` and
`cpu_online(target)` act on a cpu of `C = P`. The child variants
`cpu_offline_request_child(i, target)` and `cpu_online_child(i, target)` act on
a cpu of `P`'s direct child `C = P.children[i]`; a grandchild's cpu is
rejected. There is no other permission check. None is issued under a syscall
progress, so their pres name `cpu.owning_ctn` directly (R3).

- Arguments: `target`, and the child index `i` for the child variants. An
  invalid `target` rejects before any lock.
- The own variants are one atomic section with two-phase locking. The child
  variants first write-lock `cpu` and `P` in a section of their own, which
  ends with the container lock step (R10); `P` keeps `P.children` stable
  until the second section, which takes the remaining locks and releases `P`
  first (R9). In lock order:
  - `cpu`;
  - on the child variants, `P` (`wlock_own_container_and_end_step`), then the
    step boundary;
  - on cpu_offline_request, the non-U request cell `F(C, target)` of `C`'s
    offline request table (lock major 104);
  - `CS(C)`;
  - on cpu_online, `cpu_arr[target]` (Off, terminal lock major).

  The request cell, `CS(C)`, `P`, and `cpu` are all released inside the last step.
  On cpu_online_child `P` is released right after `cpu_arr[target]` is locked,
  before the cpu set is updated and `target` is woken.

**cpu_offline_request step** (`cpu_offline_request_step`,
`cpu_offline_request_child_step`)

- Pre: `index_valid` for `cpu_id` and `target`, `cpu.state is Running`, `C`
  present, `Unlocked(cpu)`, `Unlocked(CS(C))`;
  `cpu_arr[target].owning_ctn == C`; `!(cpu_arr[target].state is Off)`;
  `!C.cpu_offline_requests[target]`.
- The child pre replaces `Unlocked(cpu)` by `cpu_and_container_held` and `cpu_thread_not_held` (R10),
  names `C` as `cpu_arr[target].owning_ctn` and adds: `!P.being_killed`,
  `!P.zombie`, and `C.parent == Some(P)`.
- Effect: `C.cpu_offline_requests[target] = true`
  (`kernel_u_cpu_offline_request_changed`); on the child variant from
  `cpu_and_container_unlocked`, so the step also releases `cpu` and `P`. In K the caller, in the Release phase of
  that section (on the child variant right after releasing `P`, which stays its first release), while it still
  write-holds `F(C, target)` and before it sets the bit, sends `target` the wake-up IPI unless `target` is its own cpu
  (`ipi_wake_for_work`: the wake-up vector joins `target`'s pending vectors; no U change), so a halted `target` wakes
  and finds the bit at its next `cpu_offline_check` (§4b), whose step consumes it.

Stutters:
- CpuOwnerMismatch: an invalid or foreign `target`; on the child variant also
  `i >= P.children.len()` or a `target` that `P.children[i]` does not own;
- CpuIdle: after the `target` index check, a cpu no longer Running;
- ContainerKilled: child variant only, when `P` is killed;
- ContainerLockOrderConflict: child variant only, on a dynamic-owner conflict
  at `P` (R9);
- ContainerZombie: child variant only, when `P` is a zombie;
- CpuAlreadyOff;
- Success, when the bit was already set.

On the child variant the first four are read from the state at entry and
record no step; the later ones are read from `mid`, the state the second
section starts from, and record the lock and release steps.

**cpu_online step** (`cpu_online_step`, `cpu_online_child_step`)

- Pre: `index_valid` for `cpu_id` and `target`, `cpu.state is Running`, `C`
  present, `Unlocked(cpu)`, `Unlocked(CS(C))`, `Unlocked(cpu_arr[target])`;
  `cpu_arr[target].owning_ctn == C`; `cpu_arr[target].state is Off`.
  The child pre replaces `Unlocked(cpu)` by `cpu_and_container_held` and adds
  the same `P` conditions as the child request; its effect starts from
  `cpu_and_container_unlocked`.
- Effect: `cpu_arr[target].state = Idle` and `op = Idle`
  (`kernel_u_cpu_online_changed`); the request bit of an Off cpu is already
  clear. In K the caller, still holding `cpu_arr[target]`, wakes `target`
  out of `wait_until_online` with the wake-up IPI (`CpuLockedArray::wake_remote`
  borrows `target`'s `KernelCallPerm` from the cpu object and moves its `op`
  from Off to Idle), then releases it inside the step. The exec entries
  `syscall_cpu_online` and `syscall_cpu_online_child` require
  `cpu_present(target)` (a processor with that id was started, so the IPI
  reaches it); the trap layer refuses an id without one before it calls them
  ([TrustedBase.md](TrustedBase.md) §6.1). No U spec names presence.

Stutters (in this order, `cpu_online_syscall_result` and `cpu_online_child_syscall_result`):
CpuOwnerMismatch for an invalid `target` index; CpuIdle (cpu not Running or killed); child variant
only, ContainerKilled, ContainerLockOrderConflict (R9), and ContainerZombie at `P`; CpuOwnerMismatch
for a `target` that `C` does not own, or on the child variant `i >= P.children.len()` or a `target`
that `P.children[i]` does not own; CpuNotOff. On the child variant the checks after ContainerLockOrderConflict
read `mid` and record the lock and release steps.

## 4b. cpu_offline_check — one step before each schedule

Status: conforms, including the Hold/Release protocol (Batch 2 validation, §2).

Entry `cpu_offline_check(cpu_id) -> OfflineCheckResult { Continue, Off }`
is run by the trap layer on every cpu right before each `syscall_schedule`:
from a running thread (timer tick, `sys_schedule`) and on each pass of the
idle loop. It is not a syscall: no `Caller`, and `C` is
`cpu.owning_ctn` (R3). The cpu that goes Off is the one running the
entry (`cpu_id == lctx.cpu_id()`); the trap layer halts it afterwards.

- Sections. The probe section write-locks `cpu`, then the non-U request cell
  `F(C, cpu_id)` (major 104, fixed owner `(Some(C.depth), None)`), reads it,
  and releases the cell. A clear bit releases `cpu` and continues with no
  step. A set bit keeps `cpu` write-held across a boundary, recording the
  lock-only hold step. The decision section then write-locks, when the cpu
  is Running, `current_prc` and `current_thrd` unless killed,
  reacquires and rereads `F(C, cpu_id)`, and, while the bit is still set,
  write-locks `CS(C)` unless killed, then shard `cpu_id` of `C`'s scheduler
  and `(cpu_id, KERNEL_DEFAULT_PCID)` needflush, and commits; otherwise it
  releases every lock with the release step.
- Hold step (`cpu_offline_check_hold_step`): pre `cpu_offline_check_hold_step_pre`
  (live, non-Off, unlocked `cpu` with `C.cpu_offline_requests[cpu_id]`, whose
  running thread, if any, `cpu` does not write-hold);
  effect: `cpu` becomes write-locked, nothing else changes.
- Release step (`cpu_offline_check_release_step`): pre: `cpu`, write-held since
  the hold step, does not write-hold its running thread or its container; `cpu`
  is unlocked; nothing else changes.

**cpu_offline_check step** (`cpu_offline_check_go_off_step`, label
`flushed_default_pcid`)

- Pre: `index_valid(cpu_id)`, `!(cpu.state is Off)`, `C` present,
  `C.cpu_offline_requests[cpu_id]`, `W(cpu)` since the hold step, `Unlocked(CS(C))`;
  if `cpu.current_thrd is Some(prev)`: `prev` and `cpu.current_prc` are
  present, not killed, `Unlocked`, `prev.state == RUNNING { cpu_id }`, and
  `prev.owning_prc == cpu.current_prc`.
- Effect (`kernel_u_cpu_went_off`): `cpu.state = Off`,
  `cpu.current_prc = cpu.current_thrd = None`;
  `C.cpu_offline_requests[cpu_id] = false`; `prev`, if any, becomes
  `SCHEDULED { cpu_id }` with `pending_ret = None` and is pushed on `C.run_queues[cpu_id]`; `cpu_tlb` keeps its domain, every `(cpu_id, p)`
  entry with `p != KERNEL_DEFAULT_PCID` becomes empty, and
  `(cpu_id, KERNEL_DEFAULT_PCID)` is reset to empty exactly when the label
  `flushed_default_pcid` holds (the cpu was Running and its default-PCID
  needflush bit was set: `cpu_offline_check_flushed_default_pcid`). Nothing
  else changes; the cpu's lock state is Unlocked again at the end.
- Trace (`cpu_offline_check_syscall_trace`): when the hold pre holds at entry,
  exactly two steps, Hold then either Release or the went-off step; otherwise
  none. Objects not held across the boundary may change in between, so the
  second step starts from the post-boundary decision state.
- Result: `cpu_offline_check_syscall_result` is evaluated on the decision state
  returned with the result (the post-boundary snapshot, or the entry for an
  early Continue); the flush label `cpu_offline_check_flushed_default_pcid`
  also reads the post-boundary state.

Refused without a step: the cpu is `being_killed`. Continue without a step: the cpu is already Off, or the probe
finds the bit clear; U is unchanged. Continue with Hold + Release: after the
boundary the bit is clear, the running thread or its process is killed (the
bit is kept and `syscall_schedule` handles the kill), or a killer marked
`CS(C)`.

**cpu_online_resume** (`cpu_online_resume(cpu_id) -> OnlineResumeResult
{ StillOff, Resumed, Refused }`, no U step)

One non-blocking attempt of a cpu that went Off, run by the trap layer's `wait_until_online`, which halts between
attempts. Under `cpu` it re-reads its state and unlocks: `StillOff` while still Off, leaving its step with its
interrupt flag clear and the halt decided, so that the trap layer's `sti; hlt` (`halt_until_interrupt`) follows at once
and the wake-up IPI of a `cpu_online` after this read ends the halt; `Resumed` once `syscall_cpu_online` has published
Idle (the trap layer then runs its idle loop); `Refused` at once for a `being_killed` cpu. No outcome changes the cpu,
and U is unchanged in all. Verified code never halts.

**cpu_halt_check** (`cpu_halt_check(cpu_id) -> HaltCheckResult { Halt, Continue, Refused }`, no U step)

The last kernel step of an idle-loop iteration in which every other step (`cpu_offline_check`, `syscall_schedule`,
`rebalance_pull`, the orphan pull) looked and found nothing. Under `cpu`, its offline request cell and its own shard,
the Idle cpu checks that the shard is empty and the request bit clear: `Halt` then, leaving its step with its interrupt
flag clear and the halt decided, so that the trap layer's `sti; hlt` follows at once and a wake-up IPI sent by a later
section that gives the cpu work keeps the halt from happening or ends it; `Continue` when it found work (the flag set
again; the idle loop looks again); `Refused` at once for a `being_killed` cpu. No outcome changes a kernel object or is
a U step. A section that gives a cpu work (a thread on its own shard, its offline request bit, or a new owning
container whose shard for it may hold threads) sends it the wake-up IPI in the same section, in its Release phase,
while it holds the lock under which it writes the work (`ipi_wake_for_work`), so the kernel invariant keeps every
cpu that is halted or decided to halt, with no vector pending, free of an offline request and, when Idle, of threads
on its own shard.

## 4c. rebalance_pull — one step

Status: conforms (focused run #28512).

Entry `rebalance_pull(cpu_id) -> RebalanceResult { Nothing, Pulled { thrd_ptr } }`
is run by the trap layer on an Idle cpu after `syscall_schedule` returns Idle.
It is not a syscall: no `Caller`, and `C` is `cpu.owning_ctn`. Let
`Q = C.run_queues` and `v = first_nonempty_shard(Q, 0, cpu_id)`, the lowest
shard other than `cpu_id` whose queue is non-empty.

- U locks acquired and released in the step: `cpu` and the moved thread.
  Non-U: shards `0..=v` of `C`'s scheduler in cpu-id order, and shard `cpu_id`
  when `v < cpu_id`.

**Step** (`rebalance_pull_step_pre`, `rebalance_pull_step`)

- Pre: `cpu.state is Idle`, `C` present, `Q[cpu_id]` empty, `v is Some`,
  `t = Q[v][0]` present, `!t.being_killed`, `t.state == SCHEDULED { v }`, owned by
  `C`; `Unlocked(cpu)`, `Unlocked(t)`.
- Effect (`kernel_u_rebalance_pull_changed`): `Q[v] = Q[v].skip(1)`,
  `Q[cpu_id] = seq![t]`, `t.state = SCHEDULED { cpu_id }`; nothing else
  changes.
- Result: `rebalance_pull_syscall_result(u, cpu_id)` is `Pulled { t }` exactly
  when the step pre's non-lock conditions hold; the trace predicate
  `rebalance_pull_syscall_trace` records whether it pulled. After `Pulled` the
  trap layer runs `syscall_schedule` again; after `Refused` it looks again; after `Nothing` it runs the orphan
  pull and, when that pulls nothing either, `cpu_halt_check` (§4b), which lets it halt only with its own shard empty
  and no offline request; a halted cpu runs the loop again after the interrupt that ends the halt.

Stutters (no U step): `Refused` for a `being_killed` cpu, and for an Idle cpu with an empty own shard whose victim head
`Q[v][0]` is killed; `Nothing` when the cpu is not Idle, `Q[cpu_id]` is non-empty, or every other shard is empty.

### Orphan pull: rebalance_orphan_pull — one step

Entry `rebalance_orphan_pull(cpu_id, cursor) -> RebalanceResult` is run by the
trap layer on a non-Off cpu: on a running cpu before `schedule_from_running` on
every 16th timer tick from user mode, and on an idle cpu once after
`rebalance_pull` returns `Nothing`, before its halt check. The trap layer keeps a
per-cpu cursor and advances it by one modulo `NUM_CPUS` after every call; the
model sees the cursor as an argument. It is not a syscall: no `Caller`, and `C`
is `cpu.owning_ctn`. A cpu `c` serves `C` when it is owned by `C` and not
Off (`cpu_serves_container`); shard `c` is an orphan shard when `c` does not
serve `C`. The victim `v = orphan_victim(u, C, cursor, cpu_id)` is the first
orphan shard other than `cpu_id` at or after `cursor`, wrapping around to shard
0 (`first_orphan_shard`); a cursor at or past `NUM_CPUS` scans from 0.

- U locks acquired and released in the step: `cpu`, `C`'s cpu set (read unless
  marked, on running and idle cpus alike: a set its container's killer marked
  returns `Nothing`, and a reader waiting on a slot the killer holds sees the
  mark and gives up), and the moved thread. Non-U: shards `cpu_id` and `v` of `C`'s
  scheduler, the lower index first. The victim is decided from the cpu-set data
  under that lock.

**Step** (`rebalance_orphan_pull_step_pre`, `rebalance_orphan_pull_step`)

- Pre: `!(cpu.state is Off)`, `C` present, `v is Some`, `Q[v]` non-empty,
  `t = Q[v][0]` present, `!t.being_killed`, `t.state == SCHEDULED { v }`, owned by
  `C`; `Unlocked(cpu)`, `Unlocked(t)`.
- Effect (`kernel_u_rebalance_orphan_pull_changed`): `Q[v] = Q[v].skip(1)`,
  `Q[cpu_id] = Q[cpu_id].push(t)`, `t.state = SCHEDULED { cpu_id }`; nothing
  else changes. The own shard may be non-empty: `t` joins its tail.
- Result: `rebalance_orphan_pull_syscall_result(u, cpu_id, cursor)` is `Pulled { t }`
  exactly when `!cpu.being_killed`, the cpu is not Off, `C`'s cpu set is not marked,
  `v is Some`, `Q[v]` is non-empty, and its head is not killed;
  `rebalance_orphan_pull_syscall_trace` records whether it pulled.

Stutters (no U step): `Refused` when the cpu is killed or the victim head is killed; `Nothing` when `C`'s cpu set is
marked (an idle cpu of a dying container, which owns no thread), every other shard's cpu serves `C`, or `Q[v]` is
empty. One call moves at most one thread.

## 4d. pci_attach_dma — one step

Status: conforms with anchor DIDs (§15; Batch 3, workspace run #34166, noninterference run #34165, monolith run #34167).

Issued by a running thread for its process `P` (`cpu.current_prc`);
the B/D/F `(bus, device, function)` must name a PCI function `P` owns (it is
in `PT(P).pci_functions`), and `P` must have an IOMMU table. There is no
detach syscall: a transfer (§11), exit (§17), and kill (§18) detach.

- Arguments: `bus`, `device`, `function`; the trap layer guarantees
  `pci_bdf_valid`.
- U locks acquired and released in the step: `cpu`, `P`, `PT(P)` read-locked
  (10004) to look the function up in its array, and, after the checks pass,
  `IT(P)` (10006). Non-U: the root table lock (10005), taken after `PT(P)`
  and held across the checks and the attach; `IT(P)` is write-locked under it.
- Pre: `index_valid(cpu_id)`, `cpu.state is Running`, `P` present,
  `Unlocked(cpu)`, `Unlocked(P)`, `!P.being_killed`,
  `PT(P).pci_functions.dom().contains((bus, device, function))`,
  `P.it is Some`, `Unlocked(IT(P))`,
  `!iommu_root_table.attached[bus][device][function]`.
- Effect: `iommu_root_table.attached[bus][device][function] = true`, and
  `IT(P).did` keeps its value or, when `None` (first attach), becomes the
  function's candidate DID `pci_bdf_flat_index(bus, device, function)`, which makes
  the function the table's `did_bdf` (§15; `kernel_u_pci_attach_dma_changed`). The IOTLB
  is unchanged. In K `iommu_root_table_attach` publishes the context entry
  with `IT(P)`'s root and DID (`publish_context_entry`: upper word first, P
  last). No invalidation is needed: `CAP.CM = 0` caches no not-present
  entry, and an adopted candidate DID is inactive, so its domain is empty.

Stutters (in this order): CpuIdle (cpu not Running or killed), ProcessKilled, PciOwnerMismatch, PciNoIommuTable,
PciAlreadyAttached.

## 4e. pci_claim — one step

Status: implemented and verified (phase 2, 2026-11-19; `syscall_pci_claim`, syscall 57).

Issued by a running thread for its process `P`; `P` must be the root process
of the root container (`P.parent is None` and the container of `P` has no
parent: the same statement in exec, which reads both from read-only data, and
in U). It makes the unowned function `(bus, device, function)` `P`'s.

- Arguments: `bus`, `device`, `function`; the trap layer guarantees
  `pci_bdf_valid` (the same check as `pci_attach_dma`).
- U locks acquired and released in the step: `cpu`, `P`, and `PT(P)`
  write-locked (10004). Non-U: the root table lock (10005), taken under
  `PT(P)` once the array has a free entry.
- Pre (`pci_claim_step_pre`): `Unlocked` for `cpu`, `P`, and `PT(P)`,
  `!P.being_killed`, `P` the root process of the root container,
  `PT(P).pci_functions.dom().len() < PCI_FUNCTIONS_PER_PROCESS` (8), and
  `iommu_root_table.owners[bus][device][function] is None`.
- Effect (`kernel_u_pci_claim_changed`): `PT(P).pci_functions` gains the
  function with count 0 and its root-table owner becomes `Some(P)`. Nothing
  is attached; `pci_attach_dma` (§4d) attaches.
- Result (`pci_claim_syscall_result`), stutters in this order: CpuIdle (cpu
  not Running or killed), ProcessKilled, PciNotRootProcess, PciFunctionArrayFull,
  PciAlreadyOwned; otherwise Success.

## 5. new_thread, new_thread_with_endpoint — enter, finish

Status: conforms (focused run #27397).

- Arguments: `regs`, `uses_fp` (bit 0 of `r15`, §14); for the endpoint variant, `endpoint_index`.
- U locks retained from enter to finish: `cpu`, `P`, `T`, and `E(endpoint_index)`
  for the endpoint variant. Non-U: shard `cpu_id` of the container scheduler
  and the new page.
- Progress: `NewThread { regs, uses_fp, edp_idx }` between enter and finish.
- Derivation: enter and finish read `P` as `cpu.current_prc->Some_0` and
  `C` as `cpu.owning_ctn`; `W(cpu)` keeps both stable until finish.

**Enter**

- Pre: `Caller`, `prog is None`, `cpu.current_prc == Some(P)`,
  `thr.owning_ctn == cpu.owning_ctn`, `thr.state == RUNNING { cpu_id }`,
  `!thr.being_killed`, `!P.being_killed`, `thr.quota_4k >= 1`; for the endpoint variant,
  `edp_idx_valid(endpoint_index)` and `E(endpoint_index)` present; `Unlocked`
  for `cpu`, `P`, `T`, and the endpoint.
- Effect: write-locks those objects and records `NewThread { regs, uses_fp,
  endpoint_index }`.

**Finish**

- Pre: `prog is NewThread`; `W` for `cpu`, `P`, `T`, and the endpoint at the
  recorded `endpoint_index`.
- Effect: `kernel_u_new_thread_changed`: one 4K quota of `T` funds a new
  `SCHEDULED { cpu_id }` thread (the last of `new_u.prc_mp[P].owned_thrds`)
  with `last_cpu = cpu_id`, the recorded `regs`, `fp = Some(fp_init_state())` when the
  recorded `uses_fp` holds and `None` otherwise, and the optional endpoint; it joins
  `C`'s thread set and the tail of `C.run_queues[cpu_id]`.
  The step unlocks `cpu`, `P`, `T`, and the endpoint and clears `prog`.

Stutters: CpuIdle (cpu not Running or killed), ProcessKilled, ThreadKilled, NoQuota, a missing endpoint descriptor.

## 5a. new_endpoint — lock, enter, finish, release

Status: conforms, including R9 and R10.

- Arguments: `endpoint_index`.
- Steps: the container lock step (R10), enter, finish, and the release step;
  a rejection after the lock step records the lock and release steps only.
- U locks: `cpu` and `C` from the lock step to the release step; `P` and `T`
  from enter to finish. Non-U: the new page. The new endpoint is created
  write-locked and unlocked inside finish.
- Progress: `NewEndpoint { edp_idx }` between enter and finish.
- Derivation: every step reads `C` as `cpu.owning_ctn`, `P` as
  `cpu.current_prc->Some_0`, and `T` as `cpu.current_thrd->Some_0`;
  `W(cpu)` keeps them stable until the release step.
- Why a separate release step: finish rekeys the new endpoint's page
  (`update_lock_id`), which needs the Release phase, while the container must
  be released first in its section (R9); so the container and the cpu are
  released in a section of their own.

**Enter**

- Pre: `cpu_and_container_held`, `cpu_runs_live_thread_at_entry` (`prog is None`),
  `thr.owning_ctn == C`, `!C.being_killed`, `!C.zombie`, `!P.being_killed`,
  `!thr.being_killed`, `edp_idx_valid(endpoint_index)`,
  `thr.edp_descriptors[endpoint_index] is None`, `thr.quota_4k >= 1`;
  `Unlocked` for `P` and `T`.
- Effect: write-locks `P` and `T` and records `NewEndpoint { edp_idx: endpoint_index }`.

**Finish**

- Pre: `prog is NewEndpoint` with a valid `slot`; `W` for `cpu`, `C`, `P`, and `T`.
- Effect: `kernel_u_new_endpoint_changed`: one 4K quota of `T` funds a fresh,
  unlocked endpoint `E` of `C` with an empty queue in state `RECEIVE`, held
  only at `(T, slot)`; `T.edp_descriptors[slot] = Some(E)` and `E` joins
  `C.owned_edps`. The step unlocks `P` and `T` and clears `prog`; `cpu` and
  `C` stay held.

Result (`new_endpoint_syscall_result(pre, mid, ..)`): CpuIdle (cpu not Running or killed), ContainerKilled,
ContainerLockOrderConflict (R9) on the state at entry, no step; ContainerZombie, ProcessKilled, ThreadKilled, an
occupied descriptor (IpcEndpointTargetInUse), NoQuota on `mid`, with the lock and release steps.

## 6. mmap_4k — enter (or hold, enter), directory/downgrade/leaf steps, exit

Status: conforms (package run #34662; Batch 1 integration workspace run
#34689, noninterference run #34690, monolith run #34691).

- Arguments: `va`, `range`; `R = mmap_4k_syscall_va_range(va, range)`.
- U locks: `cpu` and `T` are write-locked once and kept from the first section
  to exit or release, including across the read-miss → fill retry; `PT(P)` is
  read-locked to read, or write-locked to fill and then downgraded. Non-U: the
  allocator of `C`, the range's 2M windows, and the new pages.
- Progress: `Mmap4k { range: R, mapped, directory, phase }` with
  `phase ∈ {Read, Fill, Filled}`.
- `mmap_4k_locked(u, cpu_id)`: `current_thrd is Some`, `T` and `P` present,
  `PT(P)` present, `W` for `cpu` and `T`, and `PT(P)` locked.
- Result (`mmap_4k_syscall_result`), checked in this order: `range == 0`,
  overflow, or an unaligned or invalid `va` → Error; cpu not Running or
  marked → CpuIdle; thread killed → ErrorThreadKilled;
  `thr.quota_4k < 4 * R.len` → ErrorNoQuota; a kernel-range VA → Error; a VA
  of `R` mapped by a 4K leaf or covered by a 2M or 1G leaf → ErrorVaInUse;
  else Success. The quota check asks for four 4K quota per page (the page and
  up to three directory pages) whether or not the directory pages exist; the
  call consumes one quota per page it installs (Directory and Leaf below), and
  the rest stays with `T`.

**Hold** (`mmap_4k_hold_step_pre`, `mmap_hold_step`)

- Recorded when the read section finds a 2M window of `R` without an L2 page:
  it releases only `PT(P)` (no rlock→wlock upgrade exists) and ends its section
  with `cpu` and `T` still write-locked.
- Pre: `Caller`, `Unlocked` for `cpu` and `T`, `prog is None`, `!thr.being_killed`,
  `P` present with a pagetable, `R.wf()`, `R.len > 0`, `UserVa(u, R)`,
  `thr.quota_4k >= 4 * R.len`.
- Effect: write-locks `cpu` and `T`; nothing else (lock-only, so absent from
  `nonlock_view()`).

**Enter** (`mmap_4k_enter_step_pre`, `mmap_4k_enter_step`, `phase`)

- Pre: `Caller`, `prog is None`, `!thr.being_killed`, `P` present with a pagetable;
  to read, `Unlocked` for `cpu` and `T` and `PT(P)` not write-locked; to fill,
  `W` for `cpu` and `T` (held since the hold step) and `PT(P)` `Unlocked`;
  `R.wf()`, `R.len > 0`, `UserVa(u, R)`, `thr.quota_4k >= 4 * R.len`; no VA of
  `R` in `PT(P).mapping_4k`, and no `mapping_2m` or `mapping_1g` leaf covers a
  VA of `R`.
- Effect: `cpu` and `T` are write-locked (already so to fill); `PT(P)` is
  read-locked to read or write-locked to fill; `prog = Mmap4k { R, 0, None,
  phase }`.

**Directory**, **Downgrade**, **Leaf** (`mmap_4k_middle_step`)

- Directory: one 4K quota of `T` installs one missing directory page in the
  fill phase. Downgrade: `PT(P)` write → read lock, `phase = Filled`. Leaf
  (outside the fill phase): one 4K quota is consumed; `R[mapped]` maps to a
  present, writable, executable entry owned by `C` whose page is in no
  process's `mapping_4k` of either its pagetable or its IOMMU table and is
  named by no translation U shows under a non-default PCID of a valid cpu, nor
  by any IOTLB translation (`kernel_u_no_usable_translation_overlaps_frame`);
  `mapped` increases and `directory` resets to `None`.

**Exit** (`mmap_4k_exit_step_pre`, `mmap_4k_exit_step`)

- Pre: `mmap_4k_locked`, `prog is Mmap4k`, not in the fill phase,
  `mapped == R.len`, `directory is None`.
- Effect: unlocks `cpu` and `T`, drops `T`'s read lock on `PT(P)`; clears `prog`.

**Release** (`mmap_release_step_pre`, `mmap_release_step`)

- Recorded when the fill section rejects `R` (in use or invalid): it releases
  `PT(P)`, `T`, and `cpu`.
- Pre: `W` for `cpu` and `T`, `prog is None`. Effect: unlocks `cpu` and `T`;
  nothing else (lock-only).

Traces (`mmap_4k_syscall_trace(trace, cpu, va, range, phase)`): success is
`[Enter{Read}, range steps…, Exit]` with `range + 2 <= len <= 4 * range + 3`, or
`[Hold, Enter{Fill}, range steps…, Exit]` with one more step; the business
trace has `range + 2 <= nonlock_view().len() <= 4 * range + 3` either way.
Failure is `[]` or `[Hold, Release]` (`mmap_4k_syscall_failure_trace`), and
`nonlock_view()` is empty.

The scalar result `ret` equals `mmap_4k_syscall_result` evaluated at the
snapshot selected by the trace:

- The syscall's entry state `pre` when it rejects without recording a step.
- `trace[0].old_u` on a successful read attempt, at `Enter{Read}`.
- `trace[1].old_u` after `Hold`. This is the start of `Enter{Fill}` on
  success or `Release` on rejection, so it includes changes by other CPUs
  between the hold and the fill attempt.

When the check at `pre` returns an error other than `ErrorVaInUse`, the
selected snapshot equals `pre`. The `mmap_4k_syscall_ensures` also guarantees
that a successful call maps the entire requested range in the current
process's page table.

Stutters: argument errors, CpuIdle (cpu not Running or killed), ThreadKilled,
NoQuota, a kernel-range VA (Error), and VaInUse found by the read section.

## 7. unmap_4k — enter, leaf/flush/flushed/refund steps, exit

Status: conforms. unmap_4k does not lock the container (R9 does not apply).

- Arguments: `va`, `range`; `R` as for mmap.
- U locks retained from enter to exit: `cpu`, `T`, `PT(P)` read-held, and the
  existing 2M windows of `R` write-held. Non-U: PCID needflush and TLB state,
  and the allocator quota of `C` and its ancestors.
- Progress: `Unmap4k { range: R, unmapped, flushed }`.
- `unmap_4k_locked(u, cpu_id)`: `W` for `cpu` and `T`, `PT(P)` read-held, the
  windows of `R` held.

**Enter**

- Pre: `cpu_runs_live_thread_at_entry`; `Unlocked` for `cpu` and `T`; `PT(P)`
  not write-locked; every 2M window of `R` exists and is unlocked; `C` exists;
  `R.wf()`, `R.len > 0`, `UserVa(u, R)`; every VA of `R` is in
  `PT(P).mapping_4k` and maps RAM.
- Effect: write-locks `cpu` and `T`, read-locks `PT(P)`, write-locks the
  windows of `R`; `prog = Unmap4k { R, 0, false }`.

**Leaf** (parameter `va`, the kernel's choice; R1)

- Pre: `unmap_4k_locked`, `prog is Unmap4k`, `unmapped < R.len`, `!flushed`,
  `va ∈ R`, `va` mapped in `PT(P)`.
- Effect: removes `va` from `PT(P).mapping_4k`; `unmapped + 1`.
- In the trace (`unmap_4k_leaf_trace_step`, without `va`): the new
  `mapping_4k` is the old one restricted to a subset of its domain whose
  complement is a finite set of exactly one key of `R`; `unmapped + 1`.


**Flush**

- Pre: `unmap_4k_locked`, `prog is Unmap4k`, `unmapped == R.len`, `!flushed`.
- Effect: `CS(C)` becomes or stays read-held by `cpu_id`, which the step
  allows only when `CS(C)` is not write-locked; exactly one
  `(cpu', u.prc_mp[P].pcid)` TLB entry becomes empty
  (`kernel_u_cpu_tlb_pcid_flushed`). A cpu that does not run the PCID is not
  flushed: the kernel only marks its key for a flush (`mark_pcid_needflush_and_load`),
  and U then shows that key empty, which is the change this step records; a
  mark that leaves U unchanged (the key was empty or current) records no step. The same guard is part of
  `current_process_tlb_va_flush_step` and of the caller variants (§11e), so it holds
  for every flush step of unmap_2m, mmap_2m, mmap_1g, unmap_1g, and the PCI BAR
  map and unmap paths, which reuse these step relations.

**Flushed**

- Pre: as for flush.
- Effect: `flushed = true`.

**Refund**

- Pre: `unmap_4k_locked`, `prog is Unmap4k`, `unmapped == R.len`, `flushed`.
- Effect (`unmap_4k_refund_step`): one container in `C` or `C.uppertree_seq`
  gains 4K quota (`kernel_u_container_quota_4k_increased`), or the thread `T`
  alone gains 4K quota and ends with at most `THREAD_QUOTA_4K_REFUND_CAP`
  (4096). The ancestors are not locked in U; their quota is guarded by
  allocator quota locks inside the step (R5).
- The pages freed from `C` itself (the direct depth) refund in one step: when
  their count `d` is non-zero and `T.quota_4k + d <= THREAD_QUOTA_4K_REFUND_CAP`,
  all `d` go to `T.quota_4k` under the cpu and thread locks already held,
  taking no allocator quota lock; otherwise all `d` go to `C` as before. One
  call never splits `d`. Pages freed from ancestors always refund to their
  container. `THREAD_QUOTA_2M_REFUND_CAP` (8) and `THREAD_QUOTA_1G_REFUND_CAP`
  (1) are defined for the 2M and 1G unmaps (map_4k `unmap_4k_spec.rs`).

**Exit**

- Pre: `unmap_4k_locked`, `prog is Unmap4k`, `unmapped == R.len`, `flushed`.
- Effect: unlocks the five objects; clears `prog`.

Trace: `range + 3 <= len <= range + NUM_CPUS + MAX_CONTAINER_TREE_DEPTH + 4`.

Stutters: argument errors, CpuIdle (cpu not Running or killed), ThreadKilled, and an unmapped,
IO-mapped or kernel-range VA.

## 7c. mmap_1g, unmap_1g — 1 GiB pages

Status: implemented and verified (crates `veriflat_syscall_mmap_1g` and
`veriflat_syscall_unmap_1g`); noninterference labels `Mmap1g*` and `Unmap1g*`
(branch `proofs`). No review against §2 and no verification run number is
recorded here.

User-visible contract (syscalls 49 and 50, `sys_mmap_1g(va, range)` and
`sys_unmap_1g(va, range)`; crates `veriflat_syscall_mmap_1g` and
`veriflat_syscall_unmap_1g`, specs `syscall_mmap_1g_spec.rs` and
`syscall_unmap_1g_spec.rs`). `R` is the `range` consecutive 1G-aligned VAs from
`va` (`VaRange1g`). The step sequence is in the spec files.

- mmap_1g result, checked in this order: `range == 0`, overflow, an unaligned
  or invalid `va` → Error; cpu not Running or killed → CpuIdle; thread killed →
  ErrorThreadKilled; `thread.quota_1g < range` or `thread.quota_4k < range`
  (one L3 page per page at most) → ErrorNoQuota; a kernel-range VA → Error; a
  slot of `R` covered by any 4K, 2M, or 1G leaf → ErrorVaInUse; else Success.
- The whole range is checked under `PT(P)`'s write lock before any mutation, so
  a failure leaves no trace. On success every slot gets a fresh 1G page from
  the 1G allocator, funded by one `quota_1g` each, that no translation U shows
  under a non-default PCID and no IOTLB translation overlaps
  (`kernel_u_no_usable_translation_overlaps_frame`, as for mmap_4k and mmap_2m). A slot still holding empty
  L2/L1 tables from earlier 4K/2M unmaps first has its L3 entry hidden; the
  whole PCID is then flushed from every cpu that may cache it, and the emptied
  L2/L1 tables are freed before any leaf is mapped. Each 1G data page is zeroed before its leaf is published
  (inside the leaf step, with interrupts off on the calling cpu and the table
  write-locked).
- unmap_1g result: the argument, CpuIdle, and ErrorThreadKilled checks as for
  mmap_1g; then Success when every VA of `R` is a 1G leaf of `PT(P)` in user
  range, else Error (no partial unmap). On success the leaves are removed, the
  whole PCID is flushed from every cpu that may cache it, and each page's 1G
  quota is refunded. Refund steps (`unmap_1g_refund_step_pre`,
  `unmap_1g_refund_step`): one container in `C` or `C.uppertree_seq` gains 1G
  quota (`kernel_u_container_quota_1g_increased`), or the thread `T` alone
  gains 1G quota and ends with at most `THREAD_QUOTA_1G_REFUND_CAP` (1). The
  direct depth refunds as in §7: when its count `d` is non-zero and
  `T.quota_1g + d <= THREAD_QUOTA_1G_REFUND_CAP`, all `d` go to `T.quota_1g` in
  one step before the container refund steps, taking no allocator quota lock;
  otherwise all `d` go to `C`. Ancestors always refund to their container. The
  trace bound is unchanged. thread_exit and kill_process keep the container
  refund.

## 7a. iommu_map_4k — enter, directory/leaf steps, exit

Status: implemented (crate `veriflat_syscall_iommu_map_4k`;
`syscall_iommu_map_4k.rs`, `iommu_map_4k_range.rs`,
`iommu_map_4k_directory_step.rs`, spec `syscall_iommu_map_4k_spec.rs`);
verified with anchor DIDs (§15; Batch 3, workspace run #34166, noninterference run #34165, monolith run #34167); every step keeps
`IT(P).did`. Boot
`NR_IOMMU_MAP_4K = 45`. Noninterference labels `IommuMap4kEnter`,
`IommuMap4kDirectory`, `IommuMap4kLeaf`, `IommuMap4kExit`
(`ni_iommu_map_4k.rs`, run #34648). `domain_4k_only`
(`noninterference/src/isolation.rs`) rules out 2M/1G entries in both tables
but allows 4K IOMMU entries, and `memory_iso` separates the two domains'
pages across every pair of page-table and IOMMU-table 4K entries.

Maps the pages mapped at `va_range` in `PT(P)` into `IT(P)` at `iova_range`,
as share_4k (§8) maps a page a second time.

- Arguments: `va`, `iova`, `range`; `VR = iommu_map_4k_syscall_range(va, range)`,
  `IR = iommu_map_4k_syscall_range(iova, range)`. Both are `VaRange4k`; `iova`
  needs `spec_va_4k_valid` (4K-aligned, L4 index at least
  `KERNEL_MEM_END_L4INDEX`), and only `VR` is checked against `UserVa`.
- U locks retained from enter to exit: `cpu`, `P`, `T` (write), `PT(P)`
  (read), `IT(P)` (write). `C` is not locked. Non-U: the existing 2M windows
  of `VR` (10007) for the whole call, the allocator of `C` and the new pages,
  and each mapped page's lock.
- Lock order: `cpu`, `P`, `T`, `PT(P)` (read), `IT(P)`, the windows of `VR`.
- Progress: `IommuMap4k { va_range: VR, iova_range: IR, mapped, directory }`.
- `iommu_map_4k_locked(u, cpu_id)`: `W` for `cpu`, `T`, `P`, and `IT(P)`;
  `PT(P)` read-locked.

**Enter** (`iommu_map_4k_enter_step_pre`, `iommu_map_4k_enter_step`)

- Pre: `Caller`, `prog is None`, `!thr.being_killed`, `!P.being_killed`, `C` present;
  `Unlocked` for `cpu`, `T`, `P`, and `IT(P)`; `PT(P)` not write-locked;
  `VR.wf()`, `IR.wf()`, `VR.len > 0`, `IR.len == VR.len`, `UserVa(u, VR)`;
  every VA of `VR` is a RAM leaf (`!is_io`) of `PT(P).mapping_4k`, and no IOVA
  of `IR` is in `IT(P).mapping_4k`.
- Effect: write-locks `cpu`, `T`, `P`, and `IT(P)`, read-locks `PT(P)`;
  `prog = IommuMap4k { VR, IR, 0, None }`.

**Directory** (`iommu_map_4k_directory_step_pre`, `iommu_map_4k_directory_step`)

- Pre: `iommu_map_4k_locked`, `prog is IommuMap4k`, `mapped < IR.len`,
  `thr.quota_4k >= 1`.
- Effect: one 4K quota of `T` funds an IOMMU directory page; `directory`
  moves to a deeper level; `VR`, `IR`, and `mapped` are unchanged.

**Leaf** (`iommu_map_4k_leaf_step_pre`, `iommu_map_4k_leaf_step`)

- Pre: `iommu_map_4k_locked`, `prog is IommuMap4k`, `mapped < IR.len`,
  `VR[mapped]` mapped in `PT(P)` by a RAM leaf, `IR[mapped]` unmapped in `IT(P)`.
- Effect: `IT(P).mapping_4k[IR[mapped]] = PT(P).mapping_4k[VR[mapped]]`;
  `mapped + 1`, `directory = None`; no quota is consumed. In K the page
  gains `(IT(P), IR[mapped])` in `iommu_mappings` and `ref_count + 1`. The
  IOTLB is unchanged: `CAP.CM = 0` caches no non-present entry, so no
  invalidation is needed.

**Exit** (`iommu_map_4k_exit_step_pre`, `iommu_map_4k_exit_step`)

- Pre: `iommu_map_4k_locked`, `prog is IommuMap4k`, `mapped == IR.len`,
  `directory is None`.
- Effect: unlocks `cpu`, `T`, `P`, and `IT(P)`; drops `T`'s read lock on
  `PT(P)` (it ends Unlocked or ReadLocked); clears `prog`.

Trace (`iommu_map_4k_syscall_trace`): `range + 2 <= len <= 4 * range + 2`;
enter, then directory or leaf steps, then exit.

Stutters (in this order, `iommu_map_4k_syscall_result`): argument errors
(Error), CpuIdle (cpu not Running or killed), ProcessKilled, ThreadKilled,
PciNoIommuTable, NoQuota (`thr.quota_4k < 3 * range`: one 4K quota per IOMMU
directory level that may be missing), a kernel-range VA (Error),
IommuVaNotMapped, IommuIovaAlreadyMapped.

## 7b. iommu_unmap_4k — lock, enter, leaf/flush/refund steps, exit

Status: implemented (crate `veriflat_syscall_iommu_unmap_4k`;
`syscall_iommu_unmap_4k.rs`, `_check.rs`, `_lock.rs`, `_range.rs`); verified,
including R9 (Batch 2 validation, §2), and re-verified after the anchor-DID
migration (§15) changed the flush step (Batch 3, workspace run #34166, noninterference run #34165, monolith run #34167). Boot
`NR_IOMMU_UNMAP_4K = 46`. Noninterference labels `IommuUnmap4kEnter`,
`IommuUnmap4kLeaf`, `IommuUnmap4kFlush`, `IommuUnmap4kRefund`,
`IommuUnmap4kExit` (`ni_iommu_unmap_4k.rs`, run #34648).

- Arguments: `iova`, `range`; `IR = iommu_unmap_4k_iova_range(iova, range)`.
- Steps: the container lock step (R10), enter, leaf / flush / refund steps,
  exit; a rejection after the lock step records the lock and release steps
  only (`iommu_unmap_4k_rejected_trace`).
- U locks: `cpu` and `C` from the lock step to exit; `P`, `T`, `IT(P)` from
  enter to exit.
  Non-U: per removed page the page, cache, and pool locks as in §17 reclaim,
  and the allocator quota of `C` and its ancestors. The IOTLB flush takes no
  further kernel lock; it runs under `W(IT(P))`.
- Lock order: `cpu`, `C`, `P`, `T`, `IT(P)`.
- Progress: `IommuUnmap4k { iova_range: IR, unmapped, flushed }`.
- `iommu_unmap_4k_locked(u, cpu_id)`: `W` for `cpu`, `T`, `P`, and `C`;
  `iommu_unmap_4k_table_locked` adds `W(IT(P))`.

**Enter** (`iommu_unmap_4k_enter_step_pre`, `iommu_unmap_4k_enter_step`)

- Pre: `cpu_and_container_held`, `Caller`, `prog is None`; `!being_killed` for `T`, `P`, and `C`; `!C.zombie`;
  `P.it is Some`; `Unlocked` for `P`, `T`, and `IT(P)`;
  `IR.wf()`, `IR.len > 0`, `UserVa(u, IR)`; every IOVA of `IR` is in
  `IT(P).mapping_4k`.
- Effect: write-locks `P`, `T`, and `IT(P)`; `prog = IommuUnmap4k { IR, 0, false }`.

**Leaf** (`iommu_unmap_4k_leaf_step_pre`, `iommu_unmap_4k_leaf_step`)

- Pre: `iommu_unmap_4k_table_locked`, `prog is IommuUnmap4k`,
  `unmapped < IR.len`, `!flushed`, `IR[unmapped]` mapped in `IT(P)`.
- Effect: removes `IR[unmapped]` from `IT(P).mapping_4k`; `unmapped + 1`. In
  K the leaf is only marked not present; while `W(IT(P))` holds, the
  table's DID domain may still cache it (§15).

**Flush** (`iommu_unmap_4k_flush_step_pre`, `iommu_unmap_4k_flush_step`)

- Pre: `iommu_unmap_4k_table_locked`, `prog is IommuUnmap4k`,
  `unmapped == IR.len`, `!flushed`.
- Effect: the IOTLB domain `IT(P).did` becomes empty, every other domain is
  kept, and `iommu_tlb` is unchanged when `IT(P).did is None`;
  `flushed = true`; nothing else changes. K calls
  `flush_iommu_tlb_for_table`, which issues the IOTLB-only
  `IommuTLB::invalidate_iotlb_domain` for that DID (the context cache is
  untouched), then removes each hidden leaf and returns its page to its
  owner's 4K allocator cache in atomic sections that change no U state and
  stutter.

**Refund** (`iommu_unmap_4k_refund_step_pre`)

- Pre: `iommu_unmap_4k_locked`, `prog is IommuUnmap4k`, `unmapped == IR.len`,
  `flushed`.
- Effect (`iommu_unmap_4k_refund_step`): one container in `C` or
  `C.uppertree_seq` gains 4K quota (`kernel_u_container_quota_4k_increased`),
  or the direct-depth refund goes to `T.quota_4k` under the same rule as §7.

**Exit** (`iommu_unmap_4k_exit_step_pre`, `iommu_unmap_4k_exit_step`)

- Pre: `iommu_unmap_4k_table_locked`, `prog is IommuUnmap4k`,
  `unmapped == IR.len`, `flushed`.
- Effect: unlocks the five objects, `C` first (R9); clears `prog`.

Trace (`iommu_unmap_4k_syscall_trace`):
`range + 4 <= len <= range + MAX_CONTAINER_TREE_DEPTH + 5` (the upper bound on branch `proofs`).

Result (in this order, `iommu_unmap_4k_syscall_result(pre, mid, ..)`): argument errors
(Error), CpuIdle (cpu not Running or killed), ContainerKilled,
ContainerLockOrderConflict (R9) on the state at entry, no step; ContainerZombie, ProcessKilled, ThreadKilled,
PciNoIommuTable, and a kernel-range or unmapped IOVA (IommuIovaNotMapped) on `mid`, the state the second section
starts from, with the lock and release steps.

## 7d. unmap_2m — refund

Status: implemented and verified (crate `veriflat_syscall_unmap_2m`);
noninterference labels `Unmap2m*` (branch `proofs`). No review against §2 and
no verification run number is recorded here.

The unmap_2m steps (`syscall_unmap_2m_spec.rs`) mirror §7 with 2M leaves and
2M quota. Refund steps (`unmap_2m_refund_step_pre`, `unmap_2m_refund_step`): one
container in `C` or `C.uppertree_seq` gains 2M quota
(`kernel_u_container_quota_2m_increased`), or the thread `T` alone gains 2M
quota and ends with at most `THREAD_QUOTA_2M_REFUND_CAP` (8). The direct depth
refunds as in §7: when its count `d` is non-zero and
`T.quota_2m + d <= THREAD_QUOTA_2M_REFUND_CAP`, all `d` go to `T.quota_2m` in
one step before the container refund steps, taking no allocator quota lock;
otherwise all `d` go to `C`. Ancestors always refund to their container. The
trace bound `range + 3 <= len <= range + NUM_CPUS + MAX_CONTAINER_TREE_DEPTH +
4` is unchanged. thread_exit and kill_process keep the container refund.

## 7e. mmap_2m — 2 MiB pages

Status: implemented and verified (crate `veriflat_syscall_mmap_2m`);
noninterference labels `Mmap2m*` and `Map2mDirectory` (branch `proofs`). No
review against §2 and no verification run number is recorded here.

User-visible contract (syscall 47, `sys_mmap_2m(va, range)`; spec
`syscall_mmap_2m_spec.rs`). `R` is the `range` consecutive 2M-aligned VAs from
`va` (`VaRange2m`).

- Result (`mmap_2m_syscall_result`), checked in this order: `range == 0`,
  overflow, or an unaligned or invalid `va` → Error; cpu not Running or
  marked → CpuIdle; thread killed → ErrorThreadKilled;
  `thr.quota_2m < range` or `thr.quota_4k < 2 * range` (two directory pages
  per page at most) → ErrorNoQuota; a kernel-range VA → Error; a page of `R`
  mapped by a 2M leaf, covered by a 1G leaf, or holding a 4K leaf →
  ErrorVaInUse; else Success.
- Steps (`mmap_2m_syscall_trace`): enter to read, or hold and enter to fill,
  as in §6; then middle steps (`mmap_2m_middle_step`), each one of: install
  one directory page (one 4K quota of `T`); downgrade `PT(P)`; flush the TLBs
  once after hiding the empty L1 tables of the range's 2M windows; record that
  flush; credit one hidden L1 table's 4K quota to `C` or one of its ancestors;
  publish one leaf (one 2M quota of `T`: a present, writable, executable 2M
  mapping owned by `C` of a zeroed frame that no other mapping reaches, no 1G
  frame contains, and no translation a cpu may use or IOTLB translation
  names); then exit. A fill section that rejects `R` releases as in §6
  (`mmap_2m_syscall_failure_trace`).

## 8. share_4k — directory and leaf sub-steps

Status: conforms (map_4k run #27743). Used by new_process, new_container,
and IPC pages. Both steps take only `cpu_id` and derive their objects through
`share_4k_objects`.

- Progress: `Share4k { source_range, target_range, shared, origin }`. The
  origin selects the objects:

| Origin | Source `S` | Target `D` | Quota thread `Q` | Target container `TC` | Transfer source |
|---|---|---|---|---|---|
| `NewProcess(record)` | `P` | `record.child` | `T` | `C` | none |
| `NewContainer(record)` | `P` | `u.ctn_mp[CC].root_prc`, `CC = record.child_ctn` | `T` | `CC` | `C` |
| `IpcPages { peer }` | sender's process | receiver's process | receiver | receiver's container | none |

  In IpcPages, the caller sends when `peer.state` is `IPC_TRANSIT` with `wait`
  `Receive`; the sender and receiver are the caller and `peer` accordingly.
- Stability: publish records the child (or child container) in the origin, so
  no step relies on `children.last()`. The IPC peer stays locked by the caller.
  `share_4k_locked`, part of both pres, also requires `W(peer)` and `peer` in
  `IPC_TRANSIT` with partner `T` for origin IpcPages, and for origin
  ShareCaller4k that `T.caller` is `Some` and names a present thread.

**Directory**

- Pre: `prog is Share4k`, `shared < source_range.len`, `W(Q)`,
  `Q.quota_4k >= 1`, `W(PT(D))`; with a transfer source, `W` for it and for
  `TC`.
- Effect: `Q.quota_4k - 1`; with a transfer source, exactly one page moves
  from its `owned_pgs` to `TC.owned_pgs`.

**Leaf**

- Pre: `prog is Share4k`, `shared` below both range lengths, `S != D`,
  `W(PT(S))`, `W(PT(D))`, `source_range[shared]` mapped in `PT(S)`,
  `target_range[shared]` unmapped in `PT(D)`.
- Effect: copies the source entry to `target_range[shared]` in `PT(D)`;
  `shared + 1`.

Noninterference: when the source process lies outside the observed domain
`x`, the `Share4kLeaf` hypothesis of the theorem (`noninterference/src/theorem.rs`)
requires that no process of the other domain maps the shared page in either
its pagetable or its IOMMU table 4K entries (run #34648).

## 9. new_process, new_process_with_endpoint, new_process_with_iommu_and_endpoint, new_process_share_pcid

Status: conforms (workspace run #27748). Steps: enter, publish, share steps,
finish.

- Arguments: `va`, `range`, `regs`, `uses_fp` (bit 0 of `r15`, §14), optional
  `endpoint_index`; the entry point fixes `with_iommu`. `base = 6` with IOMMU, otherwise `4`; the publish cost is
  `base - 1`.
- U locks: enter write-locks `cpu`, `P`, `T`, and the endpoint when present,
  read-locks `PT(P)`, and write-locks its source windows. The container `C` is never
  locked. Publish releases `P` and creates the child `D` and `PT(D)` (and its
  IOMMU table) write-locked. Finish releases the rest. Ordinary creation
  briefly locks the PCID allocator during Enter and releases it before the
  step boundary; Publish locks the PCID's counter cell without re-locking
  the allocator. Other non-U locks cover the scheduler, page allocator,
  and staged pages. `C.owned_prcs` is
  lock-free ghost state, so publish adds `D` without `C`'s lock. A future
  container kill must not rely on a one-shot snapshot of `owned_prcs`.
- Progress: `NewProcess(NewProcessProgress { range, regs, uses_fp, edp_idx,
  with_iommu, pcid, child: None })`, then `Share4k` whose origin is the same record
  with `child: Some(D)`.

**Enter**

- Pre: `Caller`, `prog is None`; `!being_killed` for `P`, `T`; `Unlocked` for
  `cpu`, `P`, `PT(P)`, `T`, and the endpoint; `R.wf()`, `R.len > 0`,
  `R.len <= (usize::MAX - base) / 3`, `UserVa(u, R)`; `C.free_pcids` is
  nonempty; the endpoint descriptor is present when requested;
  `thr.quota_4k >= base + 3 * R.len`; every VA of `R` is mapped in `PT(P)` by a
  RAM leaf.
- Effect: takes the locks above, pops `C.free_pcids.last()` and reserves that
  PCID on the thread; records `NewProcess` with that PCID. The allocator is
  unlocked before the Enter boundary.

**Publish**

- Pre: `prog is NewProcess`; `W` for `cpu`, `P`, `T`, and a read hold of `PT(P)`.
- Effect: creates `D` as the last child of `P` with empty write-locked tables,
  depth `P.depth + 1`, and `P`'s ancestry; updates ancestor `subtree_set`s;
  adds `D` to `C.owned_prcs`; consumes the thread's PCID reservation and
  initializes that counter's holder set to `{D}`; preserves `C.free_pcids`;
  `thr.quota_4k - (base - 1)`; unlocks `P` and the counter cell;
  `prog = Share4k { R, R, 0, NewProcess(record with child: Some(D)) }`.

**Share steps**: §8 with origin NewProcess.

**Finish**

- Pre: `prog is Share4k` with origin NewProcess and `shared == R.len`; `W`
  for `cpu`, `PT(P)`, `D`, `PT(D)`, `D`'s IOMMU table when present, `T`, and
  the endpoint.
- Effect: `kernel_u_new_thread_changed` creates the child's first thread
  `D.owned_thrds.last()` with `regs`, the FP content `uses_fp` selects (as in §5),
  and the endpoint; unlocks `cpu`,
  `PT(P)`, `D`, `PT(D)`, the IOMMU table, `T`, and the endpoint; clears `prog`.

Trace: `range + 3 <= len <= 4 * range + 3`.

Stutters, in this order: argument errors, CpuIdle (cpu not Running or killed), ProcessKilled, ThreadKilled, a missing
endpoint, NoQuota, NoPcid, and an unmapped or kernel-range source VA. The missing-endpoint and NoQuota checks
run before the PCID allocator is locked. new_process does not check whether `C` is killed.

**Shared-PCID entry (ABI 74)**

`syscall_new_process_share_pcid(va, range, regs, uses_fp)` has no endpoint or IOMMU
variant. Its separate Enter and result specs select the entry parent's PCID.
It never locks the PCID allocator, pops the free stack, or creates a thread
PCID reservation. Therefore it has no `ErrorNoPcid` result, including when
the free stack is empty. The remaining argument, caller, quota, and source
mapping checks follow ordinary creation.

Publish adds the child to the existing PCID counter's holder set and performs
a real count increment while holding that cell. It reuses the normal Publish,
`Share4kOrigin::NewProcess` sharing steps, and Finish U relations. Success
returns the ordinary `SuccessPairUsize` containing the fresh child and initial
thread identities. `new_process_share_pcid_syscall_spec` relates the returned
child's PCID to its entry parent's PCID. Every recorded own step preserves the
free stack of every container present in that step. This is not an equality
between the global entry and final free stacks: other CPUs may change them
between recorded steps. The public entry packages this behavior and its
concrete scheduled-child-thread guarantee in `new_process_share_pcid_syscall_ensures`.

## 10. new_container, new_container_with_endpoint — lock, enter, publish, share steps, finish, child release, release

Status: conforms, including R9 and R10: the first step is the container lock step; after the finish step each container
is released first in a section of its own, the child `CC` (child release step), then `C` with `cpu` (container release
step, R10); a rejection after the lock step records the lock and release steps.

- Arguments: `va`, `range`, `funding`, `process_quota`, `transfer_cpu`, `regs`,
  `uses_fp` (bit 0 of `r15`, §14); for the endpoint variant, `endpoint_index`.
- U locks: the container lock step write-locks `cpu` and `C` (R10); enter write-locks `CS(C)`, `P`, `PT(P)`, `T`, and
  `E(endpoint_index)` for the endpoint variant. Publish
  acquires and releases `transfer_cpu`, releases `CS(C)`, and creates the
  child container `CC` (with `CS(CC)` and `PA(CC)` unlocked), its root
  process `D`, and `PT(D)` write-locked. Finish releases the rest. Finish releases `P`, `PT(P)`, `D`, `PT(D)`, `T`, and the
  endpoint; the child release step releases `CC`, and the container release step `C` and `cpu`. Non-U: 2M
  tails, the schedulers, and the staged pages.
- Progress: `NewContainer(NewContainerProgress { range, funding,
  prc_quota, transfer_cpu_id, regs, uses_fp, edp_idx, child_ctn: None })`,
  then `Share4k` whose origin is the same record with
  `child_ctn: Some(CC)`.

**Enter**

- Pre: `cpu_and_container_held` (R10), `cpu.op is InStep`, `T.owning_ctn == C`;
  `Caller`, `prog is None`; `!being_killed` for `C`, `P`, `T`; `!C.zombie`;
  `Unlocked` for `CS(C)`, `P`, `PT(P)`, `T`; `R.wf()`, `R.len > 0`,
  `R.len <= (usize::MAX - 9) / 3`, `UserVa(u, R)`; `transfer_cpu < NUM_CPUS`;
  `process_quota <= funding <= usize::MAX - 9 - 3 * R.len`;
  `C.depth < MAX_CONTAINER_TREE_DEPTH`;
  `thr.quota_4k >= 9 + funding + 3 * R.len` and `thr.quota_2m >= 2`; every VA
  of `R` is mapped in `PT(P)` by a RAM leaf; `cpu_arr[transfer_cpu]` is Off and owned by `C`.
  For the endpoint variant, `edp_idx_valid(endpoint_index)`, the descriptor
  is present, and `Unlocked(E(endpoint_index))`.
- Effect: write-locks `CS(C)`, `P`, `PT(P)`, `T` (and the endpoint); records `NewContainer`.

**Publish**

- Pre: `prog is NewContainer`; `W` for `cpu`, `C`, `CS(C)`, `P`, `PT(P)`,
  `T`; `Unlocked(cpu_arr[transfer_cpu])`, which is Off and owned by `C`.
- Effect: `kernel_u_container_root_created`: `CC` becomes the last child of
  `C`, with root process `D`. `C` and each container of `C.uppertree_seq` gain
  `CC` in `subtree_set`; `2 * 512 + 9 + funding` pages of `C.owned_pgs`,
  including `CC`, `D`, and `CC.cpu_set`, move to `CC.owned_pgs`. `T` pays
  `8 + funding` 4K quota and 2 of 2M quota; `CC` receives
  `funding - process_quota` and `D` receives `process_quota`. `transfer_cpu`
  moves to `CC` and stays unlocked; `CS(C)` is released;
  `prog = Share4k { R, R, 0, NewContainer(record with child_ctn: Some(CC)) }`.

**Share steps**: §8 with origin NewContainer.

**Finish**

- Pre: `prog is Share4k` with origin NewContainer and `shared == R.len`; `W`
  for `cpu`, `C`, `CC`, `P`, `PT(P)`, `D`, `PT(D)`, `T`, and the endpoint at
  the recorded `endpoint_index`.
- Effect: `kernel_u_new_thread_changed`: creates the root thread
  `D.owned_thrds.last()` with `regs`, the FP content `uses_fp` selects (as in
  §5), and, for the endpoint variant, the endpoint in descriptor 0. It adds the thread to `CC.owned_thrds` and the
  tail of `CC.run_queues[cpu_id]` (the caller's cpu id; `CC`'s own cpu
  `transfer_cpu` takes it with `rebalance_pull`, §4c), and charges `T` one 4K
  quota; unlocks `P`, `PT(P)`, `D`, `PT(D)`, `T`, and the
  endpoint, and keeps `cpu`, `C`, and `CC` write-locked; clears `prog`.

**Child release**

- Pre: `cpu_and_container_held`, `cpu_thread_not_held` (R10); `C.children` is non-empty, and its last child `CC` is present, has `parent == Some(C)`,
  and is write-locked by `cpu`.
- Effect: `CC` unlocked, with no write owner.

**Release**: the container release step (R10) on `C` and `cpu`.

Trace: success `range + 6 <= len <= 4 * range + 6` (lock, enter, publish, share steps, finish, child release,
release). Argument errors and rejections at the cpu or at `C` record no step; a later rejection records the lock and
release steps.

Result (in this order, `new_container_syscall_result(pre, mid, ..)`): argument errors, CpuIdle (cpu not Running or
killed), ContainerKilled, ContainerLockOrderConflict (R9) on the entry state; ContainerZombie, depth overflow,
ProcessKilled, ThreadKilled, a missing endpoint descriptor (Error), NoQuota, a bad source range, IpcCpuOwnerMismatch,
IpcCpuNotOff on `mid`, the state the second section starts from.

## 11. IPC ordinary: send/receive empty, no_block, cpu, pci — one step

Status: conforms (workspace run #27751; Pci payload workspace run #28638).
The Pci payload uses anchor DIDs (§15; Batch 3, workspace run #34166, noninterference run #34165, monolith run #34167).

- Arguments: `endpoint_index`, the payload, the waiting direction fixed by the
  entry point; K-internal label `flushed_default_pcid`.
- `IpcCaller(u, cpu_id, i)`: `Caller`, `prog is None`,
  `cpu.current_prc == Some(P)`, `thr.state == RUNNING { cpu_id }`,
  `!thr.being_killed`, `edp_idx_valid(i)`, `E(i)` present,
  `T` not in `E(i).queue`, and `Unlocked` for `cpu`, `T`, `E(i)`. `P` is never
  locked: a killed caller process is caught by its killed thread.
- Stutters: CpuIdle (cpu not Running or killed), ThreadKilled, InvalidEndpoint, PeerKilled (a killed
  peer stays queued), and for no_block the NoPeer and SameDirection results.

**Block** (blocking entry points)

- Pre: `IpcCaller`; `E(i).queue` is empty or waits in the caller's direction.
- Effect: `kernel_u_ipc_block_changed`: `T` waits on `E(i)` with the payload,
  the CPU goes idle, and the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB
  entry is flushed when `flushed_default_pcid`; the cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush at its next activation.
- `flushed_default_pcid` is a K-internal choice (R1), not a function of the U
  pre-state: `ipc_block_flushed_default_pcid` reads
  `pcid_needflush[(cpu_id, KERNEL_DEFAULT_PCID)]` of the K pre-state, which U
  does not show. For an observer of U the block step is therefore
  nondeterministic in whether that TLB entry is emptied.

**Rendezvous**

- Pre: `IpcCaller`; the queue head `peer = E(i).queue[0]` waits in the
  opposite direction, differs from `T`, is present, `!peer.being_killed`, blocks on
  `E(i)`, and its container is present; `Unlocked(peer)`. A Cpu payload whose
  result is neither TypeMismatch nor SameContainer also needs `Unlocked(CS)`
  for the caller's and the peer's containers, a successful CPU transfer
  needs `Unlocked` for the transferred Off CPU. A Pci payload whose result is
  neither TypeMismatch nor SameProcess needs `Unlocked` for both processes'
  page tables, and a successful PCI transfer of an attached B/D/F needs
  `Unlocked` for the sender's IOMMU table.
- Result (`ipc_rendezvous_result`): TypeMismatch unless `peer` waits in the
  opposite direction with a matching payload kind; for Cpu, SameContainer,
  CpuOwnerMismatch (the CPU is not the sender container's), CpuNotOff, then
  Success for the sender and SuccessUsize for the receiver; for Endpoint,
  EndpointSourceInvalid, EndpointTargetInUse; for Pages, TypeMismatch on
  unequal lengths and SameProcess; for Pci, TypeMismatch unless both sides
  name the same B/D/F, SameProcess, IpcPciOwnerMismatch (the B/D/F is not in
  the sender's `PT.pci_functions`), IpcPciBarMapped (the sender maps BAR
  pages of it: its count is not 0), IpcPciReceiverFull (the receiver already
  owns 8 functions), then Success for both sides.
  Success on an Endpoint or Pages payload
  takes no step here and enters §12 or §13; otherwise the syscall returns
  this result.
- Effect: `kernel_u_ipc_rendezvous_changed`: `peer` is dequeued and scheduled
  with `ipc_peer_result` (for TypeMismatch and CallAcrossContainers, the only
  errors that dequeue a caller, the waiter result
  `ipc_rendezvous_waiter_result`: EndThread for a caller blocked by the
  page-fault entry, else the error) on the wake shard `w`: `cpu_id` when `peer` is in
  `T`'s container, otherwise `peer.last_cpu`; it becomes `SCHEDULED { w }` at
  the tail of `run_queues[w]` of its container. The same wake shard rule
  applies to the §12 and §13 finish steps. When `w` is not `cpu_id`, the
  caller sends `w` the wake-up IPI in the Release phase of the section, while
  it still write-holds shard `w` and before the enqueue (`ipi_wake_for_work`;
  no U change; nothing is sent to an id without a processor), so a halted `w`
  looks again (§4b, `cpu_halt_check`); when `w` no longer serves the peer's
  container the thread is on an orphan shard, which no halting invariant
  covers. For a CPU payload whose checks pass, the Off CPU
  moves to the receiver's container. For a Pci payload whose checks pass, the
  B/D/F leaves the sender's `PT.pci_functions`, enters the receiver's with
  count 0, and its root-table owner becomes the receiver process;
  every other function stays attached exactly when it was, and every IOMMU
  table keeps its present mappings. An unattached B/D/F changes nothing
  else. An attached one is detached and the IOTLB domain of the sender
  table's DID `d` is emptied; when the B/D/F was the table's `did_bdf`
  (`d == pci_bdf_flat_index(bdf)`), the table changes its DID as `pci_handoff_new_table_did_valid`
  states: to the candidate DID of the lexicographically smallest remaining
  attached B/D/F of the sender, or to no DID when none remains. No other
  table's DID changes. Once SameProcess has passed, both page tables are
  write-locked (10004, in address order, `wlock_pagetable_pair`) for the
  array checks; for a transfer the root table lock (non-U, 10005) follows,
  and for an attached B/D/F the sender's IOMMU table (10006), named by
  `ProcessRO.it_ptr` so the sender process stays unlocked, is
  write-locked under it before the peer's shard. The detach clears the entry
  and runs `invalidate_domain(d)`; when the B/D/F was `did_bdf`, the first
  remaining attached function of the sender's array becomes the new `did_bdf`
  (`iommu_root_table_migrate_did`). Then the sender's entry
  releases the function and a free entry of the receiver claims it
  (`update_pci_entry`). Every lock is released in the step.

## 11a. IPC call: call, call_usize, receive_call, reply_and_receive, reply_and_receive_usize, reply, reply_usize — one step

Status: conforms (focused runs #28796–#28804; handoff: workspace #28805, monolith #28806, noninterference #28807, all 0 errors; page-fault
results: focused runs #41100–#41109, workspace #41110, monolith #41129).

Synchronous call/reply over an endpoint between threads of one container,
with the CPU handed directly between caller and callee. `call` enters `E(i)`
in the CALLING direction, `receive_call` and `reply_and_receive` in the
RECEIVING_CALL direction (`is_endpoint_send_waiting`: CALLING sends,
RECEIVING_CALL receives; the queue direction is SEND for queued senders and
callers, RECEIVE for queued receivers and receive-callers). `reply` takes no
endpoint: it schedules the recorded caller and keeps the CPU (IpcReplyWake).

- Arguments: `endpoint_index` (none for `reply`), the payload (`Empty` for
  `call`, `receive_call`, `reply_and_receive`, and `reply`; `Usize { value }`
  for the `_usize` entries); K-internal label `flushed_pcid`, as §4.
- Payloads are not type-checked between a call and its acceptance: a
  `call` and a `call_usize` are both accepted by `receive_call`. A delivered
  `Empty` returns Success, `Usize { value }` returns
  `SuccessUsize { value }`, and the `PageFault { error_code, addr, rip }`
  payload of a page-fault call returns
  `SuccessThreeUsize { error_code, addr, rip }` (`ipc_call_result`). A
  `reply_and_receive` value is written into the caller's frame by the trap
  layer when the CPU is handed back; a `reply` value is recorded in the
  caller's `pending_ret` and reaches its frame when the scheduler resumes it.
- CALLING and WAITING_REPLY carry `in_interrupt`, true for a call the
  page-fault entry made (§11c). A reply delivers `ipc_reply_result` of the
  caller's state and the payload: to a caller blocked by the page-fault entry
  ResumeUnchanged for `Empty` (the trap layer writes nothing into its frame,
  so it re-executes the faulting instruction) and EndThread for `Usize` (the
  trap layer ends it with `thread_exit`), to any other caller
  `ipc_call_result` of the payload.
- Entry (`ipc_entry_result` with the call directions, and
  `ipc_reply_and_receive_entry_result` for `reply_and_receive`): ThreadKilled;
  ReplyOutOfPhase when a RECEIVING_CALL entry already records a caller, or a
  `reply_and_receive` records none; InvalidEndpoint; then block for `call`
  and `receive_call`; for `reply_and_receive` a recorded caller that is an
  unmarked `DANGLING` thread is freed (below) without looking at `E(i)`, and
  otherwise SameDirection when `E(i).queue` holds senders or callers;
  PeerKilled (the killed head, or the
  killed recorded caller, stays where it is). `reply`
  (`ipc_reply_wake_entry_result`): CpuIdle, ThreadKilled, ReplyOutOfPhase
  when no caller is recorded, PeerKilled for a killed recorded caller.
- Seven user entries share four exec functions: `syscall_call` (`call`,
  `call_usize`), `syscall_receive_call`, `syscall_reply_and_receive`
  (`reply_and_receive`, `reply_and_receive_usize`), and `syscall_reply`
  (`reply`, `reply_usize`; syscalls 62 and 63).

**Block** (`call`, `receive_call`)

- As §11 Block with waiting state CALLING or RECEIVING_CALL; a
  `receive_call` queues with the `Empty` payload.

**Rendezvous error** (`call`, `receive_call`)

- Pre: as §11 Rendezvous.
- Result (`ipc_rendezvous_result`): a `call` meeting a RECEIVING_CALL head,
  or a `receive_call` meeting a CALLING head, returns CallAcrossContainers
  (the handoff below applies when the head is of the caller's container);
  any other head returns TypeMismatch. Both sides get the result, except that
  a queued caller blocked by the page-fault entry gets EndThread
  (`ipc_peer_result`, §11).
- Effect: `kernel_u_ipc_rendezvous_changed`, as §11.

**IpcCallHandoff** (`call`)

- Pre (`ipc_call_handoff_step_pre`): `IpcCaller`, `T.callee is None`, the
  head `S = E(i).queue[0]` waits in the RECEIVE direction, differs from `T`,
  is present and unlocked, `!S.being_killed`, `S.state is RECEIVING_CALL`,
  `S.caller is None`, `S.callee is None`, `S` blocks on `E(i)`, `S` is of
  `T`'s container, and `S.owning_prc` is present.
- Effect: `kernel_u_ipc_call_handoff_changed`: `S` is dequeued, becomes
  `RUNNING { cpu_id }` with `caller = Some(T)`, `last_cpu = cpu_id`, and no
  blocking endpoint; `T` becomes
  WAITING_REPLY with `callee = Some(S)` and the `in_interrupt` of its call; the CPU's current process and
  thread become `S`'s; the `(cpu_id, pcid)` TLB entry is flushed when
  `flushed_pcid` is `Some(pcid)`; the cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush at its next activation. The syscall returns `ipc_call_result` of
  the call payload, delivered to `S`.

**IpcAcceptCall** (`receive_call`)

- Pre (`ipc_accept_call_step_pre`): `IpcCaller`, `S.caller is None`,
  `S.callee is None`, the head `T = E(i).queue[0]` waits in the SEND
  direction, differs from `S`, is present and unlocked, `!T.being_killed`,
  `T.state is CALLING`, `T.callee is None`, `T` blocks on `E(i)`, and `T` is
  of `S`'s container.
- Effect: `kernel_u_ipc_accept_call_changed`: `T` is dequeued, becomes
  WAITING_REPLY with `callee = Some(S)`, the `in_interrupt` of its CALLING
  state, and no blocking endpoint, and is not scheduled; `S` records `caller = Some(T)` and keeps running. The syscall
  returns `ipc_accept_call_result`: `ipc_call_result` of `T`'s payload.

**IpcReplyHandoff** (`reply_and_receive`)

- Pre (`ipc_reply_handoff_step_pre`): `IpcCaller`, `S.caller == Some(T)`,
  `S.callee is None`, `E(i).queue` is empty or waits in the RECEIVE
  direction, `T` differs from `S`, is present and unlocked, `!T.being_killed`,
  `T.state is WAITING_REPLY`, `T.callee == Some(S)`, `T` is of `S`'s
  container, and `T.owning_prc` is present.
- Effect: `kernel_u_ipc_reply_handoff_changed`: `T` becomes
  `RUNNING { cpu_id }` with `callee = None` and `last_cpu = cpu_id`;
  `S` becomes RECEIVING_CALL with
  `caller = None` and the `Empty` payload, and is queued at the tail of
  `E(i)`, whose direction becomes RECEIVE when it was empty; the CPU's
  current process and thread become `T`'s; the `(cpu_id, pcid)` TLB entry
  is flushed when `flushed_pcid` is `Some(pcid)`; the cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush at its next activation. The syscall returns
  `ipc_reply_result(T.state, payload)`, delivered to `T`.

**IpcReplyWake** (`reply`)

- Pre (`ipc_reply_wake_step_pre`): `cpu_runs_live_thread_at_entry`, the CPU
  and `S` unlocked, `S`'s container present, `S.caller == Some(T)`,
  `S.callee is None`, `T` differs from `S`, is present and unlocked,
  `!T.being_killed`, `T.state is WAITING_REPLY`, `T.callee == Some(S)`, and `T` is
  of `S`'s container.
- Effect (`ipc_reply_wake_step`): `T` becomes `SCHEDULED { cpu_id }` with
  `callee = None` and `pending_ret = Some(ipc_reply_result(T.state, payload))` and is
  pushed on shard `cpu_id` of its container's scheduler; `S` drops `caller`
  and keeps the CPU. The syscall returns Success to `S`.

**Dangling caller** (`reply`, `reply_and_receive`)

- Pre (`ipc_reply_wake_take_over_step_pre`;
  `ipc_reply_and_receive_take_over_step_pre`, which also needs a descriptor
  at `i` but does not look at `E(i)`): `cpu_runs_live_thread_at_entry`,
  `S`'s container present, `S.caller == Some(X)`, `S.callee is None`, `X`
  differs from `S`, is present, `!X.being_killed`, `X.state is DANGLING`,
  and `X.callee == Some(S)`; either the cpu, `S`, and `X` are all
  unlocked, or, after the lock step below, all three are write-locked by
  `cpu_id` and the cpu is `InStep`.
- Effect (`ipc_reply_dangling_caller_freed_step`), one step: `S` drops
  `caller`; `X` is freed (`kernel_u_dead_thread_freed`): it leaves the
  thread map and its container's thread set, and the container that owns
  its page gains one `quota_4k`; the cpu and `S` end unlocked. `S` keeps
  running and the syscall returns ErrorIpcCallerKilled; `reply_and_receive`
  does not wait on `E(i)`.
- When the 4K cache on `cpu_id` of the page's owner is full, it is drained
  first, and the locks taken so far show as one step of their own
  (`ipc_reply_dangling_caller_locked_step`: `S`'s caller `X` is present and
  `DANGLING`; the cpu, `InStep`, `S`, and `X` become write-locked by
  `cpu_id`), so the trace has one or two steps.
- In K, `X` holds only its page and its `callee` (a `DANGLING` thread has no
  caller, descriptor, or quota, `Thread::inv`). The section locks `X` (998),
  its page (1000), shard `cpu_id` of the owner's 4K allocator cache (10012;
  the pool, 10015, only to drain a full cache), and the owner's 4K quota
  (20002), and frees `X` (`free_dead_caller`).

Locks: `cpu`, then the current thread, then `E(i)`, then the peer (the head
or the recorded caller; a WAITING_REPLY caller is locked under its callee's
thread lock; `reply_and_receive` locks the recorded caller before `E(i)`,
and takes `E(i)` only for a live caller or a rejection), then `pcid_needflush` for a handoff to another process (a
handoff within the cpu's current process takes no needflush lock and flushes
nothing). `reply` takes no endpoint lock: `cpu`, the current thread, the
recorded caller, then shard `cpu_id` of the caller's scheduler. No process
lock.

## 11b. set_pager — one step

Status: conforms (focused runs #41092, #41094, #41096; workspace #41098, monolith #41099, all 0 errors).

- Arguments: `pager_endpoint`, a descriptor slot or none (syscall 64; the trap
  layer passes `NO_PAGER` as none and rejects any other value that is
  not a valid descriptor index). The slot need not hold an endpoint.
- U locks acquired and released in the step: `cpu`, thread `cpu.current_thrd`.
  No endpoint, process, or container lock.
- Every new thread starts without a pager endpoint (`pager_edp_idx` is
  None); only the thread itself names its own.

**Step**

- Pre (`set_pager_step_pre`): `cpu_runs_live_thread_at_entry`, and
  the CPU and the running thread unlocked.
- Effect (`set_pager_step`): the running thread's
  `pager_edp_idx` becomes `pager_endpoint`; nothing else changes.
  Naming the slot the thread already names records no step
  (`set_pager_syscall_trace`).

Stutters (`set_pager_syscall_result`): CpuIdle (cpu not Running or killed), ThreadKilled.

## 11c. page fault — the call of a faulting thread

Status: conforms (focused runs #41111–#41114, #41116–#41118; workspace #41115, #41119, #41130; monolith #41129, all 0 errors;
dom0's page-fault cases pass under KVM at SMP 4, SMP 16 and without the timer).

A page fault in ring 3 is forwarded by the trap layer to `syscall_page_fault`
(trap-layer entry, no syscall number) with the CPU's error code, the fault
address (CR2) and the faulting instruction, three untrusted values. It is a
`call` of the running thread `T` on its pager endpoint slot
`i = T.pager_edp_idx` (§11b) with the payload
`PageFault { error_code, addr, rip }` in the state
`CALLING { in_interrupt: true }`; the pager receives the three values as
`SuccessThreeUsize` (rax, rdx, rsi), by handoff or when its `receive_call`
accepts the queued call.

- Entry (`page_fault_entry_result`): CpuIdle (cpu not Running or killed),
  ThreadKilled, NoPager when `T.pager_edp_idx` is None, then
  `ipc_entry_result` of a blocking call on slot `i` (InvalidEndpoint, block,
  PeerKilled). A rejection stutters.
- Steps (`page_fault_syscall_trace`): the steps of `call` on slot `i`
  (`ipc_call_syscall_trace` with `in_interrupt` true): Block, the rendezvous
  error against a plain receiver or another container's receive-call waiter
  (TypeMismatch, CallAcrossContainers), or IpcCallHandoff, which leaves `T`
  `WAITING_REPLY { in_interrupt: true }`. No new step spec.
- Delivery to `T`: a reply delivers ResumeUnchanged for `Empty` and EndThread
  for `Usize` (`ipc_reply_result`, §11a); the exit or kill of the pager while
  it serves the call delivers EndThread (`callee_exited_result`, §17, §18).
  The trap layer writes nothing into `T`'s frame for ResumeUnchanged, so `T`
  re-executes the faulting instruction, and ends `T` with one
  `thread_exit` call for EndThread.
- Trap-layer handling of the results: CpuIdle runs the idle loop;
  SuccessThreeUsize is written into the pager's frame; ThreadKilled returns
  to ring 3 with the frame unchanged, where `T` faults again until the
  killer's running-to-idle IPI takes the CPU; NoPager, InvalidEndpoint,
  TypeMismatch, CallAcrossContainers, and PeerKilled end `T` as an unhandled
  page fault, with one `thread_exit` call: `T` returns to ring 3 only when
  that call returns ErrorThreadKilled, and otherwise the CPU runs
  `run_idle`. The page-fault gate
  keeps interrupts off until the frame is in `T`'s slot and `rsp` is on the
  kernel stack (the trap entry), so no running-to-idle IPI is taken before the
  trap entry.

Locks: those of `call`: `cpu`, the current thread, `E(i)`, the queue head,
then the head's scheduler shard (rendezvous error) or `pcid_needflush`
(handoff to another process).

## 11d. share_caller_4k — enter (or hold, enter), directory/downgrade/leaf steps, exit (or hold, release)

Status: conforms (focused runs #41394–#41406, #41465, #41467, #41479; ipc package runs #41407, #41464; monolith runs #41413, #41477, all 0 errors; dom0's `test_pager` passes under KVM at SMP 4 and SMP 16).

A pager thread `T` shares 4K pages of its own process into the process of
its recorded caller `F`, a thread of another process of its container
blocked by the page-fault entry (§11c), which stays blocked until `T`
replies.

- Arguments: `source_va`, `target_va`, `range` (syscall 65);
  `S = spec_va_range_4k(source_va, range)` in `T`'s process,
  `R = spec_va_range_4k(target_va, range)` in `F`'s process.
- Entry (`page_fault_caller_entry_result`, shared with §11e and §11f),
  decided under `cpu`, `T` and `F` in this order: CpuIdle (cpu not Running
  or killed), ThreadKilled, ErrorNoPageFaultCaller (`T.caller` is None),
  ErrorIpcPeerKilled (`F` marked by a killer), ErrorIpcCallerKilled (`F`
  DANGLING; nothing is reclaimed), ErrorNoPageFaultCaller (`F` not
  `WAITING_REPLY { in_interrupt: true }`), ErrorIpcSameProcess. Malformed
  arguments (`ipc_pages_args_invalid` of either range) give Error first. A
  rejection at entry records no step.
- Table checks (`share_caller_4k_check_result`), under both page tables in
  this order: ErrorIpcRangeNotUser, ErrorIpcSourceUnmapped (a source page is
  not a present 4K leaf), ErrorIpcPageOwnerMismatch (a source page maps
  device memory), ErrorVaInUse (a target page has a 4K, 2M or 1G leaf).
- U locks: `cpu`, `T` and `F` are write-locked once and kept from the first
  section to exit or release, across the read-miss → fill retry; `T`'s page
  table is read-locked; `F`'s is read-locked to read, or write-locked to fill
  and then downgraded. Non-U: the existing 2M windows of both ranges, and in
  directory steps the allocator of the container and the new pages.
- Progress: `Share4k { source_range: S, target_range: R, shared, directory,
  origin: ShareCaller4k }` on `T` from enter to exit.
- Quota: `F` pays the missing page-table pages of its own table, one 4K
  quota per page installed. Its quota is checked only on the fill attempt,
  and only when that attempt still finds a page-table page missing: then
  `F.quota_4k >= 3 * range` or ErrorNoQuota. A share whose target pages all
  have their L3, L2 and L1 pages succeeds with zero quota, on either attempt.
  The shared data page keeps its owner; its reference count grows by one.

**Read attempt** (no step before it): with both tables read-held, a failed
table check stutters with that result. When every target page has its L3,
L2 and L1 pages and the checks pass: **Enter** (`share_caller_4k_enter_step`,
phase Read), one leaf step per page (`share_4k_middle_step`, §8), **Exit**
(`share_caller_4k_exit_step`), which clears the progress and unlocks `cpu`,
`T`, `F` and the windows and drops this cpu's read holds on both tables.
When a target page lacks a page-table page, both tables and the windows are
released and **Hold** (`share_caller_4k_hold_step`) records the write locks
on `cpu`, `T` and `F`.

**Fill attempt** (after Hold), `F`'s table write-locked: the table checks,
then a second scan, then, only if a page-table page is still missing, the
quota check. A rejection records **Release** (`share_caller_4k_release_step`;
its pre states that `F` is a thread other than `T`, still
`WAITING_REPLY { in_interrupt: true }` with no progress),
which unlocks `cpu`, `T` and `F`; the result is the fill-phase
`share_caller_4k_syscall_result` of the state after Hold. Otherwise
**Enter** (phase Fill; its pre states that `F` records no progress), the directory steps when a page-table page was
missing (none when the second scan found every page present),
**Downgrade** (`share_caller_4k_downgrade_step`), one leaf step per page,
and **Exit**. A first step after entering that installs a page-table page
shows that `F` had three 4K quota per page when the fill attempt started.

Traces: `share_caller_4k_syscall_trace` (success, phase Read or Fill) and
`share_caller_4k_syscall_failure_trace` (Hold, Release). U decides the fill
attempt's outcome except when every target 2M window exists and `F` is short
of quota: L1 pages are not in U.

## 11e. unmap_caller_4k — enter, leaf/flush/flushed/refund steps, exit

Status: conforms (ipc package run #41464; monolith run #41413, all 0 errors; dom0's `test_pager` passes under KVM at SMP 4 and SMP 16).

- Arguments: `va`, `range` (syscall 66); `R = spec_va_range_4k(va, range)`
  in the process of `T`'s recorded caller `F`.
- Result (`unmap_caller_4k_syscall_result`), decided at entry in one
  attempt: Error for malformed arguments (unmap_4k's clause), the
  rejections of `page_fault_caller_entry_result` (§11d), then Error when
  `R` lies below the user bound or has a page with no 4K leaf in `F`'s table
  (unmapped, or covered by a 2M or 1G leaf) or mapping device memory; the
  range is refused as a whole. A rejection records no step.
- U locks retained from enter to exit: `cpu`, `T` and `F` write-locked,
  `F`'s page table read-locked. Non-U: the existing 2M windows of `R`, the
  cpu set of the container (read, during the flush steps), the PCID
  needflush entries, the page locks and the allocator quota for reclaim and
  refund.
- Progress: `UnmapCaller4k { range: R, unmapped, flushed }` on `T`.
- Quota: the quota of each freed page comes back to `T`, the unmapping
  thread, up to 4096, else to the container chain (`unmap_4k_refund_step`).
  A page that another mapping still references is not freed.

**Steps** (`unmap_caller_4k_syscall_trace`): **Enter**
(`unmap_caller_4k_enter_step`), one leaf step per page
(`unmap_caller_4k_leaf_step`), at most one TLB flush step per cpu for the
PCID of `F`'s process, or per-address flushes for a short range
(`caller_process_tlb_flush_step`, `caller_process_tlb_va_flush_step`; each
read-holds `CS(C)` and requires it not write-locked), the
flushed step, the refund steps, and **Exit** (`unmap_caller_4k_exit_step`),
which clears the progress, unlocks `cpu`, `T`, `F` and the windows and drops
this cpu's read hold on `F`'s table. `F` stays blocked until `T` replies.

## 11f. caller_pcid — no step

Status: conforms (focused runs #41363–#41365, #41368; ipc package runs #41366, #41464; monolith run #41413, all 0 errors; dom0's `test_pager` passes under KVM at SMP 4 and SMP 16).

- Arguments: none (syscall 67).
- U locks acquired and released within the syscall: `cpu`, thread
  `cpu.current_thrd`, and its recorded caller. No process lock: the PCID
  is read from the caller's process's read-only data.
- Result (`caller_pcid_syscall_result`): the rejections of
  `page_fault_caller_entry_result` (§11d), else `SuccessUsize { value: pcid }`,
  the PCID of the caller's process.
- No step: the user view is unchanged.
- The PCID names one live process of the container, except that a child
  created by `new_process_share_pcid` (§9) has its creator's PCID, so such
  processes share it; a process created after the caller's process ends may
  get it again. A pager that keys records by it must not bind secret content
  to it, and must not serve a process and a child that shares its PCID
  (their records would merge).

## 12. IPC endpoint — transit, finish

Status: conforms (workspace run #27613, monolith run #27612).

- Arguments: `endpoint_index` (the channel), `payload_index`, the direction.
- U locks: transit acquires `cpu`, `T`, `peer` (retained) and the channel
  (released inside the step). Finish acquires and releases the payload
  endpoint. Non-U: the wake shard (§11) of the peer's scheduler.
- Progress: `IpcEndpoint { peer, caller_sends, payload_edp_idx }`. The sender is
  `T` when `caller_sends`, otherwise `peer`; the receiver is the other one. The
  source index is `payload_edp_idx` on the caller's side and the peer's
  `ipc_payload.edp_idx` on the peer's side; the target index is the
  other one. The payload endpoint is the sender's descriptor at the source
  index.
- Transit state: from transit to finish `peer` is `IPC_TRANSIT { partner: T,
  wait }`, where `wait` is `Send` when `peer` was SENDING and `Receive`
  otherwise. `thread_ipc_transit_wf` (in `thread_objects_wf`) states for every
  thread `d` in `IPC_TRANSIT { partner: t, .. }`: `d` is write-held and not
  marked for kill, `t` is present and RUNNING, and `progress_peer_of(t.prog) ==
  Some(d)`. The pages rendezvous (§13) uses the same state; the single-step
  rendezvous paths (§11, §11a) never enter it.

**Transit**

- Pre: the direction is SENDING or RECEIVING (not CALLING); the §11
  rendezvous pre for the channel; `edp_idx_valid(payload_index)`; the peer
  waits in the opposite direction with an Endpoint payload, whose
  `endpoint_index` satisfies `edp_idx_valid` when `T` receives; the source
  descriptor is present and the target descriptor is empty.
- Effect: write-locks `cpu`, `T`, `peer`; dequeues `peer` into
  `IPC_TRANSIT { partner: T, wait }` with no blocking endpoint; records
  `IpcEndpoint`.

**Finish**

- Pre: `prog is IpcEndpoint`; `W` for `cpu`, `T`, `peer`; `peer` is
  `IPC_TRANSIT` with partner `T`; the payload endpoint is present and
  `Unlocked`.
- Result (`ipc_endpoint_finish_result`): Success when the payload endpoint's
  container is the receiver's container or in its `uppertree_seq`, otherwise
  EndpointOwnerMismatch. The syscall returns this result.
- Effect: on Success the receiver's descriptor at the target index becomes the
  payload endpoint and the endpoint gains that owner. `peer` leaves transit: it
  is scheduled with the result and an Empty payload and joins the wake shard
  (§11) of its container's scheduler. The
  step unlocks `cpu`, `T`, `peer`, and the payload endpoint and clears
  `prog`.

Single rendezvous error steps (§11): EndpointSourceInvalid,
EndpointTargetInUse, TypeMismatch.

## 13. IPC pages — enter, lock tables, check, share steps, unlock tables, finish

Status: conforms (workspace run #27816).

- Arguments: `endpoint_index` (the channel), `va`, `range`; the entry
  point fixes the direction. `R = VaRange4k { start: va, len: range }` is the
  caller's payload. The K-internal `flushed_default_pcid` serves only
  the §11 block step. Lock tables, check, and finish also take
  `endpoint_index`; the other later steps take only `cpu_id`.
- U locks: enter write-locks `cpu`, `T`, `peer`, and the channel
  `E(endpoint_index)`. Lock tables write-locks both processes' page tables; a
  failed check or unlock tables releases them; finish releases the rest.
  Non-U: the peer's scheduler, and the receiver container's allocator and the
  new directory pages in directory steps.
- Progress: `IpcPages { source_range, target_range, peer, locked: false,
  released: None }` from enter to lock tables, and `locked: true` from lock
  tables to check; after a passed check `Share4k { source_range,
  target_range, shared, origin: IpcPages { peer } }`; then `IpcPages { ..,
  locked: false, released: Some(result) }` from a failed check or unlock
  tables to finish. `locked` is the holder credential for both tables: U lock
  modes carry no owner, so another cpu's locked tables never satisfy this
  caller's check pre.
  `source_range` is the sender's range, `target_range` the receiver's, and
  `len = source_range.len`.
- Derivation: `peer` is recorded in `prog` and is `IPC_TRANSIT { partner: T,
  wait }` (§12) from enter to finish; the channel is `T`'s descriptor at
  `endpoint_index`; the caller sends exactly when `wait` is `Receive`
  (`ipc_pages_sender`, `ipc_pages_receiver`, `share_4k_objects`); the source and
  target processes are the sender's and receiver's `owning_prc`. These hold
  until finish because `peer` stays write-locked in transit and `T` stays
  write-locked.
- `ipc_pages_held(u, cpu_id, endpoint_index)`: `prog is IpcPages`; `cpu`,
  `cpu.current_prc`, `T`, `peer`, and the channel are present and `W`, the
  channel `WriteLocked { writer: cpu_id }`; `peer` is `IPC_TRANSIT` with
  partner `T`; `edp_idx_valid(endpoint_index)`.
- `ipc_pages_tables_in(u, cpu_id, s)`: the source and target processes differ,
  are present with page tables, and both tables have lock mode `s`.
- Page-table view: `PageTableU` shows only present leaves.
  `pagetable_hidden_leaves_only_when_wlocked` (in `pagetable_objects_wf`) makes
  every table with a non-present leaf write-locked, so a table that is not
  write-locked satisfies `leaves_present` and its U view equals its full 4K,
  2M, and 1G mapping. Lock tables keeps `leaves_present`, so the check reads
  the mappings the implementation checks.

**Enter** (`ipc_pages_enter_step_pre`, `ipc_pages_enter_step`)

- Pre: `R.wf()`, `R.len > 0`; the §11 rendezvous pre for payload
  `Pages { R }` with `peer = E(endpoint_index).queue[0]`;
  `ipc_rendezvous_result` is Success: `peer` waits in the opposite direction
  with a Pages payload of the same length, and the sender's and receiver's
  processes differ.
- Effect: write-locks `cpu`, `T`, `peer`, and the channel; dequeues `peer` from
  the channel into `IPC_TRANSIT { partner: T, wait }` with no blocking
  endpoint;
  `prog = IpcPages { source_range, target_range, peer, locked: false, result: None }`, where
  the caller's `R` is the source range when it sends and the target range
  otherwise, and `peer.ipc_payload`'s range is the other.

**Lock tables** (`ipc_pages_lock_tables_step_pre`, `ipc_pages_lock_tables_step`)

- Pre: `ipc_pages_held`, `!locked`, `result is None`,
  `ipc_pages_tables_in(Unlocked)`; to read with both ranges user ranges, every
  2M window of the target range exists
  (`pagetable_range_windows_exist`).
- Effect: both page tables become WriteLocked and `prog.locked` becomes true.

**Check** (`ipc_pages_check_step_pre`, `ipc_pages_check_step`)

- Pre: `ipc_pages_held`, `locked`, `result is None`,
  `ipc_pages_tables_in(WriteLocked)`.
- Result (`ipc_pages_check_result`, from `old_u` in the implementation's
  order): Error unless `UserVa` for both the source and the target range;
  SourceUnmapped unless every source page is in the source table's
  `mapping_4k`; NoQuota when the receiver's `quota_4k < 3 * len`; VaInUse
  unless the target is free (`ipc_pages_target_free`: no 4K leaf from
  its first to its last page and no 1G, 2M, or 4K leaf covering one of its
  pages); PageOwnerMismatch unless every source page is a RAM leaf whose owner
  is the receiver's container or in its `uppertree_seq`; otherwise Success.
- Effect: on Success, `prog = Share4k { source_range, target_range, 0,
  IpcPages { peer } }` and nothing else changes. Otherwise both tables become
  Unlocked and `prog = IpcPages { .., locked: false, result: Some(result) }`. The
  implementation's per-page owner-check boundaries change no U state and
  stutter.

**Share steps**: §8 with origin IpcPages, `len` to `4 * len` of them. The
downgrade step (`ipc_pages_downgrade_step_pre`) also states that every 2M
window of the target range exists.

**Unlock tables** (`ipc_pages_unlock_tables_step_pre`, `ipc_pages_unlock_tables_step`)

- Pre (success only): `share_4k_locked` (which for origin IpcPages also
  requires `peer` present, `W`, and `IPC_TRANSIT` with partner `T`), origin
  IpcPages, `shared == len`;
  the source and target processes named by `share_4k_objects` differ, are
  present with page tables, and both tables are `W`.
- Effect: both tables become Unlocked;
  `prog = IpcPages { source_range, target_range, peer, locked: false, result: Some(Success) }`.

**Finish** (`ipc_pages_exit_step_pre`, `ipc_pages_exit_step`)

- Pre: `ipc_pages_held`, `!locked`, `result is Some`, and `peer`'s container
  is present.
- Effect: `peer` leaves transit and becomes SCHEDULED with no blocking
  endpoint, an Empty payload, and the recorded result as `pending_ret`; it joins
  the wake shard (§11) of its container's scheduler. The step unlocks `cpu`,
  `T`, `peer`, and the channel and clears `prog`. The syscall returns the same
  result.

Trace (`ipc_pages_syscall_trace`): CpuIdle is the §11 block step; SameProcess
and TypeMismatch (including unequal lengths) are one §11 rendezvous error step.
Both also state `R.wf()` and `R.len > 0`, the argument checks made before the
step.
After a passed rendezvous, success is enter, lock tables, check, share steps,
unlock tables, finish (`len + 5 <= steps <= 4 * len + 5`); a failed check is
enter, lock tables, check, finish (4 steps), and the syscall returns the check
result. Every step changes a non-lock field (`prog`, or the receiver's
`quota_4k` in a directory step), so the nonlock view has `len + 5` to
`4 * len + 5` steps on success and 4 on a failed check.

Stutters: argument errors (Error before any step), CpuIdle (cpu not Running or killed), ThreadKilled,
InvalidEndpoint, and PeerKilled.

Noninterference (§12, §13): `inflight_iso` (`noninterference/src/isolation.rs`)
is keyed on the peer's state: a thread in `IPC_TRANSIT` whose live partner
belongs to one domain lies outside the other domain. The user fact
`kernel_u_ipc_transit_wf` (`noninterference/u_facts/src/ownership.rs`), proved
from `thread_ipc_transit_wf` by `kernel_wf_implies_u_ownership_wf`, gives every
transit thread a live RUNNING partner whose progress names it, so the reclaim
and exit steps need no assumption. The endpoint finish pre and
`share_4k_locked` (share, downgrade, and unlock-tables steps) state that the
recorded peer is `IPC_TRANSIT` with partner `T`, and `ipc_pages_held` states
`edp_idx_valid(endpoint_index)`; the proof assumes nothing beyond the step
specifications.

## 13a. Device (IO) pages and BAR mapping

Status: implemented and verified (crate `veriflat_syscall_pci_bar`);
noninterference labels `MapPciBar4k*` and `MapPciBar2m*` (branch `proofs`). No
review against §2 and no verification run number is recorded here.

Model (`src/define/pci_bar.rs`, `src/kernel/memory_management/io_mappings_spec.rs`,
`src/pagetable_concurrent/pci_function_array.rs`):

- The kernel holds a sealed, read-only BAR table (`KernelK.pci_bars`, a
  `PciBarTable` of at most `PCI_BAR_TABLE_CAPACITY` = 1024 `PciBarEntry`s in
  the boot glue's static; `KernelU.pci_bars`), each entry a `(B/D/F, BAR index
  0..5)` and the exact byte range of one memory BAR. It is read without a lock.
  The boot glue fills it once, from the loader's BAR slots in the loader's
  order, so slot `i` of `NR_PCI_BAR` (trap layer, syscall 56) is table index
  `i`; no syscall changes it. Its entries are pairwise byte-disjoint, and BARs
  whose 4K envelopes share a page belong to the same PCI function
  (`pci_bar_table_wf`). A BAR page is a 4K page in the outward-rounded 4K
  envelope of some entry (`pci_bar_page`, through `pci_bar_entry_of_page`).
- BAR pages have no page-array bookkeeping: a page-array page in an envelope is
  `Unavailable` for good (`pci_bar_pages_unavailable_wf`), and an IO mapping has
  no owner, reference count, reverse map, or quota.
- An IO leaf is a page-table leaf with the IO bit (bit 53,
  `PAGE_ENTRY_IO_MASK`): present, writable, execute-disabled, and uncached (PCD
  and PWT). Only 4K and 2M CPU leaves can be IO leaves: IOMMU tables map RAM
  pages only, and every 1G leaf is a RAM leaf.
- Each process's page table keeps, per owned PCI function (array entry, at most
  8), the count of its BAR mappings (one per 4K or 2M IO leaf) and the ghost
  set of those mappings `(va, SZ4k | SZ2m)`; `PageTableU.pci_functions` shows
  the counts.
  `pagetable_pci_mappings_wf`: every recorded mapping has a held IO leaf of
  that table whose target belongs to the function (a 2M one to a whole 2M chunk
  of one BAR, `pci_bar_2m_page_of`); every present 4K or 2M IO leaf is recorded
  under its function, which the process owns; every held IO leaf targets BAR
  pages; and the array holds the function of every held IO leaf, hidden ones
  included, unless its L3 path no longer resolves and the table lists no cpu
  stale (a killed or exiting table after its flush). That a present leaf's
  function exists and is in the array follows from the last two
  (`pagetable_pci_mappings_wf_present_{4k,2m}_at`). So a process maps BAR
  pages only of functions it owns, and a cpu that still caches a hidden IO leaf
  reaches only a function the leaf's process owns.
- Boot maps no IO leaf: the loader reports the BAR slots and maps none of them,
  and `finish_init_from_boot` accepts RAM leaves only (`boot_dom0_manifest_wf`
  requires `!entry.is_io`; the glue's `walk_dom0` panics on an IO bit or PWT/PCD
  in dom0's boot page table). Every function starts unowned (§4e); dom0 claims a
  function and maps its BARs with the syscalls below.

New syscalls (crate `veriflat_syscall_pci_bar`), one page per call, the big
lock of the caller's page table in WRITE mode, the CPU and the thread
write-held (the mmap pattern). The trap layer passes every argument through;
every bad value is a verified result.

- `syscall_map_pci_bar_4k(slot, page_index, va)` (syscall 58): results in check
  order Error (`!spec_va_4k_valid(va)`), CpuIdle, ThreadKilled,
  `ErrorPciBarSlotInvalid` (`slot` past the table, or `page_index` past the
  BAR's 4K envelope: `spec_page_4k`), `ErrorPciOwnerMismatch` (the caller's
  process does not own the slot's function), `ErrorVaInUse` (a 1G, 2M, or 4K
  leaf covers `va`), `ErrorNoQuota` (the thread has less than mmap's four 4K
  quota), then Success. Steps (`syscall_pci_bar_spec.rs`): enter (CPU, thread,
  page table, and the window of `va` when it exists write-locked; progress
  `MapPciBar4k { va, directory: None }`), one directory step per missing L4, L3,
  and L2 entry (charged to the thread like `mmap_4k`, `map_pci_bar_4k_directory_step`),
  and exit, which maps `va` to the IO leaf `map_pci_bar_io_entry(page, owning
  container)`, raises the function's count by one, clears the progress, and
  unlocks everything.
- `syscall_map_pci_bar_2m(slot, index, va)` (syscall 59): the same with a
  2M-aligned `va`, the `index`-th 2M chunk lying wholly in the BAR
  (`spec_page_2m`; a BAR without one gives `ErrorPciBarSlotInvalid`), the 2M
  window of `va` free of every leaf (`ErrorVaInUse`), and two 4K quota. An empty
  L1 page under the slot is hidden, flushed, and reclaimed as `mmap_2m` does
  (progress `MapPciBar2m { va, directory, flushed }`).
- `syscall_unmap_pci_bar_4k(va)` (syscall 60): Error, CpuIdle, ThreadKilled,
  `ErrorPciBarNotMapped` (`va` has no present 4K IO leaf in the caller's table:
  a RAM page included), then Success. Steps: hide (enter with the locks, `va`
  leaves `mapping_4k`, progress `UnmapPciBar4k { va, flushed: false }`), at most
  one TLB flush step per CPU, the flushed step, and exit, which removes the
  leaf and lowers its function's count by one.
- `syscall_unmap_pci_bar_2m(va)` (syscall 61): the same for a 2M IO leaf
  (progress `UnmapPciBar2m`).

IO-page rules in the other syscalls:

- No sharing: `share_4k` (§8), used by `send_pages`/`receive_pages` (§13),
  `new_process*` (§9), and `new_container*` (§10), copies RAM leaves only.
  `new_process*` and `new_container*` fail their source check (Error) when a
  source page is an IO leaf; a pages rendezvous fails its owner check
  (PageOwnerMismatch).
- No IOMMU mapping: `iommu_map_4k` (§7a) fails with IommuVaNotMapped when a
  source page is an IO leaf.
- Generic unmap refuses: `unmap_4k` (§7) and `unmap_2m` (§7d) fail as a whole
  with Error, changing nothing, when a page of the range holds an IO leaf
  (`unmap_4k_enter_step_pre` / `unmap_2m_enter_step_pre` and the leaf step
  preconditions require RAM leaves). Only `unmap_pci_bar_4k/2m` remove an IO
  leaf.
- No sending while mapped: `send_pci`/`receive_pci` (§11) fail with
  `ErrorIpcPciBarMapped` on both sides when the sender's count of the function
  is not 0.
- Kill and exit: `kill_process` (§18), `kill_container` (§19), and the
  `thread_exit` of a process's last thread (§17) hide every user root entry,
  flush, then release every PCI function (the unown step requires the page
  table to have no user 4K, 2M, or 1G mapping and no window lock, and the flush
  to be recorded), and reclaim the hidden leaves: an IO leaf like a RAM leaf,
  with no page-array bookkeeping, no refund, and no count update (the array is
  already empty). The function is unowned afterwards and can be claimed again.

Threat model. Holding a mapping of a device's registers is control of that
device. A process maps only BARs of functions it owns, and a function cannot
leave its owner while any of its BAR pages is mapped; when its owner dies, its
mappings are gone before the function becomes unowned. Small BARs of one
function that share a 4K page are mapped together.

## 14. Syscall entry list

There are 66 public syscall entry functions including the page-fault
trap adapter, each with one named behavior postcondition. The other 65
functions serve 68 numbered ABI calls: `call`, `reply_and_receive`, and `reply`
each share an implementation between their Empty and Usize ABI forms.
Syscall 74 is the independent shared-PCID entry; syscalls 75-80 return quota. Seven additional dispatcher
arms are debug or PCI-query glue and are outside this verified syscall count.

Creation flags (2026-12-20): the eight thread-creating syscalls (`new_thread`,
`new_thread_with_endpoint`, `new_process`, `new_process_share_pcid`,
`new_process_with_endpoint`, `new_process_with_iommu_and_endpoint`,
`new_container`, `new_container_with_endpoint`) read `r15`: bit 0 is `uses_fp`,
the new thread uses floating point (x87, SSE, AVX, and AVX-512 where the machine
has it), and every other bit must be 0, else the dispatcher returns
`ERR_INVALID_ARGUMENT` before any kernel step. The verified entry takes `uses_fp`
as its last argument; the flag is fixed for the thread's life, and a new FP
thread starts from `fp_init_state()` (the creator's extended registers are not
copied). The boot root thread (dom0) does not use floating point. No other
syscall reads `r15`.

| Entry point | Section |
|---|---|
| `syscall_alloc_quota_4k`, `syscall_alloc_quota_2m`, `syscall_alloc_quota_1g` | §3 |
| `syscall_alloc_thread_quota_4k`, `syscall_alloc_thread_quota_2m`, `syscall_alloc_thread_quota_1g` | §3a |
| `syscall_return_quota_4k`, `syscall_return_quota_2m`, `syscall_return_quota_1g` (syscalls 75, 76, 77) | §3b |
| `syscall_return_thread_quota_4k`, `syscall_return_thread_quota_2m`, `syscall_return_thread_quota_1g` (syscalls 78, 79, 80) | §3c |
| `syscall_schedule` | §4 |
| `syscall_cpu_offline_request`, `syscall_cpu_online`, `syscall_cpu_offline_request_child`, `syscall_cpu_online_child` | §4a |
| `cpu_offline_check` (trap-layer entry, before every `syscall_schedule`) | §4b |
| `cpu_online_resume` (trap-layer loop entry of an Off cpu, `wait_until_online`) | §4b |
| `rebalance_pull` (trap-layer entry of an Idle cpu after `syscall_schedule` returns Idle) | §4c |
| `rebalance_orphan_pull` (trap-layer entry of a non-Off cpu: every 16th user-mode tick, and in the idle loop after `rebalance_pull` returns Nothing) | §4c |
| `syscall_new_thread`, `syscall_new_thread_with_endpoint` | §5 |
| `syscall_new_endpoint` | §5a |
| `syscall_mmap_4k` | §6 |
| `syscall_unmap_4k` | §7 |
| `syscall_mmap_2m` (syscall 47) | §7e |
| `syscall_unmap_2m` (syscall 48) | §7d |
| `syscall_mmap_1g`, `syscall_unmap_1g` | §7c |
| `syscall_iommu_map_4k` | §7a |
| `syscall_iommu_unmap_4k` | §7b |
| `syscall_new_process`, `syscall_new_process_with_endpoint`, `syscall_new_process_with_iommu_and_endpoint` | §9 |
| `syscall_new_process_share_pcid` (syscall 74, `NR_NEW_PROCESS_SHARE_PCID`) | §9 |
| `syscall_new_container`, `syscall_new_container_with_endpoint` | §10 |
| `syscall_send_empty`, `syscall_receive_empty`, `syscall_send_empty_no_block`, `syscall_receive_empty_no_block`, `syscall_send_cpu`, `syscall_receive_cpu` | §11 |
| `syscall_send_endpoint`, `syscall_receive_endpoint` | §11, §12 |
| `syscall_send_pages`, `syscall_receive_pages` | §11, §13 |
| `syscall_send_pci`, `syscall_receive_pci` | §11 |
| `syscall_call` (`call`, `call_usize`), `syscall_receive_call`, `syscall_reply_and_receive` (`reply_and_receive`, `reply_and_receive_usize`), `syscall_reply` (`reply`, `reply_usize`; syscalls 62, 63) | §11a |
| `syscall_set_pager` (syscall 64) | §11b |
| `syscall_page_fault` (trap-layer entry of a page fault in ring 3) | §11c |
| `syscall_share_caller_4k` (syscall 65) | §11d |
| `syscall_unmap_caller_4k` (syscall 66) | §11e |
| `syscall_caller_pcid` (syscall 67) | §11f |
| `syscall_pci_attach_dma` | §4d |
| `syscall_pci_claim` (syscall 57) | §4e |
| `syscall_map_pci_bar_4k` (syscall 58), `syscall_map_pci_bar_2m` (59), `syscall_unmap_pci_bar_4k` (60), `syscall_unmap_pci_bar_2m` (61) | §13a |
| `syscall_thread_exit` | §17 |
| `syscall_kill_process` | §18 |
| `syscall_kill_container` | §19 |
| `syscall_merge_2m` (syscall 53) | §20 |
| `syscall_split_2m` (syscall 54) | §21 |

## 15. Approved representation changes

These changes were approved on 2026-09-29 and are all applied.

| Variant | Current | Approved | Needed by |
|---|---|---|---|
| `NewThread` | applied | `{ regs, edp_idx: Option<EndpointIdx> }` | new_thread finish (R1, R4) |
| `NewEndpoint` | applied | `{ edp_idx: EndpointIdx }` (added 2026-10-10 with new_endpoint) | new_endpoint finish |
| `NewProcess` | applied | `NewProcess(NewProcessProgress { range, regs, edp_idx, with_iommu, child: Option })` | publish, finish |
| `NewContainer` | applied | `NewContainer(NewContainerProgress { range, funding, prc_quota, transfer_cpu_id, regs, edp_idx: Option<EndpointIdx>, child_ctn: Option })` (`edp_idx` added with new_container_with_endpoint) | publish, finish |
| `Share4k` | applied | adds `origin: NewProcess(NewProcessProgress) \| NewContainer(NewContainerProgress) \| IpcPages { peer }` | share steps, finish, IPC pages unlock tables |
| `IpcEndpoint` | applied | `{ peer, caller_sends, payload_edp_idx }` | finish |
| `IpcPages` | applied | `{ source_range, target_range, peer, locked: bool, result: Option<RetValueType> }` (`locked` approved 2026-09-30) | lock tables, check, unlock tables, finish |
| `ThreadExit` | applied | `{ next: EndpointIdx }` (added 2026-10-12 with thread_exit) | thread_exit drop steps, finish (§17) |
| `IommuMap4k` | applied | `{ va_range, iova_range, mapped, directory: Map4kDirectory }` (added with iommu_map_4k) | iommu_map_4k directory, leaf, exit steps (§7a) |
| `IommuUnmap4k` | applied | `{ iova_range, unmapped, flushed: bool }` (added with iommu_unmap_4k) | iommu_unmap_4k leaf, flush, refund, exit steps (§7b) |

`ContainerU.cpu_set_lock` (approved 2026-09-30) projects the container's
CPU-set lock mode; new_container (§10) and IPC Cpu (§11) state it.

`ContainerU.pcid_allc_lock` is gone: the PCID allocator and its counter
cells are step-internal locks outside U (§2 R5). `ContainerU.free_pcids` is the
allocator's free stack (`Seq<Pcid>`): new_process's enter pops its last
element, and a PCID is pushed back when its last live holder ends (§17, §18).

`ThreadState::ZOMBIE` (2026-11-28) is the state of a thread whose exit was
refused while a killer reclaims its process, or its container for the
container's root process. thread_exit's zombie step (§17) produces it, and
kill_process's zombie victim step (§18), also run by kill_container (§19),
makes it `KILLED`. A zombie keeps the default lock major (10000).

`ContainerU.cpu_offline_requests: Seq<bool>` (approved 2026-10-03 with the cpu
hotplug plan) projects the container's per-cpu offline request table
(`cpu_offline_requests_of(cpu_offline_mp[cpu_offline_flags_ptr(c)])`); the
table lives in the second 4K of the container's 2M page, its cells are locked
per cpu (major 104) and are not U-visible. new_container publishes it all-false
(§10); cpu_offline_request and cpu_offline_request_child set one bit (§4a);
cpu_offline_check clears it when the cpu goes Off (§4b).

Kernel representation changes for cpu hotplug (approved 2026-10-03, applied):
`KernelK.cpu_offline_mp: UnLockedMap<RwLockCpuOfflineFlagsPtr, CpuOfflineFlags>`
holds every container's table at `cpu_offline_flags_ptr(c) = c + 4096`, with
`cpu_offline_flags_wf` (cells aligned, `Off ⇒ !requested`) and
`container_cpu_offline_flags_wf` (container ↔ table); the cell locks form the
new family `CPU_OFFLINE_FLAG_LOCK_MAJOR = 104` (`KernelObjId::CpuOfflineFlag`,
`LocalContext.cpu_offline_flag_lock_mp`). A cell has the fixed owner
`(Some(c.depth), None)`, so its lock id is `(Some(c.depth), None, 104, minor)`.
Ids compare by container, then process component, then major: the cell's
`None` process component orders it after the same container's process lock
and RUNNING-thread lock (process component `Some(process depth)`) despite its
lower major, while a parent's container lock precedes a child's cell through
the smaller container depth (§4a). Container locks (dynamic acquisition and
killer marking) require that no request cell is held, and an ordinary cell
acquisition requires that no other cell is held. The PCID counter cells and
the PCID allocator are ownerless and follow the quota locks (§2 R5), so a
killer retiring a marked container takes them while holding its cells.

The hardware Off state is `cpu_op` `Off`: written at the step exit that
published Off (§4b) and left by the wake-up IPI; `cpu_op_wf` ties it to the
Off scheduling state. Trusted primitives: `CpuTLB::flush_all_local_pcids`
(external_body; empties every TLB entry of the calling cpu except
`KERNEL_DEFAULT_PCID`), `ipi_wake` (external_body; the wake-up IPI, FFI
`veriflat_send_ipi`, called only through `CpuLockedArray::wake_remote`), `ipi_wake_for_work` (external_body;
the same IPI to a cpu the caller gives work, sent in the Release phase; the vector joins the target's pending vectors
only if the target is present, `cpu_present`),
`CpuLockedArray::wlock_own_cpu_enter_step` (external_body;
takes the own cpu lock unless it is marked, through the lock-layer
`wlock_unless_killed_cli`, which executes `cli` under the lock guard when it
grants; moves the cpu's `KernelCallPerm` into the local context and sets
`cpu_op` to `InStep`), `CpuLockedArray::exit_step_wunlock_own_cpu`
(external_body; sets `cpu_op` to `cpu_op_after_step(state)`, moves the
permission back, and releases through the lock-layer
`wunlock_sti`, which executes `sti` after the release), and the lock-layer
variants `RwLock::wlock_unless_killed_cli` / `RwLock::wunlock_sti` and
`LockedArray::wlock_unless_killed_cli` / `LockedArray::wunlock_sti`
(external_body; contracts identical to `wlock_unless_killed` / `wunlock`; FFI
`veriflat_disable_interrupts`, which only executes `cli`, and `veriflat_enable_interrupts`). No verified code halts:
the trap layer's idle loop and Off wait halt between kernel steps with the trusted `halt_until_interrupt` (`sti; hlt`,
FFI `veriflat_enable_interrupts_and_halt`), right after `cpu_halt_check` answered `Halt` or `cpu_online_resume`
answered `StillOff` (§4b); both leave their step with the interrupt flag clear and the halt decided
(`CpuLockedArray::exit_step_wunlock_own_cpu_for_halt`, which releases without `sti`), so a wake-up IPI sent after
their look stays pending and ends the halt or keeps it from happening. The interrupt hardware of each cpu (pending
vectors, interrupt flag, halted) is in `CpuOpArray` (`CpuInterruptState`), next to each cpu's halt decision
(`halt_decided`); the timer raising its vector, a delivery, the `sti; hlt`, the end of a halt without a modelled
delivery and the boot `sti` are environment events, and [TrustedBase.md](TrustedBase.md) §6.7 lists the hardware
facts, glue duties and platform assumptions they rest on.

Cpu running state and kernel-call permission (Batch 4, 2026-10-28, applied):
`KernelK.cpu_op: Tracked<CpuOpArray>` (`src/cpu/cpu_op.rs`) holds one
`CpuOpState` per cpu: `Off` (halted in `wait_until_online`), `Idle` (the idle
loop), `User` (ring 3), `Trap` (the entry and return path, without the own
cpu lock), and `InStep` (inside a kernel call, holding the own cpu lock). A
cpu's interrupt flag (`interrupt_flag`, its RFLAGS.IF before and after every
kernel step and every environment event) is clear while it is `InStep`; in
user mode and on the trap path it is set; a cpu that decided to halt
(`halt_decided`: set by the step exit without `sti`, cleared by the next step
entry and by the `sti; hlt`) has it clear and is not halted; a halted cpu is
Idle or Off with it set (`cpu_interrupt_state_wf`). Outside a step it is clear
otherwise only on a cpu before its boot `sti` (`kernel_k_interrupts_enabled`).
Only TCB code writes the running state: `KernelK::wlock_own_cpu` (to
`InStep`; the atomic `CpuLockedArray::wlock_own_cpu_enter_step` executes `cli`
when the lock is granted), `KernelK::wunlock_own_cpu` (to
`cpu_op_after_step(state)`: Running to Trap, Idle to Idle, Off to Off; the
atomic `CpuLockedArray::exit_step_wunlock_own_cpu` releases the lock and then
executes `sti`), `ipi_remote_running_to_idle_raw` and `ipi_wake` (a remote cpu
to Idle), init (cpu 0 Idle, the others Off), and the step boundary. Each cpu
has one
`KernelCallPerm`, created at boot. It sits in `Cpu.kernel_call_perm` while the
cpu is outside a kernel call, and in `LocalContext.kernel_call_perm` from
`wlock_own_cpu` at entry (syscalls through `wlock_cpu_if_running`) until
`wunlock_own_cpu` (the `release_cpu_and_*finish_syscall` helpers call it), so
every syscall epilogue is one atomic exit. `wlock_cpu` and `wunlock_cpu` lock
and release remote cpus only. The cpu lock's ghost records the locker's cpu
id: `Some(c)` while write-held (`wlock_own_cpu`, `wlock_cpu`,
`wlock_off_cpu`), `None` after `wunlock_own_cpu` or `wunlock_cpu`. `cpu_op_wf`
(in `KernelK::inv`; point lemma `cpu_op_wf_at`) states for each cpu `c`:
`InStep` implies `c` is write-locked
with ghost `Some(c)`; a kill mark on `c` implies `c` is write-locked with a ghost other than `Some(c)` (another cpu
holds it: the killer marks the cpu in one step and unmarks it in a later one, holding it in between), so a cpu that is
`InStep` or holds its own lock is unmarked (`cpu_op_wf_at`); `c` is `InStep` exactly when its permission is not in the
cpu object, and a permission there is `c`'s own; `User` or `Trap` implies
Running; `Idle` implies Idle, or Running and marked by a killer; `Off` implies
Off; conversely Running allows `User`, `Trap`, `InStep`, or a marked `Idle`,
Idle allows `Idle` or `InStep`, and Off allows `Off` or `InStep`. A cpu that
another cpu write-holds is therefore never `InStep`, and its permission can be
borrowed for an IPI. The step boundary keeps the own cpu's `op`; a held remote
cpu that was Running may end at `User` or `Trap`, or at `Idle` if marked; every
other held cpu keeps its `op`; unlocked cpus change only within `cpu_op_wf`.
`CpuU.op` (next to `being_killed`) projects `cpu_op` in `kernel_k_to_kernel_u` and
`cpu_op_after_step(state)` in the nonlock projection, so a cpu's own entry and
exit are lock-only stutters in `nonlock_view()`; step specs set `op` wherever
they set `state`. Three TCB U steps model the trap path:
`kernel_u_trap_enter_step` (User to Trap), `kernel_u_trap_return_step` (Trap
to User), and `kernel_u_trap_divert_step` (a marked Trap cpu to Idle). The
offline kick IPI and `send_ipi` are removed; the NMI remote TLB flush is
unchanged. `KernelK.cpu_published` is renamed `cpu_hw_cr3_pcid`
(`CpuHwCr3PcidArray`, `cpu_hw_cr3_pcid_wf`, `load_hw_cr3_pcid`,
`src/cpu/hw_cr3_pcid.rs`). `pcid_needflush_wf` states that a write-held PCID-needflush entry's ghost is `Some` of the
cpu holding its write lock, so with `cpu_hw_cr3_pcid_wf` a context of cpu `c` that holds no needflush lock reads
`cpu_hw_cr3_pcid[c]` equal to `c`'s recorded (current_cr3, current_pcid) (`cpu_hw_cr3_pcid_needflush_wf_at`).

User registers and trap frames (2026-11-10, applied): each thread's saved
`Registers` live in a 192-byte slot at the tail of its own 4K page
(`thread_trap_frame_addr(t) = t + 3736`). The slot's permission is sealed in
`TrapFramePerm` (`src/proc/trap_frame_perm.rs`; verified, private field:
verified code moves it but cannot read or write the frame); it sits in
`Thread.trap_frame` while the thread is not RUNNING and in slot `c` of
`KernelK.cpu_trap_frame` (`CpuTrapFrameTable`, `src/cpu/cpu_trap_frame.rs`;
verified `take`/`put` with cpu `c`'s own local context; `cpu_trap_frame_wf`
in `KernelK::inv`, point lemma `cpu_trap_frame_wf_at`) while it runs on `c`.
`KernelK.cpu_regs` (`CpuRegsArray`, `src/cpu/cpu_regs.rs`) is the hardware
register state of every cpu; the kernel never writes it. `ThreadU.regs`
projects the frame, or `cpu_regs[c]` while the thread runs in user mode on
`c`. `ThreadU.fp` (2026-12-20) is a thread's extended register content:
`None` for a thread created without floating point (creation flag, §14) and for a
KILLED or ZOMBIE thread, whose content was dropped; otherwise `cpu_fp[c]` while the
thread is RUNNING on `c` (in every `cpu_op` state: the kernel never touches it) and
its save area's value otherwise. User code changing its own cpu's extended
registers is the env event `kernel_k_fp_regs_written` (cpu in user mode with
`fp_on`, well-formed content; only `cpu_fp[c]` changes), with its U step
`kernel_u_fp_regs_written_step` (the running thread's `fp` becomes the
content); the switch sites keep each thread's `fp` across save, restore and
reset, the kill-victim and zombie steps set it to `None`.
Syscalls neither take nor return registers; `new_thread` and the
`new_process`/`new_container` entries still take the new thread's initial
`regs`, written into the raw frame before it is sealed. Trusted items:
`split_region_tail_into_trap_frame` (external_body; splits the frame slot off
a thread page and zero-initializes it), `split_region_tail_into_fp_area`
(external_body; splits the FP save area, bytes [1024, 3712), off a thread page
as the sealed `FpAreaPerm` parked in `Thread.fp_area`, and writes
`FP_INIT_IMAGE` into it for a thread that uses FP, which its creator asks for
with bit 0 of `r15`; the boot root thread does not), the uninterpreted `fp_components`,
`fp_component_init` and `fp_image_decodes_to`, the register array, the cpu-op array,
the per-cpu extended-register content `CpuFpArray` (`KernelK.cpu_fp`, every
entry `fp_init_state()` at boot)
and the kernel-call permissions (created only by the unverified boot glue, as
`Tracked::assume_new()` arguments of `finish_init_from_boot` /
`Cpu::new_boot_array`, whose `requires` state what the glue guarantees), the
four primitives of `CpuFpControl`, the ghost mirror of CR0.TS clear in each
`Cpu` (`CpuView.fp_on`): `save` (`xsavec64` when `FP_SAVE_COMPACTED`, else
`xsaveopt64`, into a thread's area, which then decodes to the cpu's content),
`enable` (`clts`), `restore` (`xrstor64` of a valid area, the cpu's content
becomes the area's) and `reset_and_disable` (`xrstor64` of `FP_INIT_IMAGE`,
then CR0.TS set; the content becomes `fp_init_state()`), each requiring the own
cpu `InStep` and called only through the verified own-cpu wrappers
`fp_save_own`, `fp_switch_own` and `fp_off_own`, the
env events `kernel_k_trap_enter` (frame :=
`cpu_regs[c]`, `cpu_regs[c]` unconstrained), `kernel_k_trap_return`
(`cpu_regs[c]` := frame), `kernel_k_trap_divert`, `kernel_k_regs_written`
(user code changes `cpu_regs[c]`) and `kernel_k_trap_return_values_written`
(rax/rdx/rsi of the frame) and `kernel_k_fp_regs_written` (user code changes
`cpu_fp[c]` while the cpu is in user mode with its extended registers enabled),
with their U steps `kernel_u_regs_written_step`,
`kernel_u_trap_return_values_written_step` and `kernel_u_fp_regs_written_step`, the
`kernel_step_boundary_framing` own-cpu lines (the own `cpu_trap_frame` slot
keeps presence and value, and the own `cpu_fp` entry its content, while the cpu
is `InStep`),
`retype_thread_rwlock_to_4k_page_perm` now requiring the parked frame at
`thread_trap_frame_addr` and the FP save area at `thread_fp_area_addr`, and `ipi_remote_running_to_idle_raw`, which also
removes the target's slot and returns its `TrapFramePerm` (value `cpu_regs`
of the target when it was `User`, the slot's frame otherwise; sound because
the target acknowledges only in its idle loop) and leaves the target's
extended registers reset to `fp_init_state()` and disabled without saving
them (its handler reads CR0 and, when TS is clear, runs `xrstor64` of
`FP_INIT_IMAGE` and sets TS before it acknowledges; the thread it ran never
runs again). Boot-glue assumptions: the
own cpu's `current_thrd` read outside steps is stable; the boot frame
offset 3736 (top 3904) equals `thread_trap_frame_addr`; the cpu lock-cell
value offset is `size_of::<SpinWord>()` rounded to `align_of::<Cpu>()`
(boot-asserted); rsp points into a thread page only with IF=0; ring-3 IRQs
push at `TSS.rsp0` = the running thread's frame top; exceptions, a ring-3
`int3` included, use IST1 and the NMI IST2; every return to ring 3
(`restore_frame`; all but an NMI's return to the thread it interrupted)
leaves `ds`, `es`, `fs` and `gs`
holding the null selector, the FS base and the user GS base are 0 from boot
and stay 0 (CR4.FSGSBASE clear, every descriptor ring 3 can load has base 0),
and the GDT's code and data descriptors are marked accessed from boot, so the
segment state ring 3 can read is the same for every thread;
every cpu runs with CR4.OSFXSR, OSXMMEXCPT and OSXSAVE set, CR0.MP and NE set
and EM clear, and XCR0 = `FP_XCR0`, the same on every cpu: x87, SSE and AVX,
plus opmask, ZMM_Hi256 and Hi16_ZMM when the machine has AVX-512; both the
standard and the compacted save size of these components are at most
`FP_AREA_SZ` (2688, boot-checked); `FP_SAVE_COMPACTED` is written once by the
boot cpu before any cpu enters user mode, true exactly when it reports XSAVEC
(every other cpu must report the same) unless the test option
`fp_save=xsaveopt` is given, and never again; every cpu enters user mode for
the first time with CR0.TS set and its extended registers in their initial
configuration (`xrstor64` of `FP_INIT_IMAGE`); CR0.TS is cleared only by
`CpuFpControl::enable` and set only by `CpuFpControl::reset_and_disable`, the
running-to-idle handler, and boot; a thread created without floating point
runs with CR0.TS set, so its first user FP or vector instruction faults (#NM)
and the thread ends; the kernel contains no x87, MMX, SSE,
AVX or AVX-512 instruction except in the boot setup, the four `CpuFpControl`
primitives and the running-to-idle handler (checked after every build by
`boot/tools/check-kernel-soft-float.sh`).

Per-cpu scheduler shards (approved 2026-10-07, applied):
`ContainerU.run_queues: Seq<Seq<RwLockThreadPtr>>` has one run queue per cpu id
(`scheduler_shards_of(sched_mp[c.sched_ptr])`); `ThreadState::SCHEDULED { cpu_id }`
names the shard holding the thread; `Thread.last_cpu` / `ThreadU.last_cpu`
records the cpu that last ran it (new_thread sets the creating cpu, boot root
0). In K, `Scheduler { shards: LockedArray<SchedulerShard, NUM_CPUS>, owning_ctn }`
lives in `KernelK.sched_mp: SchedulerUnLockedMap`; shard `c` is locked with
major `SCHEDULER_LOCK_MAJOR` and minor `c` (`KernelObjId::SchedulerShard(s, c)`,
`LocalContext.sched_lock_mp`), so one container's shards are taken in
cpu-id order. `thread_scheduler_wf` aligns
`t.state == SCHEDULED { c }` with membership in shard `c` of `t`'s container;
it says nothing about Off or unowned cpus.

Kernel representation change (applied): `Container.owned_prcs` moved to
the lock-free `ContainerGhost`, so new_process publishes a child without the
container lock, and `wlock_pcid_allocator` no longer requires it.

U projection changes:

- `ProcessU.pcid` (applied): the process's PCID from `ProcessRO.pcid`. The
  unmap flush step names the flushed TLB entries through it, so no `pcid`
  parameter remains.
- `KernelU.kernel_l4_end` (applied): the first user L4 index, projected from
  `dflt_pt.kernel_l4_end`. The kernel invariant makes every pagetable's
  `kernel_l4_end` equal to it, and no operation changes it. Pres compare L4
  indices (`UserVa`) exactly as the implementation's prechecks do. A raw VA
  comparison would differ, because `spec_va_4k_valid` does not bound the bits
  above 47 that `spec_v2l4index` masks off.

PCI ownership redesign (phase 2, 2026-11-19; supersedes the reverse set,
`owner_slots`, and `set_owner` described below; a transfer of a table's
`did_bdf` picks the next one with `IommuRootTable::first_attached_in_did` over
the sender's array):
`IommuRootTable` keeps a real `owned: Array<bool, PCI_BDF_COUNT>` and a ghost
`owners: Seq<Option<RwLockProcessPtr>>` (`owned[i] == owners[i] is Some`;
16 metadata pages, static size 1,118,208 bytes); `new_disabled` leaves every
function unowned, so `finish_init_from_boot` takes no ownership argument.
Each process's page table carries a sealed `PciFunctionArray` of
`PCI_FUNCTIONS_PER_PROCESS` = 8 entries (`PageTableHigher.pci`, under the
page-table big lock): each used entry holds one owned function, its
mapped-BAR-page count, and a ghost set of its mappings. `pci_function_ownership_wf`
keeps the root table's owners and the arrays in agreement;
`process_emptied_tables_wf` requires an emptied process's array to be empty.
`ProcessGhost.owned_pci_functions`, `Process.pci_cleared`, and the 65,536-entry
scans of kill, exit, and IPC are gone: every loop runs over the 8 entries.
`KernelK::update_pci_entry` (Claim or Release of one entry together with the
root-table owner) and `release_pci_functions` (every entry, after the array's
functions are detached by `iommu_root_table_detach_array`) are the only
writers. A process without functions never takes the root-table lock in kill
or exit. New results: `ErrorIpcPciBarMapped`, `ErrorIpcPciReceiverFull`,
`ErrorPciNotRootProcess`, `ErrorPciAlreadyOwned`, `ErrorPciFunctionArrayFull`.

PCI BAR mapping (phase 3, 2026-11-19; §13a): the loader no longer maps BARs
into dom0 and the boot contract accepts no IO leaf; dom0 maps BAR pages of
functions it owns with `map_pci_bar_4k/2m` and removes them with
`unmap_pci_bar_4k/2m` (syscalls 58 to 61). Each page-table PCI array entry
counts its function's BAR mappings, one per 4K or 2M IO leaf (`pagetable_pci_mappings_wf` replaces
`io_mappings_wf`); `pci_function_mapping_count_lt_usize_max` is the one new
trusted axiom (count increment). New results: `ErrorPciBarSlotInvalid` (index
56), `ErrorPciBarNotMapped` (index 57).

PCI device ownership (approved 2026-10-08, applied):
`KernelK.irt: IommuRootTableLock = RwLock<IommuRootTable, (), (), NO_KILL_STATE>`
locks the whole root table with the new family
`IOMMU_ROOT_TABLE_LOCK_MAJOR = PAGE_TABLE_LOCK_MAJOR + 1`, directly below
`IOMMU_TABLE_LOCK_MAJOR` (swapped on 2026-10-12 so that exit can write-lock
its IOMMU table while it holds the root table, §17)
(`KernelObjId::IommuRootTable(table_base)`,
`LocalContext.iommu_root_table_lock_mp`); the lock is taken and released
inside one step and is not U-visible. It also serializes each process's
reverse set: `ProcessGhost.owned_pci_functions` (lock-free ghost;
the exec `pci_function_ref_counter` is gone) is aligned with the root table's
owners by `process_pci_function_ownership_wf` (its zombie clause was dropped
on 2026-10-12: a zombie keeps its PCI functions until kill or reap, §16 item
10). `ProcessRO.iommu_cr3` mirrors the root of the process's IOMMU table
(`process_iommu_table_match`). New exec root-table operations: `set_owner`,
`attach`, `detach`, `is_attached` (anchor DIDs add more, below). Trusted
primitive: `IommuTLB::invalidate_domain` (external_body; its current
contract is under anchor DIDs below). New results: `ErrorIpcPciOwnerMismatch`,
`ErrorPciOwnerMismatch`, `ErrorPciNoIommuTable`, `ErrorPciAlreadyAttached`.

IOTLB dirty marker (applied; `iommu_table_lock_wf` is deleted): the IOMMU
table's write lock is the dirty marker. `iommu_tlb_wf` keeps every
attached BDF's domain a subset of its owner's IOMMU table, and of its present
leaves when that table is not write-locked
(`single_iotlb_subset_of_present_iommu_table`). A write holder may hide leaves of
an attached table; `iommu_table_tlb_entries_present(iommu_tlb, root_table,
it_mp, it)` is the per-table flushed fact, and `kernel_step_boundary_raw` and
the step-boundary wrappers keep it for write-held IOMMU tables (TCB: a write
holder's hidden leaves are never re-cached, `CAP.CM = 0`).
`flush_iommu_tlb_for_table` invalidates only the domain of the table's DID
with `IommuTLB::invalidate_domain` (anchor DIDs below); there is no flush-all
primitive or boot hook. `wlock_iommu_table` no longer needs the process
lock or detached functions, and `wunlock_process` no longer needs the IOMMU
table released. New results: `ErrorIommuVaNotMapped`,
`ErrorIommuIovaAlreadyMapped`, `ErrorIommuIovaNotMapped`.

Anchor DIDs (Batch 3, 2026-10-27; workspace run #34166, noninterference run #34165, monolith run #34167):
the VT-d DID is a per-IOMMU-table identity instead of the BDF encoding.
`PageTable.did: Option<VtdDomainId>` (`None` for every CPU table,
`did_wf`) is projected as `PageTableU.did`; a new table starts with `None`.
`pci_bdf_flat_index(bdf)` is only a function's candidate DID, `pci_bdf_of_did` its
inverse, and `pci_bdf_lt` the lexicographic B/D/F order. A context entry
carries any valid DID in its upper word (`IommuRootTable::iommu_dids`,
`spec_index_iommu_did`, exec `iommu_did`; `attach` takes the DID).
`process_iommu_root_table_wf`: every present entry carries its owner
table's root and `Some` DID, so all attached functions of a table share its
DID and a table without one has no attached function; a table DID `d` names
the function `did_bdf = pci_bdf_of_did(d)`, which the table's process owns, is
attached to the table, and carries `d`, so distinct tables never share a DID.
First attach adopts the attaching function's candidate DID (§4d). An IPC
transfer detaches through `iommu_root_table_detach_owned`: detaching a
function other than `did_bdf` invalidates the DID; detaching `did_bdf` picks as
the new `did_bdf` the lexicographically smallest remaining attached B/D/F of
the sender's array in the same DID (`IommuRootTable::first_attached_in_did`),
migrating every such entry to its candidate DID
(`iommu_root_table_migrate_did`), or drops the DID when none remains (U:
`pci_handoff_new_table_did_valid`, §11). During the migration each function's
entry is cleared, invalidated, and republished under the new DID in turn;
while an entry is cleared that function's DMA may fault, so a driver should
quiesce its device before the handoff. Thread exit and kill both call
`iommu_root_table_detach_array`, which clears the entry of every function in
the owner's array (`IommuRootTable::detach_array`), invalidates the table's
DID once, and drops it (§17, §18); an owner without an IOMMU table has no
attached function and only releases its array (`release_pci_functions`).
Every DID change (`iommu_table_map_set_did`)
happens in one of these `iommu_subsystem_mutation.rs` helpers, with the
root-table lock and the table's write lock held. `ProcessRO.it_ptr`
(K-only) mirrors `Process::it_ptr` (`process_iommu_table_match`), so
IPC locks the sender's table without the sender process.
`IommuTLB.context_cache: Map<PciBdf, (PageTableRoot, VtdDomainId)>` is keyed
by B/D/F; `IommuTLB::inv` requires valid B/D/F keys and valid DIDs.
`iommu_tlb_wf`: a cached entry equals the current present root and DID;
a present entry's domain is its owner table's DID domain; a candidate DID
whose `did_bdf` does not carry it is inactive and its domain is empty. Trusted
(external_body): `invalidate_domain(did)` (root-table lock held) now drops
every cached B/D/F tagged `did`, then empties domain `did`; the new
`invalidate_iotlb_domain(did)` (an IOMMU-table lock held; FFI
`veriflat_iommu_invalidate_iotlb_domain`) empties only domain `did` and is
what `flush_iommu_tlb_for_table` issues for a write-held table's DID (none
for a table without one); `publish_context_entry` writes the upper word
before the P-carrying lower word and `clear_context_entry` clears the lower
word first, each as aligned volatile 64-bit stores. A detached table has no
DID, so no domain caches its leaves: exit and kill_process remove its
present leaves directly (`reclaim_detached_iommu_4k_page`), and a
kill_container scope hides each leaf and then unmaps it, all without a
flush; the `ThreadExitIommuFlush` and `KillProcessIommuFlush` steps are gone.
The boot-side checks of this boundary are listed in `Methodology.md`.

## 16. Decisions

1. Later steps read syscall arguments from `prog` (R1), using the §15 fields.
2. The unmap flush PCID comes from `ProcessU.pcid`.
3. The user-VA bound is `KernelU.kernel_l4_end`, compared through `UserVa`.
4. CPU hotplug (2026-10-03): offline requests are per-container cells locked
   per cpu (major 104, fixed owner `(Some(depth), None)`); no permission check
   beyond container ownership of the target; the target cpu offlines itself in
   `cpu_offline_check` right before each schedule: it probes its cell under the
   cpu lock and releases the cell, keeps the cpu write-held across a boundary
   (Hold), locks its running process and thread, then reacquires the cell and
   rechecks the bit before going Off (§4b), requeueing its running
   thread and deferring to `syscall_schedule` when that thread or its process
   is killed; an offline request sends no IPI, the target finds it at its next
   check (since the interrupt model it also sends the wake-up IPI, §4a);
   `syscall_cpu_online` publishes Idle and wakes the target with the
   wake-up IPI while it still holds the target's lock, and the woken cpu only
   returns to the idle loop (re-halting while still Off); there is no
   `Offlining` state.
5. Scheduler shards (2026-10-07): every enqueue goes to the acting cpu's shard
   (schedule requeue, new_thread, cpu_offline_check, same-container IPC wake,
   new_container's root thread); a cross-container IPC wake goes to the peer's
   `last_cpu` shard; an Idle cpu pulls only the head of the lowest other
   non-empty shard of its container and stutters on a killed head. Shards of
   Off or unowned cpus (orphan shards) may hold threads: a cpu that went Off
   leaves its queue there, and a cross-container wake can target an Off or
   foreign `last_cpu`. The periodic orphan pull drains them (2026-11-23, §4c):
   every non-Off cpu of the container, busy ones on every 16th user-mode tick
   and idle ones on every idle pass that pulled nothing, moves one live head of
   the next orphan shard after its rotating cursor to the tail of its own shard.
   A thread on an orphan shard therefore runs once its container has a non-Off
   cpu, except while its head is killed (until the kill completes) or the
   container never keeps a cpu online.
6. PCI devices (2026-10-08; ownership revised 2026-11-19, §15): the root
   table is one lock over the context entries and the ghost owners; it never
   crosses a step boundary, so it is not U-visible. A process's owned functions
   live in its page table's PCI function array under the page-table big lock,
   and every change of ownership holds both locks (page table 10004 before root
   table 10005). The IOTLB is guarded by no kernel lock: a write-locked IOMMU
   table marks its DID domain dirty, and its holder empties that domain
   before it removes hidden leaves (§15). An IPC Pci transfer needs both sides to name the same
   B/D/F, is not restricted to one container (the endpoint is the
   authority), and always detaches the function; under anchor DIDs (§15) an
   attached function's transfer invalidates its table's DID and gives the
   table a new `did_bdf`, or no DID, when the function was its `did_bdf`.
   `syscall_pci_attach_dma` attaches a function to its owner's IOMMU table;
   there is no detach syscall.
7. Parent cpu hotplug (2026-10-10): a container may offline or online a cpu of
   a direct child, named by its index in `children`, through
   `syscall_cpu_offline_request_child` and `syscall_cpu_online_child`; deeper
   descendants are not supported. Each call is one two-phase-locked section
   that locks `cpu`, then the caller's container (rejecting a killed one),
   then the child's request cell and CPU-set lock, as the own variants do.
   The own variants are unchanged.
8. Endpoint creation (2026-10-10): `syscall_new_endpoint` creates an empty
   receive endpoint of the caller's container at an empty descriptor of the
   caller, funded by one 4K quota of the calling thread; an occupied
   descriptor returns the existing `ErrorIpcEndpointTargetInUse`. It holds the
   container lock while the page is allocated, as new_container does.
9. Synchronous call (2026-10-11): `call`, `receive_call`, and
   `reply_and_receive` hand the CPU directly between a caller and a callee of
   one container (§11a); a cross-container call meets a rendezvous error
   (CallAcrossContainers) rather than a handoff. Payloads are `Empty` or one
   usize, not type-checked between call and acceptance; the
   `reply_and_receive` value goes straight into the caller's frame.
   `reply_and_receive` with no recorded caller stutters with ReplyOutOfPhase,
   with queued senders or callers with SameDirection (keeping its caller), and
   with a killed caller with PeerKilled. The plain `reply` (2026-11-28) answers
   the recorded caller without receiving: it schedules the caller on shard
   `cpu_id` with the reply value in its `pending_ret` and keeps the CPU (§11a).
   A server leaves its receive-call wait only by being called or by a
   rendezvous error. The call entries hold no process lock; a WAITING_REPLY
   caller is locked under its callee's lock.
10. Thread exit and zombie semantics (2026-10-12): `syscall_thread_exit`
    removes the running thread (§17). When a process's last thread exits,
    the same call first reclaims the process's user memory: it hides every
    user root entry of the process's page table (the table structure stays),
    flushes the process's PCID from every cpu once, releases the process's PCI
    functions (each detached if attached, then unowned), reclaims the hidden
    leaves, returns the thread's and
    the process's quota of every size to their container, and removes the
    process from its PCID's holders, returning the PCID to its container's PCID
    allocator when no other live process holds it. Releasing the functions
    detaches them from the process's IOMMU table; under anchor DIDs (§15) the
    table's DID is invalidated once and dropped, so its present 4K leaves are
    then removed directly, with no hide and no flush. The zombie keeps its page
    table and IOMMU table structures and owns no PCI function (its array is
    empty, `process_emptied_tables_wf`); it holds no quota and no PCID, so its PCID and CR3 never enter a
    cpu's dirty map again. A zombie root process makes its container a zombie.

    Only the seven container-locking syscalls (alloc_quota_4k,
    alloc_quota_2m, unmap_4k, new_endpoint, new_container with its endpoint
    variant, cpu_offline_request_child, cpu_online_child) stutter with
    ContainerZombie; the exit of a root process's thread locks its container
    but does not stutter on a zombie, and a thread of any other process does
    not lock its container. A callee that exits while serving a call wakes its caller with
    the new `ErrorIpcCalleeExited` on shard `cpu_id` of the container's
    scheduler, and frees the dangling thread of a killed caller in the same
    step. An exit refused because a killer has marked the container of a
    root process, or the process otherwise, makes the thread a `ZOMBIE`,
    which the killer reclaims (§17, §18).
    The caller is locked after the callee because a caller's lock major
    (997 waiting for a reply, 998 dangling) is above a running callee's
    (106). Each
    descriptor that holds an endpoint is released in its own step, and the
    exiting thread's page returns to the 4K allocator of the container that
    owns the page.

## 17. thread_exit — (lock,) enter, drop steps, reclaim, finish (, release)

Status: implemented, including zombie reclaim of 4K mappings, quota, and the
PCID (stage A) and of PCI attachments and IOMMU 4K mappings (stage B).
Conforms, including R9 (Batch 2 validation, §2). The unown and IOMMU
leaf steps use anchor DIDs (§15; Batch 3, workspace run #34166, noninterference run #34165, monolith run #34167).
R10: the thread of a root process takes `C` in its first section with the container lock step; its finish step ends with
`cpu` and `C` still write-held, and a last section releases `C` first, then `cpu`, as the container release step.


- Arguments: none; the running thread `T` of `cpu_id` exits. The trap layer
  checks nothing.
- Root process: `P` is `C`'s root process when its depth is 0. Exec reads
  the depth from the write-held cpu (`prc_depth`), so it decides before
  it locks `C` or `P`; only a root process's thread locks `C`.
- Result (`thread_exit_syscall_result`): CpuIdle when the cpu is no longer
  Running or is marked, and when `T` exits. The exit is refused
  (`thread_exit_refused`) when a killer has marked `C` for a root process,
  or `P` otherwise: a `T` the killer has already marked stays on its cpu and
  the call returns ErrorThreadKilled with no step; any other `T` becomes a
  zombie (zombie step below) and the call returns ErrorContainerKilled for a
  root process, else ErrorProcessKilled. The trap layer maps both zombie
  results to CpuIdle; the idle cpu then runs the trap layer's `run_idle`
  (offline check, schedule, rebalance_pull), as after an IPC block.
- U locks retained from enter to finish: `cpu` (major 1), `C` (101, owner
  `Some(0)`) only for a root process, `P` (105), and `T` (106). When `T` is
  `P`'s last thread, reclaim also holds
  `PT(P)` (10004) from its lock-table step and, when `P` has one, its IOMMU
  table `IT(P)` (10006) from its unown step, both to its unlock-table step.
  Each TLB flush step read-holds `CS(C)` until the flushed step releases it.
  For `P`'s last thread, finish also takes the non-U counter cell of
  `P.pcid` (20005) after the 4K quota and, when `P` is its only holder, the
  PCID allocator (20006), and releases both. Finish releases
  `cpu`, `C` (root process), and `P`; `T`'s lock goes with `T`. Enter acquires and
  releases the caller `R` (major 997, or 998 for a `DANGLING` `R`), and each drop step
  acquires and releases `E(index)` (10001).
- Non-U: in enter, when `R` waits for a reply, shard `cpu_id` of `C`'s
  scheduler (10011); when `R` is `DANGLING`, its page (1000), shard
  `cpu_id` of the 4K allocator cache of the page's owner (10012; the pool,
  10015, only to drain a full cache), and that allocator's quota (20002). In the unown step, only when `P`'s PCI function array is
  non-empty, the root table (10005), taken after `PT(P)`, held while `IT(P)`
  is write-locked and detached and the functions are released, and released
  inside the step. Per flushed cpu, its `(cpu', pcid)` needflush cell
  (30001). In reclaim, per freed CPU or IOMMU page: the page (mapped-page
  major 10009, moved to the free-page major once it is free), shard `cpu_id`
  of its owner's allocator cache of its size (10012, 10013, 10014), and that
  allocator's pool (10015, 10016, 10017, only to drain a full cache); and the
  4K, 2M, and 1G allocator quota of `C`
  and of its ancestors (20002, 20003, 20004), one at a time. In finish: `T`'s page
  (allocated-page major 1000), shard `cpu_id` of the 4K allocator cache of
  the page's owner (10012), that allocator's global pool (10015, only to
  drain a full cache), its quota (20002), and the
  `(cpu_id, KERNEL_DEFAULT_PCID)` needflush cell (30001). `update_lock_id`
  moves the woken `R` to the scheduled-thread major (20001), the page to the
  free-page major (30000) once it is `Free4k`, and the idle cpu to major 2;
  each is then released under its new id and not re-acquired.
- Lock order: `cpu`, `C` (root process only), `P`, `T`; then `R` and the
  shard, or `R`, its page, cache, pool, and quota, in enter,
  `E(index)` in a drop step, `PT(P)`, `CS(C)` and the needflush cells, the
  root table, `IT(P)`, and the per-page, cache, pool, and quota locks in
  reclaim, and the page, cache, pool, quota, PCID counter cell, PCID
  allocator, and needflush cell in finish.
- Progress: `ThreadExit { next }` from enter through the drop steps; every
  descriptor below `next` is empty. Enter records `next = 0`. For `P`'s last
  thread, reclaim records `ThreadExitReclaim { flushed }`, then
  `ThreadExitQuota { returned }` after each size of quota, then
  `ThreadExitTablesEmptied` once `PT(P)` and `IT(P)` are unlocked.
- Derivation: every step reads `C` as `cpu.owning_ctn`, `P` as
  `cpu.current_prc->Some_0`, and `T` as `cpu.current_thrd->Some_0`;
  `W(cpu)` keeps them stable until finish. `R = thr.caller->Some_0` and
  `E(index)` are read under `W(T)`.

**Enter** (`thread_exit_enter_step_pre`, `thread_exit_enter_step`)

- Pre (for a root process also `cpu_and_container_held` and `cpu.op is InStep`, R10): `Caller`, `prog is None`, `cpu.current_prc == Some(P)`,
  `thr.owning_prc == P`, `thr.owning_ctn == C`,
  `thr.state == RUNNING { cpu_id }`, `!P.being_killed`, `!thr.being_killed`, and, for a
  root process, `!C.being_killed`; either `cpu`, `P`, `T`, `R` when it exists, and,
  for a root process, `C` are all `Unlocked`, or, after the lock step below, all
  of them (`R` then exists) are write-locked by `cpu_id` and the cpu is `InStep`;
  when `thr.caller == Some(R)`: `R` present, `!R.being_killed`, and `R.state.is_reply_waiting()`
  (`WAITING_REPLY`, or `DANGLING` when `R`'s process was killed while `R`
  waited). The
  invariant `thread_caller_callee_wf` gives `thr.callee is None`,
  `R.callee == Some(T)`, and `R.owning_ctn == C`; the pre does not
  state them. `C.zombie` is not checked.
- Effect: write-locks `cpu`, `P`, and `T` (for a root process `cpu` and `C`, owner `Some(0)`, are already
  write-held since the lock step, and the cpu is `InStep`). When `R` exists, `R` becomes
  `SCHEDULED { cpu_id }` with `callee = None` and
  `pending_ret = Some(callee_exited_result(R.state))` (its call returns it when `R`
  next runs: EndThread for a caller blocked by the page-fault entry, which the
  trap layer ends, else ErrorIpcCalleeExited) and joins the tail of `run_queues[cpu_id]` of its container `C`,
  and `thr.caller = None`; a `DANGLING` `R` is instead freed in the same
  step (`kernel_u_dead_thread_freed`): it leaves the thread map and `C`'s
  thread set, and the container that owns its page gains one `quota_4k`.
  `prog = ThreadExit { next: 0 }`.
- Lock step (`thread_exit_dangling_caller_locked_step`: `thr.caller == Some(R)`
  with `R` present and `DANGLING`), only when freeing `R` must first drain the full 4K cache on `cpu_id` of its page's
  owner: the cpu (`InStep`), `C` (root process only, owner `Some(0)`), `P`,
  `T`, and `R` become write-locked by `cpu_id` and nothing else changes; the
  enter step follows from that state (`thread_exit_partial_trace`).

**Drop** (`thread_exit_drop_step_pre`, `thread_exit_drop_step`)

- Pre: `prog is ThreadExit { next }`; `W` for `cpu`, `C`, `P`, and `T`. The
  step relation fixes `index` as the first descriptor at or after `next` that
  holds an endpoint, and requires `E(index)` present and `Unlocked`. Empty
  descriptors take no step.
- Effect: `thr.edp_descriptors[index] = None`; `E(index).owning_thrds`
  loses `(T, index)` (in K its `rf_counter` drops by one);
  `prog = ThreadExit { next: index + 1 }`. The drop step needs another holder
  of `E(index)`; when `T` holds its last reference, the release step
  (`thread_exit_release_step`, `kernel_u_endpoint_released`) clears the
  descriptor the same way, removes the unlocked, unqueued endpoint from the
  endpoint map and its owner's endpoint set, and returns one 4K quota to the
  container that owns its page.

**Reclaim** (only when `P.owned_thrds.len() == 1`; `reclaim(prog)` means
`thread_exit_reclaim_step_pre`: `W` for `cpu`, `T`, `P`, `PT(P)`, and, for a
root process, `C`, and `T`'s progress is `prog`)

- Lock table (`thread_exit_lock_table_step_pre`, `thread_exit_lock_table_step`):
  pre `prog is ThreadExit`, `thr.caller is None`, every descriptor `None`,
  `W` for `cpu`, `C` (root process), `P`, and `T`, `P.owned_thrds.len() == 1`, and
  `PT(P)` `Unlocked`; effect: write-locks `PT(P)` only and sets
  `prog = ThreadExitReclaim { flushed: false }`. In K the table's stale-CPU
  set becomes every cpu.
- Hide (`process_pagetable_lowest_l4_hidden`): pre `reclaim(ThreadExitReclaim { flushed:
  false })`; effect: the user root entry of `PT(P)` with the lowest L4 index
  that still keys an entry is hidden, so every 4K, 2M, and 1G mapping and
  every window lock under it leaves `PT(P)` and no key of `PT(P)` has a lower
  L4 index. In K only the L4 entry changes (`hide_user_l4_entries`);
  the leaves under it stay held until reclaim.
- Flush: pre `thread_exit_flush_step_pre` (`PT(P)` has no 4K, 2M, or 1G
  mapping and no window lock left); effect: `CS(C)` becomes or stays
  read-held by `cpu_id` and at most one `(cpu', P.pcid)` TLB entry becomes
  empty (`kernel_u_cpu_tlb_pcid_flushed`); a cpu not running the PCID is only
  marked, and U shows that key empty (§7). The PCID is flushed once, from every
  cpu, after all root entries are hidden.
- Flushed (`thread_exit_record_flush_step`): pre as for flush; effect:
  `prog = ThreadExitReclaim { flushed: true }` and `CS(C)` loses `cpu_id`'s
  read hold.
- Unown (`thread_exit_unown_functions_step_pre`, `thread_exit_unown_functions_step`): pre
  `reclaim(ThreadExitReclaim { flushed: true })`, `PT(P)` without a user 4K,
  2M, or 1G mapping or window lock, and `IT(P)`, when present, `Unlocked`;
  effect: when `P` has an IOMMU table, `IT(P)` is write-locked, every function
  of `PT(P).pci_functions` is detached, `IT(P).did` becomes `None`, and the
  IOTLB domain of the old DID, if any, is emptied; every function of the array
  becomes unowned and `PT(P).pci_functions` empties. K takes the root-table
  lock (10005) only when the array is non-empty: under it, `W(IT(P))`,
  `iommu_root_table_detach_array` (one invalidation), and
  `release_pci_functions`; a process without functions only write-locks its
  IOMMU table, which then has no DID. A process with neither functions nor an
  IOMMU table takes no step.
- Refund: pre `reclaim(ThreadExitReclaim { flushed: true })`; effect: one
  container in `C` or `C.uppertree_seq` gains 4K, 2M, or 1G quota
  (`thread_exit_refund_step`). Before the refunds, K reclaims every non-empty leaf
  of `PT(P)`, hidden ones included (`reclaim_nonempty_leaves`, after the unown
  step, with the array empty): a RAM leaf's page returns to its owner's
  allocator cache of its size and its refund accumulates in the thread's
  pending quota; an IO leaf is removed with no page-array bookkeeping and no
  refund. These atomic sections change no U state and stutter. The IOMMU
  leaf steps follow the CPU refunds, then their own refund; there is no IOMMU
  flush step.
- IOMMU leaf (`thread_exit_iommu_leaf_step`): pre
  `reclaim(ThreadExitReclaim { flushed: true })` and `IT(P)` write-locked;
  effect: exactly one 4K mapping, the one with the least mapped IOVA, leaves
  `IT(P)`.
  The detached `IT(P)` has no DID, so no IOTLB domain caches its leaves: in
  K the present leaf is removed directly and its page returned to its
  owner's 4K allocator cache, accumulating the refund in the thread's pending
  quota (`reclaim_detached_iommu_4k_page`), with no hide and no flush.
- Quota (`thread_exit_return_quota_step_pre`, `thread_exit_return_quota_step`): pre
  `reclaim(prog)` with `prog` `ThreadExitReclaim { flushed: true }`,
  `ThreadExitQuota { returned: 4K }`, or `ThreadExitQuota { returned: 2M }`;
  effect: the next size `S` (4K, then 2M, then 1G) moves the whole `quota_S`
  of `T` and of `P` to `C`, zeroes both, and sets
  `prog = ThreadExitQuota { returned: S }`.
- Unlock table (`thread_exit_unlock_table_step_pre`,
  `thread_exit_unlock_table_step`): pre `reclaim(ThreadExitQuota { returned:
  1G })`, `PT(P)` with no 4K, 2M, or 1G mapping, no window lock, and no PCI
  function; effect: unlocks `PT(P)` and `IT(P)` and sets
  `prog = ThreadExitTablesEmptied`.

**Finish** (`thread_exit_exit_step_pre`, `thread_exit_exit_step`)

- Pre: `W` for `cpu`, `C` (root process), `P`, and `T`; `thr.caller is None`; every
  descriptor is `None`. A thread with siblings finishes with
  `prog is ThreadExit`; `P`'s last thread finishes with
  `prog == ThreadExitTablesEmptied` and no quota of any size left in `T` or `P`.
- Effect: `kernel_u_thread_exit_changed` on the state with `cpu`, `P`, and,
  for a root process, `C` unlocked. For a root process the step's own end state still has `cpu` and `C` write-held
  (`container_release_step_pre`), the cpu still `InStep` and `C` under its recorded owner, and the change is stated on that
  state with both released (`cpu_and_container_unlocked`); the release step follows. `cpu` becomes Idle with no current process or thread; `T`
  leaves the thread map, `P.owned_thrds`, and `C.owned_thrds`; `P`
  absorbs `T`'s `quota_4k`, `quota_2m`, and `quota_1g`; the container whose
  `owned_pgs` holds `T`'s page gains one `quota_4k`. If `T` was `P`'s last
  thread, `P` becomes a zombie whose `pt` and `it` project
  as `None`, and `P.pcid` is pushed onto `C.free_pcids` when `P` was its only
  live holder (`process_sole_live_pcid_holder`); if `P` is also
  `C.root_prc`, `C` becomes a zombie. The
  `(cpu_id, KERNEL_DEFAULT_PCID)` TLB entry is emptied or kept: the step is
  the disjunction over `flushed_default_pcid`, and in K it is emptied exactly
  when that needflush bit was set; the cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush at its next activation. Nothing else changes.
- In K, `T`'s page becomes `Free4k` in shard `cpu_id` of its owner's 4K
  allocator cache, `cpu_id` switches to the default page table, and the
  containers of `C.uppertree_seq` drop `T` from `owned_indirect_thrds`,
  which U does not show. A full cache is first drained under the pool in an
  atomic section that changes no U state and stutters; the page and cache
  stay locked across it.

**Zombie** (`thread_exit_zombify_step_pre`, `thread_exit_zombify_step`)

- Pre: `Caller`, `prog is None`, the cpu Running with `T` live
  (`cpu_runs_live_thread_at_entry`), `Unlocked` for `cpu` and `T`, `C`
  present, and the exit refused (`thread_exit_refused`).
- Effect: `T` becomes `ZOMBIE` with `fp = None` (its FP content is dropped, not
  saved); `cpu` becomes Idle with `op` Idle and no current process or thread.
  The `(cpu_id, KERNEL_DEFAULT_PCID)` TLB entry is emptied or kept: the step is the disjunction, and in K it is emptied
  exactly when that needflush bit was set; the cpu may show nothing under a PCID other than the one it now runs (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush at its next activation. The zombie is on no cpu, no run
  queue, and no endpoint queue; it keeps its descriptors, its caller, its
  quota, its page, and its places in `P.owned_thrds` and `C`'s thread set,
  and only the killer reclaims it (the zombie victim step, §18). The
  invariant `thread_zombie_wf` states that the zombie's container is being
  killed when its process has depth 0, its process otherwise.
- In K (`thread_exit_running_to_zombie`): the refusal is met with `cpu`
  write-held, when the attempt on `C` (root process) or on `P` finds it
  marked and leaves it unlocked. `T` is then write-locked unless marked (106);
  a marked `T` makes the call return ErrorThreadKilled with every lock
  released and no step. Otherwise the `(cpu_id, KERNEL_DEFAULT_PCID)`
  needflush cell (30001) is taken, the cpu's frame goes back into `T`'s page
  (`Thread::running_to_zombie`), the cpu idles on the default page table
  (`block_current`), and the needflush cell, `T`, and `cpu` are released; the
  whole sequence is one recorded step.

Trace (`thread_exit_syscall_trace`): an exit is, for a root process, the container lock step first, then enter, the
middle steps (one drop step per descriptor that holds an endpoint, then, for `P`'s last thread, the
reclaim steps in the order above), then finish, and for a root process the container release step last
(`thread_exit_entered_trace`); `2 <= len`, at most `thread_exit_step_bound`. The result stays a function of the entry
state: for a root process the only deciding check, the kill mark of `C`, is read by the lock itself. A refused exit of an unmarked `T` is the zombie
step alone. A stutter leaves an empty trace, `post == pre`, and no lock
held.

Stutters: CpuIdle (cpu not Running or killed), ThreadKilled (a refused exit
of a `T` its killer has already marked). The other refusals of the entry are
unreachable and the code proves them dead: a lock-order conflict on `C`
(only a root process locks `C`, with owner `Some(0)`), a marked root process
under its held unmarked `C`, a marked `T` under its held `P`, and a killed
`R`.

Trusted primitive: `retype_thread_rwlock_to_4k_page_perm` (external_body;
authorized TCB), the inverse of the `retype_thread_region_and_insert` mint that
creates a thread: it retires the removed, write-locked thread object, returns
its page as a raw 4K page permission, and drops `T`'s lock from `lctx`.

## 18. kill_process — enter, walk, thread, reclaim, retire steps, finish

Status: implemented, including the thread kill (dangling, mark, dequeue, cpu to
idle, zombie victim, unlink, killed-thread reclaim), PCI release (unown), live reclaim, zombie
reap, and table-structure retirement.
The earlier anchor-DID implementation (§15; Batch 3) was verified by workspace
run #34166, noninterference run #34165, and monolith run #34167; those runs
predate the quota refunds to the killer's process below. The current revision
verifies on `main`; no run number is recorded here. On branch `proofs` every
step has a noninterference label (`KillProcess*` in
`noninterference/src/theorem.rs`, lemmas in `ni_kill_process.rs` and
`ni_kill_empty.rs`, including the `*ToKiller` refund steps), the liveness
world has the kill labels (`liveness/src/family_kill.rs`), and
`liveness/src/bounds.rs` bounds the trace length relative to counts the trace
states. The IOMMU leaf steps use
anchor DIDs. The PCI unown step replaced the reassign
step in phase 2 (§15).

- Arguments: `child_index`. The running thread `T` of `cpu_id` kills
  `D = P.children[child_index]` and every process below it, one subtree at a
  time, depth first and bottom up. The trap layer checks nothing.
- Quota recipient: refunds owned by the killer's container go to the killer's
  process `P`, using its already-held write lock. Refunds owned by another
  container still go to that owner's allocator quota. This applies to pending
  page refunds, residual victim quota, and reclaimed thread, endpoint, process,
  and table object pages. Physical pages still return to their owning allocator
  caches; moving quota does not move physical ownership. Same-owner refunds
  skip the allocator quota lock, but keep required page, cache, and pool locks.
  `P` can transfer returned quota to a thread with `alloc_thread_quota_*`.
  A dangling thread retained for a later callee is not yet reclaimed here.
- Result: Success unless the call stutters (`kill_process_syscall_result`);
  the killer keeps running. After Success no process of the subtree is left,
  and each of its threads is reclaimed or, if it waited for a reply, left as
  an unlocked, empty dangling thread that its callee frees.
- U locks retained from enter to finish: `cpu` (major 1), `P` (105), and `T`
  (106). Each marked process stays write-locked from the step that marks it
  to its retire step; these processes form the chain from `D` down to the
  target `L`. A marked thread `V` stays write-locked from its mark step until
  it is reclaimed, a waiting victim from its first descriptor step to its
  cut step, `PT(L)` (10004) from the lock-table step and, when `L` has
  one, `IT(L)` (10006) from the unown step, both to the unlock-table step. A marked process or
  thread reports the minimal lock id (major 0), so every later lock is above
  it. `C` is never locked: its thread and process sets are lock-free ghost
  state, and its quota and PCIDs change only under allocator locks inside one
  step (R5).
- Non-U, each taken and released inside one atomic section: the locks of the
  killed-thread reclaim and of the flush and leaf reclaim as in §17; the
  endpoint (10001) in a waiting victim's descriptor step; shard `cpu_id` of
  the woken caller's scheduler (10011) in the caller-woken step; the dead
  caller's page (1000), shard `cpu_id` of its owner's 4K allocator cache
  (10012; the pool, 10015, only to drain a full cache), and, unless `P`
  takes the refund, that allocator's quota (20002) in the caller-freed
  step; the root table
  (10005), only when `L`'s array is non-empty, with `IT(L)` (10006) when `L`
  has one write-locked under it, in the unown step; and the structure-page, root-page, cache, pool, and quota locks of
  the retire stage. Across the retire stage's sections the killer holds `L`'s
  process page, the object pages of `PT(L)` and `IT(L)`, and both tables
  (hold below). The per-step lists below name them.
- Lock order: `cpu`, `P`, `T`, then the marked chain and `V` at the sunk id;
  inside a step, `V` at the major of its state, then its shard, endpoint,
  or remote cpu `R`; for a `V` waiting for a reply (major 997), its
  descriptors' endpoints, then its caller `X` (a live `X` at 997, above `V`
  by call depth, then `X`'s shard; a dead `X` at 998, then `X`'s page,
  cache, pool, and quota; LockId.md); in the killed-thread reclaim, the
  endpoint, the caller, the shard or the dead caller's page, cache, pool,
  and quota, then the page, cache, pool, and quota; in reclaim, `PT(L)`, the
  needflush cells, then the root table and `IT(L)` in the unown step, then the
  per-page, cache, pool, and quota locks of the non-empty leaves and of `IT(L)`'s
  leaves, and the PCID
  allocator; in retire, the process and table object pages (1000), `PT(L)`,
  `IT(L)`, then in each section a structure page or the root pages (10008),
  the cache, pool, and quota. `R` (major 1) is above `T` because it runs a process deeper than
  `P`.
- Progress: `KillProcess { prc_ptr: L, stage }`. Enter records `{ D, Walk }`;
  a mark-child step moves to `{ child, Walk }`; mark thread records
  `Thread { V }` and unlink returns to `Walk`; reclaim records
  `Reclaim { flushed }`, `Quota { returned }`, `TablesEmptied`, and `Retire`; the
  retire step moves to `{ L.parent, Walk }`. Finish needs `{ P, Walk }`.
- Derivation: every step reads `P` as `cpu.current_prc->Some_0` and `T`
  as `cpu.current_thrd->Some_0`; `W(cpu)` keeps them stable until finish.
  `L` and `V` are recorded in `prog` (R2). `W(L)` keeps `L.children[0]`,
  `L.owned_thrds[0]`, `L.parent`, `PT(L)`, and `IT(L)` stable, and
  `L.parent` is the previous chain process or `P`, both write-held. Every
  process of the subtree belongs to `C = cpu.owning_ctn`.
- Middle steps (`kill_process_middle_step`) all require
  `kill_process_middle_step_pre`: `W` for `cpu`, `P`, and `T`, `prog is
  KillProcess`, `L` present, `W(L)`, and `L.killed`.

**Enter** (`kill_process_enter_step_pre`, `kill_process_enter_step`)

- Pre: `index_valid(cpu_id)`, `cpu.state is Running`, `prog is None`,
  `cpu.current_prc == Some(P)`, `thr.owning_prc == P`,
  `thr.state == RUNNING { cpu_id }`, `!P.being_killed`, `!thr.being_killed`; `Unlocked`
  for `cpu`, `P`, and `T`; `child_index < P.children.len()`, `D` present,
  `Unlocked(D)`, and `!D.being_killed`. `C.being_killed` and `C.zombie` are
  not checked.
- Effect: write-locks `cpu`, `P`, and `T`; marks `D` (`being_killed`) and
  write-locks it; `prog = KillProcess { D, Walk }`. In K, `D` is locked at
  the process major below `P` and its id sinks once it is marked
  (`try_wlock_process_and_mark_kill`).

**Walk** (stage `Walk`)

- Mark child (`kill_process_mark_child_step`): pre `L.children` non-empty,
  `L.children[0]` present, `Unlocked(L.children[0])`, and not marked; effect:
  marks and write-locks `L.children[0]` and records `{ L.children[0], Walk }`.
  A child of the write-held `L` cannot carry another killer's mark
  (`process_kill_mark_wf`).
- Waiting victim, descriptor (`kill_process_waiting_victim_descriptor_dropped_step_pre`,
  `kill_process_waiting_victim_descriptor_dropped_step`, with `L` and
  `V = L.owned_thrds[0]`): pre `kill_process_target_has_thread` (stage
  `Walk`, `L.children` empty, `V` present), `V.state is WAITING_REPLY`, and
  `V` unlocked or write-locked by `cpu_id`; effect: `V` becomes write-locked
  by `cpu_id`, and its lowest descriptor that holds an endpoint is cleared:
  the unlocked endpoint drops `(V, index)`
  (`kernel_u_killed_thread_descriptor_dropped`), or, with its last
  reference, is released with its page refunded as in the killed-thread
  reclaim (`kernel_u_killed_thread_last_descriptor_released`, or its
  variant that credits `P`). One step per such descriptor; `V` stays
  write-held between them and the stage stays `Walk`. In K the endpoint
  (10001) is locked and released inside the step; the first step also
  shows the lock of `V`.
- The three cut steps below need `V` ready to cut
  (`kill_process_victim_ready_to_cut`): unlocked, or write-locked by
  `cpu_id` after its descriptor steps, and holding no descriptor. Each
  leaves `V` in `C`'s thread set as an unlocked `DANGLING` thread outside
  `L.owned_thrds`, with no caller, no descriptor, and no quota, keeping only
  its `callee`; `L` absorbs `V`'s `quota_4k`, `quota_2m`, and `quota_1g`
  (`kill_process_absorb_thread`). `V` is not marked. Its callee frees it
  later in one step: a reply or `reply_and_receive` (§11a,
  ErrorIpcCallerKilled), the callee's exit (§17), the killed-thread reclaim
  of a marked callee below, or the caller-freed step of a later kill of a
  callee that itself waits for a reply.
- Dangling (`kill_process_make_dangling_step`): pre `kill_process_target_has_thread`,
  `V.state is WAITING_REPLY`, `V` ready to cut, and `V.caller is None`;
  effect: `V` and `L` as above.
- Dangling, caller woken (`kill_process_dangling_caller_woken_step_pre`,
  `kill_process_dangling_caller_woken_step`, with
  `X = V.caller->Some_0`): pre `kill_process_target_has_thread`,
  `V = L.owned_thrds[0]`, `V.state is WAITING_REPLY`, `V` ready to cut,
  `V.caller == Some(X)`, `X` present, `Unlocked(X)`, and
  `X.state is WAITING_REPLY`; the step also requires `X`'s container
  present. Effect: `V` and `L` as above, `V.caller = None`; `X` becomes
  `SCHEDULED { cpu_id }` with
  `callee = None` and `pending_ret = Some(callee_exited_result(X.state))`
  (EndThread for a caller blocked by the page-fault entry, else
  ErrorIpcCalleeExited) and joins the tail of `run_queues[cpu_id]` of its
  container, unlocked. `X` may
  belong to a process this kill reaches later: it is woken all the same, may
  run until the walk marks it, and is then killed as any other victim.
- Dangling, caller freed (`kill_process_dangling_caller_freed_step_pre`,
  `kill_process_dangling_caller_freed_step`): pre as for caller woken, with
  `X.state is DANGLING` and `X` unlocked or write-locked by `cpu_id`
  instead; effect: `V` and `L` as above, `V.caller = None`, and `X` is
  freed (`kernel_u_dead_thread_freed` with `kill_process_refund_process`):
  `X` leaves the thread map and its container's thread set, and its page's
  `quota_4k` goes to `P` when this is a process kill and `P`'s container
  owns the page, else to the container that owns it.
- Lock dead caller (`kill_process_lock_dead_caller_step`), only when freeing
  `X` must first drain the full 4K cache on `cpu_id` of its page's owner:
  pre as for caller freed with `Unlocked(X)`; effect: `V` and `X` become
  write-locked by `cpu_id` and nothing else changes. The caller-freed step
  follows.
- In K, `V` is locked at the reply-waiting major (997,
  `wlock_kill_victim_thread`) before its descriptor steps, and the cut is
  one section (`kill_cut_waiting_victim`): `X` is locked by
  `wlock_kill_victim_caller`, a live `X` at 997 (it has the smaller call
  depth, so it orders above `V`) and then shard `cpu_id` of its scheduler
  (10011), a dead `X` at 998 and then its page, cache, and quota
  (`lock_dead_thread_page`, `free_dead_caller_commit`). A woken `X` moves to
  the scheduled-thread major (20001); a dead `X` is removed with its lock.
  `V` drops its caller and its call depth becomes 0 (`release_caller`), and
  `waiting_reply_to_dangling` moves it to the dangling major (998), both
  recorded by `update_lock_id`; then everything taken in the section and
  `V` are released.
- Mark thread (`kill_process_mark_thread_step`): pre
  `kill_process_target_has_thread`, `!V.state.is_reply_waiting()`,
  `Unlocked(V)`, and `V.syscall_progress is None`; effect: `V.being_killed`, `W(V)`, and
  `prog = { L, Thread { V } }`. In K, `V` is locked at the major of its state
  (running 106, scheduled 20001, blocked 10003, a `ZOMBIE` at the default
  major 10000; a TRANSIT or KILLED thread is write-held elsewhere and is
  waited for), and `mark_thread_kill` marks it and sinks its id.

**Thread** (stage `Thread { V }`; `kill_process_victim_step_pre`: `V`
present, `W(V)`, `V.being_killed`)

- Dequeue scheduled (`kill_process_kill_scheduled_victim_step`):
  `V.state == SCHEDULED { s }`; `V` leaves `run_queues[s]` of its container
  and becomes `KILLED` with `pending_ret = None` and `fp = None`. Non-U: shard `s` (10011).
- Dequeue endpoint (`kill_process_kill_waiting_victim_step`):
  `V.state.is_endpoint_waiting()` on `E = V.blocking_edp_ptr->Some_0`, and
  `Unlocked(E)`; `V` leaves `E.queue` and becomes `KILLED` with no blocking endpoint and `fp = None`. `E`
  (10001) is locked and released inside the step.
- Mark cpu (`kill_process_mark_running_victim_cpu_step`): `V.state == RUNNING { R }`,
  `R != cpu_id`, `Unlocked(R)`, and `R.op` not `InStep`; `R` becomes write-locked by `cpu_id` and
  `being_killed`; nothing else changes. In K the killer write-locks `R` and marks it
  with `V`'s `killer_info` (`thread_cpu_wf`: a marked cpu runs a thread with the
  same mark, whose holder holds the cpu) (`kill_mark_running_victim_cpu`); the mark
  ends the section. From this recorded state on, every own-cpu lock of `R`
  returns at once on the mark: a syscall, page fault, or tick of `R` returns
  `CpuIdle` (or Idle / Continue / Nothing for the scheduling entries) with no step
  and no change, and its entry state is a recorded state that shows `R` marked,
  so the result specs' `cpu.being_killed` disjunct holds there. `R` then leaves its
  trap path for its idle loop (`kernel_u_trap_divert_step`, a marked Trap cpu to
  Idle).
- Cpu to idle (`kill_process_kill_running_victim_step`): `V.state == RUNNING { R }`,
  `R != cpu_id`, `R` write-locked by `cpu_id` and `being_killed`, and `R.op` not `InStep`; `R` becomes Idle
  with no current process or thread, unmarked and unlocked, and `V`
  becomes `KILLED` with `fp = None` (the IPI drops its FP content); `R` may show nothing under a PCID other than the default one it now runs
  (`kernel_u_cpu_tlbs_noncurrent_dropped`): such a key is marked for a flush. In K the section opens, in its Acquire
  phase, with the maskable running-to-idle IPI and the wait for its acknowledgement, then unmarks `R`
  (`unkill`, the first release of the section), and sets it Idle with no current process or thread
  (`ipi_remote_running_to_idle`, called by `kill_running_victim_cpu_to_idle`). The IPI borrows `R`'s `KernelCallPerm` from
  the cpu object, where it stays because the killer's lock keeps `R` out of
  `InStep` (`cpu_op_wf`, §15), and leaves `R` at `op` Idle; the IPI requires
  `R` marked, Running, and not `InStep`. `R` takes the IPI anywhere outside a
  kernel step, where its interrupt flag is set (user mode, its trap path, its
  idle loop): it loads the default page table with the default PCID and marks
  its next trap exit to divert to `run_idle` instead of `V`. `R` acknowledges
  when it enters its idle loop, after it has left the trap path of the thread
  it ran (`V`'s). Every own-cpu lock of `R` returns at once on the mark, so
  every path of `R` reaches `run_idle` and `R` cannot spin while the killer
  waits. Everything `R` does before it acknowledges lies between the mark
  step and this step's unmark, so it is placed in recorded states that show `R`
  marked. `update_lock_id` moves `R` to the idle
  major (2), and `R` is released inside the step.
- Zombie victim (`kill_process_kill_zombie_victim_step`): `V.state is ZOMBIE` (its
  exit was refused, §17); `V`, on no cpu and no queue, becomes `KILLED` and
  keeps everything else. In K `Thread::zombie_to_killed` runs under the held
  `W(V)` (`kill_zombie_victim`); no other lock is taken.
- Unlink (`kill_process_unlink_step`): `V.state is KILLED`; `V` leaves
  `L.owned_thrds`, `L` absorbs its quota of every size, `V` keeps none, and
  `prog = { L, Walk }`. `V` stays write-held.
- Killed-thread reclaim (`kernel_u_killed_thread_reclaim_step`), one step
  per change, the kernel choosing the thread (R1):
  - each descriptor of `V` that holds an endpoint is cleared, and its
    unlocked endpoint drops `(V, index)` (`kernel_u_killed_thread_descriptor_dropped`;
    the endpoint, 10001, is locked inside the step);
  - when `V` serves a call from `X`: a waiting `X` becomes
    `SCHEDULED { cpu_id }` with `callee_exited_result(X.state)` (EndThread for a
    caller blocked by the page-fault entry, else ErrorIpcCalleeExited) on shard
    `cpu_id` of its container (`kernel_u_killed_thread_caller_woken`), or a
    `DANGLING` `X`, unlocked or write-locked by `cpu_id`, is freed in one step and `V`
    drops its caller (`kernel_u_killed_thread_dead_caller_freed`, refunding as the caller-freed
    step above), preceded, when the 4K cache on `cpu_id` of `X`'s page's
    owner must be drained first, by a step that only write-locks `X`, `V`'s
    recorded caller (`kernel_u_killed_thread_dead_caller_locked`); in K, a waiting `X` is
    locked at 997 and moves to the scheduled-thread major (20001), and a dead
    `X` is locked at 998 with its page, cache, and quota;
  - `V`, which no process lists, leaves the thread map and `C.owned_thrds`, and
    the recipient selected above gains one `quota_4k`. The kill-process path
    uses its variant that credits the killer's process
    (`kernel_u_dangling_thread_reclaimed_refunding_killer_process`) when
    `P`'s container owns the page, otherwise
    `kernel_u_dangling_thread_reclaimed`. In
    K its page (1000) becomes `Free4k` in shard `cpu_id` of its owner's 4K
    allocator cache (10012; the pool, 10015, only drains a full cache in a
    section that stutters); only a foreign-owner refund takes that
    allocator's quota lock (20002). A `DANGLING` `X` has no caller, so the
    reclaim ends with `V`.

**Reclaim** (stage `Walk`; `kill_process_empty_target_pre`: `L` has no
children and no threads)

- Zombie retire (`kill_process_start_retire_zombie_step`): an `L` that is already a
  zombie (§17), whose array is therefore empty, moves to `Retire`.
- Lock table (`kill_process_lock_table_step`): a live `L` write-locks the
  unlocked `PT(L)` only; `prog = Reclaim { flushed: false }`. In K the table's
  stale-CPU set becomes every cpu.
- Hide (`kill_process_hide_table_step`), flush (pre
  `kill_process_flush_step_pre`: `PT(L)` has no user 4K, 2M, or 1G mapping and
  no window lock left), and flushed (`kill_process_record_flush_step`,
  `prog = Reclaim { flushed: true }`) as in §17, with `L` for `P`: one user
  root entry at a time is hidden (`process_pagetable_lowest_l4_hidden`), then one
  `(cpu', L.pcid)` TLB entry at a time becomes empty
  (`kernel_u_cpu_tlb_pcid_flushed`; non-U: that needflush cell, 30001). The
  changed entry belongs to a cpu inside a kernel step or running `L`, or it
  becomes empty under a PCID that is not the PCID of its cpu's current process
  (`kill_process_tlb_flushed_cpus_in_step_or_running`): a cpu not running `L` is
  only marked, and U shows that key empty. An iteration that changes only a
  needflush bit and not U records no step (`kernel_step_boundary_user_view_unchanged`).
- Unown (`kill_process_unown_functions_step`), after the flushed step: as the
  §17 unown step for `L`: `IT(L)`, when present, is write-locked, detached
  from every function of `PT(L).pci_functions`, and drops its DID, whose
  IOTLB domain alone is emptied; every function of the array becomes unowned
  (nothing goes to the killer) and the array empties. The root-table lock is
  taken only when the array is non-empty. A target with neither functions nor
  an IOMMU table takes no step.
- The remaining reclaim steps follow §17 with `L` for `P` and
  `kill_process_reclaim_step_pre` (the stage and `W(PT(L))`) for `reclaim`:
  - Refund (`kill_process_refund_step`, stage `Reclaim { flushed: true }` or
    `Retire`): `P` gains the direct 4K, 2M, or 1G quota owned by `C`;
    an indirect refund still increases its owning container's quota. Before the refunds, K reclaims every non-empty leaf of `PT(L)` as in §17
    (`reclaim_nonempty_leaves`, after the unown step): a RAM leaf's page
    (mapped-page major 10009) returns to shard `cpu_id` of its owner's
    allocator cache of its size (pool only to drain a full cache), an IO leaf
    is removed with no bookkeeping, in atomic sections that change no U state
    and stutter, accumulating the refund in `T`'s pending quota; each refund
    step for a foreign owner takes its allocator quota lock (20002, 20003,
    or 20004); the direct refund uses the held `P` lock. The IOMMU
    leaf steps follow the CPU refunds, then their own refund; there is no IOMMU
    flush step.
  - IOMMU leaf (`kill_process_iommu_leaf_step`): `Reclaim { flushed: true }`;
    one 4K mapping, the one with the least mapped IOVA, leaves `IT(L)`. `IT(L)` has
    no DID (the unown step dropped it, or it had no attached function), so no
    IOTLB domain caches its leaves: in K the present leaf is removed directly
    and its page freed (`reclaim_detached_iommu_4k_page`); in a container
    scope (§19) the leaf is hidden in this step and unmapped afterwards,
    still without a flush.
  - Quota (`kill_process_return_quota_step`): the next size `S` (4K, then 2M, then
    1G) moves the whole `L.quota_S` to `P` when their owning containers
    match, otherwise to `L`'s owning container; it zeroes `L.quota_S` and
    sets `prog = Quota { returned: S }`. Only the foreign-owner branch takes
    the allocator quota lock of size `S` (20002, 20003, or 20004).
  - Unlock table (`kill_process_unlock_table_step`): `Quota { returned: 1G }`,
    `PT(L)` with no user 4K, 2M, or 1G mapping and no window lock, and no 4K
    mapping in `IT(L)`; unlocks both and sets `prog = TablesEmptied`.
- Zombify (`kill_process_zombify_step`): `prog` at `TablesEmptied`, `!L.zombie`;
  `L` becomes a zombie whose `pagetable` and `iommu_table` project as `None`,
  `L.pcid` is pushed onto `C.free_pcids` when `L` was its only live holder,
  and `prog = { L, Retire }`. The non-U counter cell of `L.pcid` (20005) and,
  when `L` is its only holder, the PCID allocator (20006) are taken and
  released inside the step.

**Retire** (stage `Retire`)

- Hold, no step: one section locks `L`'s process page and the object pages
  of `PT(L)` and `IT(L)` (1000) in index order, then `PT(L)` (10004) and
  `IT(L)` (10006). The killer keeps them until the retire step, so no other
  thread changes the tables between the sections below.
- Structure retirement, no step: for `PT(L)` and then `IT(L)`, the killer
  scans the held table for the next table page below the root that links
  nothing (an L1, L2, or L3 table). Each such page takes one section: it
  locks the page (structure-page major 10008, above both table locks) and
  shard `cpu_id` of `C`'s 4K allocator cache (10012; pool 10015 only to
  drain a full cache), unlinks the page from its parent table, returns it to
  the cache, and counts its quota on `T`'s pending counter. Every section
  removes one page, so the scans end. None of these sections changes U: a
  zombie's tables project as `None`, and the page array, caches, and pending
  counters are not in U.
- Refund: after the scans, pending direct quota returns to `P`; indirect
  quota returns to its owning container, using the refund rule above.
- Blocked: unreachable; a zombie's tables map nothing (`process_emptied_tables_wf`, `iommu_table_no_huge_leaf_wf`).
- Retire (`kill_process_retire_step`): pre `Retire`, `L` has no children and
  no threads, `L.zombie`, `L` owns no function, `L.parent is Some`, and `C`
  present; effect: `L` leaves the process map, its parent's `children`, the
  `subtree_set` of every process in `L.uppertree_seq`, and
  `C.owned_prcs`; the actual recipient's `quota_4k` strictly increases:
  `P` for the same owner, otherwise `C`. The spec leaves the amount open;
  `prog = { L.parent, Walk }`. The K quota grows by exactly the 4K pages the
  step frees (`kill_retire_pages`): `L`'s process page, `PT(L)`'s object
  page and root table page, and, when `L` has an IOMMU table, `IT(L)`'s
  object page and root table page (3 or 5); the spec cannot state the amount
  because a zombie's tables project as `None`, so U does not show whether `L`
  had an IOMMU table. In K the step adds the root table
  pages (10008) to the held pages and tables, then locks shard `cpu_id` of
  `C`'s 4K allocator cache (10012; pool 10015 only to drain a full cache)
  and, only for a foreign-owner refund, `C`'s 4K quota (20002), retypes the
  table objects, their root tables,
  and the process back into 4K pages, and returns them to the cache. `L`'s
  lock leaves with the object. When `P` is also `L.parent`, the same process
  update preserves both the removal from `children` and the returned quota;
  deeper victims update the parent's children and `P`'s quota separately.

**Finish** (`kill_process_exit_step_pre`, `kill_process_exit_step`)

- Pre: `W` for `cpu`, `P`, and `T`; `prog == KillProcess { P, Walk }` (the
  walk retired `D`).
- Effect: clears `prog` and unlocks `T`, `P`, and `cpu`. Nothing else
  changes.

Trace (`kill_process_syscall_trace`): enter, the middle steps, then finish;
`2 <= len`, with no numeric upper bound. A stutter leaves an empty trace,
`post == pre`, and no lock held.

Stutters (in this order): CpuIdle (cpu not Running or killed), ProcessKilled (`P`),
ThreadKilled, InvalidChild (`child_index >= P.children.len()`),
ProcessKilled (`D` marked in the entry state; once `P` is write-held, its
child cannot be marked by another killer, `process_kill_mark_wf`).

Trusted primitives (external_body; authorized TCB): `RwLock::mark_kill`
(marks a write-held object for its killer; requires the Release phase), `CpuLockedArray::unkill` (clears
the mark of a cpu the killer still write-holds; requires the Acquire phase, so it
is the first release of its section and never shares a section with the mark: the
marked cpu reads the mark without its lock, and every state in which it reads it
is then a recorded state; no other object type is ever unmarked), the kill-aware `CpuLockedArray` lock operations
(`wlock_unless_killed`, `wunlock`, `mark_kill`, and the own-cpu variants
`wlock_unless_killed_cli` / `wunlock_sti` used by `wlock_own_cpu` /
`wunlock_own_cpu`),
`ipi_remote_running_to_idle_raw` under
`CpuLockedArray::ipi_remote_running_to_idle` (a maskable IPI, taken anywhere
outside a kernel step, makes the remote cpu load the default page table and
divert its next trap exit to the idle loop; the remote cpu acknowledges when it
enters its idle loop, after it has left the trap path of the thread it ran; it borrows the
target's `KernelCallPerm` and leaves its `op` at Idle; the killer spins for
the acknowledgement; it requires the Acquire phase, so it opens the section
that unmarks the cpu and never shares a section with the mark. The wait is not
modelled as a lock: the target cpu lock is write-held and marked by the killer and
the target is not `InStep`, so every path of the target that would lock its own
cpu returns at once and it reaches its idle loop; `deadlockfree/src/lib.rs` (on
`proofs`) lists the acknowledgement as trusted), `page_map_to_page_perm` (an unlinked
table page is a 4K page again),
`retype_pagetable_rwlock_to_4k_page_perms` (a page table whose only table
page is its root becomes its object page and root page), and
`retype_process_rwlock_to_4k_page_perm` (a killed, empty process becomes its
4K page).

Differences: the two listed earlier no longer hold. Every step that acquires a
U-visible object states `Unlocked` for it (R3, R4): enter for the cpu, `P`, `T`
and `D`, mark child for `L.children[0]`, mark thread for `V`, dequeue endpoint
for `E`, mark cpu for `R` (with `R.op` not `InStep`), lock table for `PT(L)`,
unown for `IT(L)`; cpu to idle states `R` write-locked by `cpu_id` and marked.
The descriptor and cut steps of a waiting victim and the killed-thread reclaim
steps admit a `V` or dead caller already write-locked by `cpu_id` from an
earlier step of the same kill. The retire scan cannot block: a zombie's tables
map nothing (`process_emptied_tables_wf`: no user leaf of any size, RAM or IO,
no resolving user root entry, no IOMMU 4K leaf, and an empty PCI function
array), and the scan loop ends when no table page is left
(`syscall_kill_process_retire_pages.rs`).

## 19. kill_container — lock, enter, walk, process, cpus, pages, retire steps, finish

Status: implemented, including the container walk, the process kill of each
emptied container (the §18 middle steps in a container scope), the root
retire, and the Cpus, Pages, and Retire stages. No `TODO` remains in
`syscall_kill_container/`. Verified, including R9 and R10: the first step is the container lock step, the killer's
container is released first in the finish section, and a rejection after the lock step records the lock and release
steps. On branch `proofs` its own steps and the reused §18 process kill steps have noninterference labels (below).

- Arguments: `child_index` (boot `NR_KILL_CONTAINER`). The running thread `T`
  of `cpu_id`, in container `C = cpu.owning_ctn`, kills
  `D = C.children[child_index]` and every container below it, one subtree at
  a time, depth first and bottom up. Any thread of `C` may kill a direct
  child container. The trap layer checks nothing.
- Result: Success unless the call stutters (`kill_container_syscall_result`);
  the killer keeps running. After Success no container of the subtree is
  left: their processes and threads are gone as in §18, their cpus and free
  pages belong to `C`, and their kernel-object pages are free pages of `C`.
- U locks retained from enter to finish: `cpu` (major 1), `C` (101), `P`
  (105), and `T` (106). Each marked container stays write-held from the step
  that marks it to its retire step; these containers form the chain from `D`
  down to the target `L`, and the parent of each is the previous chain
  container or `C`, both write-held (`container_kill_mark_wf`). While `L` is
  in its Process stage, its marked processes, threads, and tables are held as
  in §18. From the cpus step to the retire step the killer also write-holds
  `L`'s marked cpu set (`CS(L)`, `cpu_set_killed`). A marked container,
  process, or cpu set reports the minimal lock id (major 0). `C` is
  write-held for the whole kill (unlike §18).
- Non-U: the locks of the process stage as in §18; in each move-cpu step,
  `L`'s request cell for the moved cpu (104) and `C`'s cpu set (10010); from
  the Pages stage's first section until after its retire-stage step, `L`'s 4K
  and 2M allocator caches on every cpu (10012, 10013) and the 4K, 2M and 1G
  global pools and quotas of both `L`'s and `C`'s allocators (4K and 2M pools
  10015, 10016; quotas 20002, 20003); inside the retire step, `L`'s request cells (104), its 4096
  PCID counter cells (20005) and its PCID allocator (20006, all gone with `L`
  after the step), its five 4K object pages and two 2M object heads (1000),
  its scheduler shards (10011), its 4K, 2M, and 1G caches (10012–10014), the
  4K and 2M pools and quotas of `L` and `C`, `L`'s 1G pool and quota (10017,
  20004), and the merged tails of both 2M heads (30000).
- Lock order: `cpu`, `C`, `P`, `T`, then the marked chain at the sunk id;
  the process stage follows §18. Containers, request cells, and non-Off cpus
  carry their container's depth in the lock id, compared before the major, so
  they follow the killer's own locks; cpu sets, scheduler shards, allocator
  locks, PCID counter cells, and PCID allocators carry none, and same-size allocator
  locks of `L` and `C` are taken in address order (`*_ordered`). A move-cpu
  step locks an Idle cpu (major 2), then the cell and `C`'s set; an Off cpu
  is locked last (`wlock_off_cpu`, 30002) after the cell and the set. The
  Pages stage locks `L`'s 4K and then 2M caches in cpu order, then the 4K and
  2M pools, then the 4K and 2M quotas. The retire step locks the cells in cpu
  order, the object pages in index order, the shards, the 4K, 2M, and 1G
  caches in cpu order, the pools, the quotas, the PCID counter cells in PCID
  order, the PCID allocator, then the tails.
  It never locks `L`'s parent, which is already write-held.
- Progress: `KillContainer { ctn_ptr: L, stage }`. Enter records
  `{ D, Walk }`; mark child moves to `{ child, Walk }`; mark root records
  `{ L, Process { prc_ptr: R, stage: Walk } }`, and the §18 steps then move
  only the inner `{ prc_ptr, stage }` (`kill_process_progress_at`); the root retire
  step returns to `{ L, Walk }`; the cpus step records `Cpus`, the pages step
  `Pages`, the retire-stage step `Retire`, and the retire step moves to
  `{ L.parent, Walk }`. Finish needs `{ C, Walk }`.
- Derivation: every step reads `C`, `P`, and `T` from `cpu` under `W(cpu)`.
  `L` and the process target are recorded in `prog` (R2). `W(L)` keeps
  `L.children[0]`, `L.root_prc`, `L.owned_prcs`, and `L.parent`
  stable. The walk reads these lists live at each step; it keeps no snapshot
  of `owned_prcs` (§9).
- Middle steps (`kill_container_middle_step`) are either a §18 middle step,
  whose `kill_process_middle_step_pre` additionally requires the recorded container
  present and write-held, or one of the container steps below, which require
  `kill_container_middle_step_pre`: `W` for `cpu`, `C`, `P`, and `T`,
  `prog is KillContainer`, `L` present, `W(L)`, and `L.being_killed`.

**Enter** (`kill_container_enter_step_pre`, `kill_container_enter_step`)

- Pre: `cpu_and_container_held` (R10), `index_valid(cpu_id)`, `cpu.state is Running`, `prog is None`,
  `thr.owning_prc == P`, `thr.state == RUNNING { cpu_id }`, `!C.being_killed`,
  `!P.being_killed`, `!thr.being_killed`; `Unlocked` for `P` and `T`;
  `child_index < C.children.len()`, `D` present, `Unlocked(D)`, and `!D.being_killed`.
  `C.zombie` is not checked.
- Effect: write-locks `P` and `T`; marks `D` (`being_killed`) and
  write-locks it; `prog = KillContainer { D, Walk }`. In K, `C` was taken in the
  first section with `wlock_own_container_and_end_step`, and `D` is taken with
  `try_wlock_container_and_mark_kill`, whose id sinks once it is marked; a
  live container always owns a root process.

**Walk** (stage `Walk`)

- Mark child (`kill_container_mark_child_step`): pre `L.children`
  non-empty and `Unlocked(L.children[0])`; effect: marks and write-locks `L.children[0]` and records
  `{ L.children[0], Walk }`. A child of the write-held `L` carries no other
  killer's mark (`container_kill_mark_wf`).
- Mark root (`kill_container_mark_root_step`): pre `L.children` empty,
  `L.owned_prcs` non-empty, and `Unlocked(L.root_prc)`; effect: marks and write-locks
  `R = L.root_prc` and records `Process { R, Walk }`. A root has no
  parent; its container carries the same mark (`process_kill_mark_wf`).
- Cpus (`kill_container_mark_cpu_set_step`): pre `L.children` empty,
  `L.owned_prcs` empty, and `Unlocked(CS(L))`; effect: `CS(L)` becomes write-locked and
  `cpu_set_killed`, and `prog = { L, Cpus }`. In K,
  `wlock_cpu_set_and_mark_kill` marks the set for the same killer
  (`cpu_set_kill_mark_wf`). By then `L` owns no thread
  (`container_without_children_and_processes_owns_no_threads`).

**Process** (stage `Process { prc_ptr: Q, stage }`)

- The §18 walk, thread, and reclaim steps run on the processes of `L`, with
  `L` in place of `C` for the quota, PCID, and process-set changes:
  `kill_process_return_quota_step` and `kill_process_zombify_step` return quota and
  the PCID to `L`, and `kill_process_retire_step` retires a non-root process
  into `L.quota_4k`. The unown step leaves each killed process's PCI
  functions unowned. Waiting victims, marked threads, cpus to idle, and the
  killed-thread reclaim (including the free of a `DANGLING` caller)
  are those of §18; a call never crosses containers (`thread_caller_callee_wf`
  states `caller.owning_ctn == callee.owning_ctn`), so every
  dangling caller in `L` is freed by this walk.
  Endpoints have no stage of their own: every holder of an endpoint lives in
  its owner's subtree, so each one `L` owns is freed when its last
  descriptor is dropped.
- Refunds: in a container scope each freed 4K page, CPU or IOMMU leaf and
  unlinked structure page alike, is credited to the container that owns it
  (in `L` or `L.uppertree_seq`) in its own refund step
  (`kernel_u_container_quota_4k_increased`), not through `T`'s pending
  counter.
- TLB stale-window ledger: each page table carries `window_stale_cpus`, a
  map from a 2M window `(L2 page, L2 index)` to the cpus that may still hold
  translations of a leaf cleared in it. The leaf step clears the present bit
  and records every cpu for that window (`WindowStaleUpdate::Set`). The
  flush stage then visits each cpu `c` in order, one flush step each: it
  handles `(c, Q.pcid)` under `c`'s needflush cell (30001) as in §18 and
  drops `c` from every record (`RemoveCpu { cpu_id: c }`); after the last
  cpu, `ClearEmpty` deletes the empty records. The ledger is therefore empty
  before any cleared entry is removed and its page refunded; it is ghost and
  not in U. `pagetable_window_stale_cpus_only_when_locked`
  allows a record on a table that is not write-held only for a locked
  window.
- Root retire (`kill_container_retire_root_step`): pre stage
  `Process { R, Retire }`, `R` with no children or threads,
  `R.zombie`, `R.parent is None`, and `R.owning_ctn == L`; effect: `R`
  leaves the process map and `L.owned_prcs`, `L.zombie` becomes false,
  `L.quota_4k` grows by an amount the spec leaves open, and
  `prog = { L, Walk }`. In K the hold and structure-page sections of §18 run
  first (structure pages credited per page, as above); the step then returns
  `R`'s process page and its tables' object and root pages to shard `cpu_id`
  of `L`'s 4K allocator cache (drained first when full) under `L`'s 4K
  quota.

**Cpus** (stage `Cpus`)

- Move cpu (`kill_container_move_cpu_step`): exactly one cpu of `L`, Idle or
  Off and unlocked, gets `owning_ctn = C` and keeps its state;
  `L.cpu_offline_requests` drops that cpu. In K the killer scans `CS(L)` in
  cpu order; an Idle cpu moves to `C`'s set
  (`transfer_idle_cpu_to_container`) and an Off cpu to a closed slot of
  `C`'s set (`transfer_off_cpu_to_container`, `insert_off`), with `C`'s
  depth; `L`'s request cell is cleared, and the cpu, the cell, and `C`'s set
  are released inside the step. No cpu of `L` is Running: `L` has no thread
  left. No cpu changes state: an Off cpu stays Off in `C` and an Idle cpu
  stays Idle in `C`; the `cpu_online` path is not used. When the moved cpu is
  not Off, the killer sends it the wake-up IPI in the step's Release phase,
  while it write-holds that cpu (`ipi_wake_for_work`; no U change), since `C`'s
  shard for it may hold threads and it may be halted; the cpu's own check
  takes its cpu lock first, so it looks either before the move or after it.
  An Off cpu needs no IPI: its halt ends with the IPI of `cpu_online`.
- Pages (`kill_container_start_pages_step`): pre no cpu of the array is owned by
  `L`; effect: `prog = { L, Pages }`.

**Pages** (stage `Pages`)

- Drain, no step: after locking (Non-U above), the killer moves every page of
  `L`'s 4K and then 2M caches on every cpu into `L`'s global pools, one page
  per section; none changes U.
- Move page (`kill_container_move_page_step`, size 4K or 2M): one free page
  of `L`'s global pool moves to `C`'s global pool of the same size; its 4K
  pages (1 or 512) leave `L.owned_pgs` and join `C.owned_pgs`, and one
  page of quota of that size moves from `L` to `C`. After the 4K and 2M pools,
  the code moves each page of `L`'s 1G pool the same way, one step per page
  (`kill_container_pages_move_1g`, size 1G).
- Retire stage (`kill_container_start_retire_step`): pre `L.quota_4k`,
  `L.quota_2m`, and `L.quota_1g` all zero; effect: `prog = { L, Retire }`.
  In K the killer first sets `L`'s ghost flag `retire_ready`
  (`container_kill_retire_wf`: a retire-ready container is marked, has no
  child, subtree, process, thread, or indirect thread, and its three
  allocators hold no quota; that they cache no page follows from the quota
  sums, `container_kill_retire_wf_caches_at`), then releases the allocator
  locks in a section that stutters. The flag is K-only and carries these
  facts across the step boundary.

**Retire** (stage `Retire`)

- Retire (`kill_container_retire_step`): pre `L` has no children and no
  processes, `L.parent is Some` and present, and `C != L`; effect: `L` leaves
  the container map, its parent's `children`, and the `subtree_set` of every
  container in `L.uppertree_seq`; `C.owned_pgs` gains `L.owned_pgs`;
  `C.quota_4k` grows by 5 and `C.quota_2m` by 2 (`owner.quota_4k + 5 ==
  quota_4k`, `owner.quota_2m + 2 == quota_2m`);
  `prog = { L.parent, Walk }`. In K the step takes the locks above, unlinks
  `L` from its parent (which returns `L`'s list node), retires `L` with its
  request table, its PCID allocator with its counter table, scheduler, `CS(L)`, and its 4K, 2M, and
  1G allocators (all empty), returns their five 4K object pages to `C`'s 4K
  global pool and the two 2M heads (container and PCID allocator) with their
  merged tails to `C`'s 2M global pool, raises `C`'s 4K and 2M allocator
  quotas by the pages returned, and releases every lock taken for `L`. `L`'s
  lock and `CS(L)`'s leave with the objects. `page_object_owner_wf` shows that
  the pages `L` owns at this point are exactly these object pages and tails,
  and no page `L` owns is mapped, so no page-array scan is needed.

**Finish** (`kill_container_exit_step_pre`, `kill_container_exit_step`)

- Pre: `W` for `cpu`, `C`, `P`, and `T`; `prog == KillContainer { C, Walk }`
  (the walk retired `D`).
- Effect: clears `prog` and unlocks `T`, `P`, `C`, and `cpu`. Nothing else
  changes.

Trace (`kill_container_syscall_trace`): the container lock step, enter, the middle steps, then finish;
`3 <= len`, with no numeric upper bound on `main`. A rejection at the cpu or at `C` leaves an empty trace and
`post == pre`; a rejection after the lock step records the lock and release steps. The partial trace is
`kill_partial_trace` with `KillCall::Container { child_idx }`.

Result (in this order, `kill_container_syscall_result(pre, mid, ..)`): CpuIdle (cpu not Running or killed),
ContainerKilled (`C`), ContainerLockOrderConflict (`C`, R9) on the state at entry; ProcessKilled
(`P`), ThreadKilled, InvalidChild
(`child_index >= C.children.len()`), ContainerKilled (`D` marked) on `mid`, the state the second section starts
from.

Invariants the kill relies on: `container_kill_mark_wf`,
`process_kill_mark_wf` (root branch), and `cpu_set_kill_mark_wf` for the
marks; `container_kill_retire_wf` for the Pages→Retire facts;
`thread_caller_callee_wf` (a `DANGLING` thread's callee lies in its
container) and `process_thread_wf` (a `KILLED` thread back on its process
node is marked, so an unmarked thread off its process's list is
`DANGLING`), through the lemma
`container_without_children_and_processes_owns_no_threads`, for "no thread
left"; `page_object_owner_wf` for the retired pages;
`pagetable_window_stale_cpus_only_when_locked`, `process_emptied_tables_wf`,
and `iommu_table_no_huge_leaf_wf` for the table reclaim and retire as in §18.

Trusted primitives (external_body; authorized TCB): those of §18, with
`RwLock::try_wlock_and_mark_kill` also marking containers and cpu sets, and
the inverse retypes of the Retire step in `src/proc/process_util_t.rs`:
`retype_container_rwlock_to_2m_page_perm` (the container and its request
table become their 2M page), `retype_pcid_allocator_rwlock_to_2m_page_perm`,
`retype_cpu_set_rwlock_to_4k_page_perm`, `retype_scheduler_to_4k_page_perm`,
and `retype_allocator_to_4k_page_perm` (4K, 2M, and 1G). Each requires the
object already out of its map and every lock of it held by the killer.

Noninterference: the eleven kill_container steps (Enter, MarkChild,
MarkRoot, RetireRoot, Cpus, MoveCpu, Pages, MovePage, RetireStage, Retire,
Finish) have `StepLabel`s in `noninterference/src/theorem.rs` and are proved
in `noninterference/src/ni_kill_container.rs` (run #33949, 145 verified, 0
errors, before the later changes). The §18 process kill steps that the Process
stage reuses are covered by the `KillProcess*` labels: their precondition
`kill_process_middle_step_pre` accepts a `KillContainer` progress in stage
`Process`. kill_process and thread_exit have their own `StepLabel`s, proved in
`ni_kill_process.rs`, `ni_kill_empty.rs` and `ni_thread_exit.rs` (run #34469,
before anchor DIDs). The anchor-DID migration (§15) removed
`KillProcessIommuFlush` and `ThreadExitIommuFlush`, kept the IOMMU leaf
labels, and re-proved them (Batch 3, noninterference run #34165).

Differences:

1. The move-cpu step takes and releases `C`'s cpu set `CS(C)` inside its
   section (`syscall_kill_container_cpus.rs`), and its pre does not state
   `Unlocked(CS(C))`; `CS` is U-visible (R5), but the Non-U list above names it
   (10010). The move-cpu step does state `Unlocked` for the moved cpu.
2. The root retire step leaves the increase of `L.quota_4k` open
   (`quota_4k` only grows); the retire step states it exactly (+5 4K and +2
   2M to `C`). §18's retire step also leaves its increase open (3 or 5 in K).
3. The killer's wait for the acknowledgement of a cpu forced to idle is not
   modeled as a lock (§18, trusted primitives).


## 20. merge_2m — convert free physical blocks

Status: implemented and verified (crate `veriflat_syscall_merge_2m`);
noninterference label `Merge2m` (branch `proofs`). No review against §2 and no
verification run number is recorded here.

`merge_2m(n)` operates on the current thread's owning container. It rejects
overflow in `512 * n` with `Error` and insufficient thread 4K quota with
`ErrorNoQuota`. For a valid running caller, zero returns `SuccessUsize { value: 0 }`. It never borrows
allocator quota or falls back to a different container.

The CPU and current thread remain write-locked. All container 4K caches, the
4K pool, and the destination 2M pool are frozen throughout the scan. Eligible
blocks are complete, aligned 512-page blocks in that frozen free-page union;
the scan visits them in ascending physical-address order and converts
`m = min(n, C)` blocks, where `C` is the number of eligible blocks. A partial
request returns `SuccessUsize { value: m }`, including when `m` is zero.

Each block exchanges 512 current-thread 4K quota for one current-thread 2M
quota and changes total free counts by -512 and +1 respectively. Allocator
quotas, other threads' quotas, and pending quota are preserved by each of this
operation's own conversions; this does not restrict environment interference
between recorded steps. The physical
completeness guarantee belongs to K. U records the actual quota exchange and
result; it does not infer fragmentation or a deterministic result from its
entry state. Noninterference concerns labeled steps with their concrete
converted counts, rather than deterministic output consistency from U alone.

## 21. split_2m — split free physical blocks

Status: implemented and verified (crate `veriflat_syscall_split_2m`);
noninterference label `Split2m` (branch `proofs`). No review against §2 and no
verification run number is recorded here.

`split_2m(n)` converts exactly `n` free 2M blocks owned by the current thread's
container into 512 free 4K pages each. It rejects `n > usize::MAX / 512` with
`Error`, follows the ordinary CPU and current-thread killed checks, and returns
`ErrorNoQuota` when the current thread has fewer than `n` units of 2M quota.
A valid zero request succeeds with count zero without freezing allocators.
A successful request returns `SuccessUsize { value: n }`; free 2M quota ensures
that no fragmentation-dependent partial result is needed.

The CPU and thread remain write-locked. All container 2M caches are acquired
in increasing CPU order, followed by the destination 4K pool and the ordered
2M pool. These source locks remain held across the syscall. Each selected
block's 512 page locks are acquired in increasing address order and released
after its conversion. Every block exchanges one current-thread 2M quota for
512 current-thread 4K quota and puts the resulting pages into the 4K global
pool. Allocator quotas and other threads' quotas are preserved.

U records one quota-exchange step per block. The boundary between blocks
releases and reacquires the kernel view while preserving the held sources.
The final block's step includes source thaw and thread and CPU unlock. Zero
and error results record no business steps.
