# Kernel objects and their lock ids

`LockId { ctn_owner, prc_owner, major, minor }` (`src/define/lock_id.rs`).
Equality is structural. Order is lexicographic over the four fields: owner
components first, then the major, then the minor (lexicographic, a strict
prefix first). `LockOwnerId` is `Min | Some(depth) | None`, ordered
`Min < Some(small) < … < Some(big) < None`; there is no wildcard.

- `Min`: a killer-marked object (`(Min, Min, KILLED_LOCK_MAJOR = 0, minor)`),
  or the owner a killer requests when marking a deeper container.
- `Some(depth)`: a concrete container or process depth.
- `None`: the object intentionally has no owner component and sorts after
  every owned object of the same prefix. It is not a fallback.

Each component comes from an `OwnerSource` of the lock's read-only data:
`Payload` (the payload's own owner, the default for `ROT = ()`), `Fixed(owner)`
(read-only data's fixed owner), or `Dynamic` (the concrete owner recorded by
the current dynamic write acquisition, `None` otherwise). `Dynamic` is an
acquisition policy, never an owner value. A marked object reports `Min` for
both components regardless of source.

## Dynamic container lock
Only the container's process component is `Dynamic`. A write acquisition
requests a concrete owner `r`; under the lock guard: a kill record wins
(`Killed`); a live holder with recorded owner `h < r` returns `DepthConflict`
at once; a holder with `h >= r` is waited for and rechecked; a free lock is
acquired and records `LockControl::WriteOwner(r)`; unlock clears it.
Other cpus read the recorded owner without the lock and decide on it, so both
writes are commit points: the successful acquisition ends the caller's
Acquire phase (`dynamic_wlock_ensures`), and `dynamic_wunlock` requires the
Acquire phase, so the release is the first release of its section and never
in the section that acquired. Every hold therefore spans a step boundary and
is visible in U (`SystemCalls.md` R9, R10).
Ordinary container-locking syscalls request the caller's current process
depth and stutter with `ErrorContainerLockOrderConflict` (ABI index 49) on a
conflict. Marking a deeper container requests `Min`. A newly created child
container is published write-held with `Some(0)`. `ContainerU` projects the
recorded owner as `write_owner`. Container locks have no read-lock
path: `rlock`, `runlock`, and `downgrade` refuse read-only data whose owner
source is `Dynamic`.

## Owners by object
| Object | Container | Process | Major | Minor |
|---|---|---|---|---|
| Container | `Some(self.depth)` | dynamic owner, else `None` | 101 | addr |
| CPU offline request cell | `Some(container depth)` | `None` | 104 | family minor |
| Process | `Some(container depth)` | `Some(self.depth)` | 105 | addr |
| Thread, RUNNING | `Some(container depth)` | `Some(process depth)` | by state | addr |
| Thread, unmarked KILLED | `Some(container depth)` | `None` | by state | addr |
| Thread, WAITING_REPLY | `None` | `None` | 997 | `call_depth` zeros, then 1, then addr |
| Thread, DANGLING | `None` | `None` | 998 | `call_depth` zeros, then 1, then addr |
| Thread, other states | `None` | `None` | by state | addr |
| CPU, Running/Idle | `Some(container depth)` | `Some(process depth)` if it has a current process, else `None` | 1 / 2 | cpu id |
| CPU, Off | `None` | `None` | 30002 | cpu id |
| Page table, page-table window, IOMMU table, IOMMU root table | `None` | `None` | 10004 / 10007 / 10006 / 10005 | addr; window: (root, L4, L3, L2 index); root table: table base |
| Endpoint, physical page, CPU set, scheduler shard, allocator quota/cache/pool, PCID counter (20005, minor PCID), PCID allocator (20006), PCID needflush | `None` | `None` | family major | family minor |

Any of these objects that a killer has marked reports
`(Min, Min, KILLED_LOCK_MAJOR, minor)` instead; a marked thread's minor is
its bare address.

## Threads waiting for a reply
A thread waiting for a reply has major 997 (`WAITING_REPLY`) or 998
(`DANGLING`, a dead thread), both below the allocated pages (1000) and the
endpoints (10001); an endpoint waiter stays at 10003. Either puts
`call_depth_lock_rank(call_depth)`, `call_depth` zeros and then 1, in front
of its address (`Thread::lock_minor_prefix`); every other object has an
empty prefix (`ranked_lock_minor`). A thread has a caller exactly when its
call depth is not 0, and a `DANGLING` thread has none, so its depth is 0. A
callee is one level below a live caller and at least one level below a
dangling one (`thread_caller_callee_wf`), so a deeper thread orders below
its caller: the two minors first differ where the deeper one still has a 0
and the other has its 1. A marked thread keeps the bare address, because
its killer changes its state under the sunk id. A thread's call depth
changes only while it is write-held: a call sets the callee's to its
caller's plus one, and every cut from a caller (reply, wake, the free of a
dead caller, the kill of a thread waiting for a reply) resets it to 0. Of
the cut threads only the kill victim waits for a reply; its id moves under
the killer's hold (`update_lock_id`), to depth 0 and then to 998 when it
becomes `DANGLING`.

The kill of a thread `V` waiting for a reply holds `V` at
`(None, None, 997, rank(depth(V)) ++ [V])` and, in that order, locks the
endpoints of `V`'s descriptors (10001), each in its own step, then `V`'s
caller `X` (`wlock_kill_victim_caller`): a live `X` at
`(None, None, 997, rank(depth(X)) ++ [X])` with `depth(X) < depth(V)`,
where owners and major are equal and the minor puts `X` above `V`, or a
dead `X` at major 998, above `V` whatever the depths. A dead `X` is then
freed with its page (1000), the 4K cache, and the quota of the page's owner
in the same section, so its id never moves. `wlock_page` and
`wlock_endpoint` admit a held thread waiting for a reply when the order
holds. Every other lock of a thread waiting for a reply is ordered by
owners: a running or marked callee (owned, or `Min`) locks its caller, and
then a dead caller's page, cache, and quota; a killer locks the victim while
it holds only owned and marked locks.

The IOMMU table write lock is also the IOTLB dirty marker: while it is held,
the table's DID domain may cache hidden leaves; the holder empties that
domain before it removes them, and a table without a DID needs no flush.
Every change of a table's DID holds the root-table lock (10005) and then the
table's write lock (10006).
