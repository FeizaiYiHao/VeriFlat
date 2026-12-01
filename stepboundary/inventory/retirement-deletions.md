# Process and container deletion boundaries

`git grep -nE '\.(ctn_mp|prc_mp)\.(remove_with_perm|take)\(' -- src boot`
finds one direct remove for each map. The process removal is in
`src/proc/process_util_t.rs`; its two call sites are the nonroot process unlink
and the root unlink during container kill. The container removal is in
`syscall_kill_container_retire_objects.rs`; its sole caller is the container
retirement detach helper. That helper itself has a single caller, the retirement
commit. Boot and standalone thread exit have no call to either deletion.

## Raw contracts and §7

- Process. Let A write-hold the retiring process P, and let B be a distinct
  aligned observer write-holding P's page table T. The raw process-removal
  contract accepts A's process hold and does not require A to hold T. The
  contracted transition removes P while retaining T. The page-table observer
  therefore loses the process owner entry required by
  `held_owner_rodata_unchanged`. The theorem
  `removing_a_process_whose_table_is_held_by_an_observer_breaks_owner_rodata`
  executes the raw helper under this condition. The generic map deletion has
  the matching conditional negative
  `prc_mp_remove_with_perm_loses_peer_table_owner`.
- Container. Let A write-hold C, and let B write-hold an unmerged page Q whose
  owner is C. The raw locked-map operation accepts A's write hold without
  inspecting Q. After C leaves the map, B's otherwise unchanged page lacks
  the owner entry required by the page clause of `held_owner_rodata_unchanged`.
  The theorem `ctn_mp_remove_with_perm_loses_peer_page_owner` executes this
  raw map removal and checks the failure of the page-owner conjunct of R.

These are conditional negatives derived from the actual called contracts.
They do not construct a complete reachable two-thread kernel state satisfying
all invariant and production caller premises. The intermediate states of these
raw cuts also need not have `KernelK::inv` and therefore are not independently
eligible for the section-level framing theorem F.

## Production guards

Both process unlink callers match an actor-owned page-table write permission
before the removal. An exclusive write rules out B's hold on T. The empty
owned-thread list and the entry process/thread invariant exclude every
non-dangling thread naming P. A dangling thread has no process owner
preservation obligation. Process unlink does not remove any container. The raw
`remove_process_and_reclaim_4k_page_perm` operation directly proves guarded R
on its own old and final states. The guard is reflexive R, absence of a
non-dangling dependent thread, and the exclusive page-table write. Both
unlink callers check these facts at the live call using their invariant
entry and tracked table token. Each calls this helper, whose single K mutation is
`prc_mp.remove_with_perm`; the retype consumes the removed object and updates
the local context.

Container retirement requires a marked childless target with no owned
processes, direct threads, or indirect threads. The container/process and
container/thread invariants then exclude every held process and thread
dependency on C, including recorded upper container sequences. The actual
commit requires the target CPU set to be empty. The retirement page accounting
classifies the remaining nonmerged pages owned by C as the five 4K object
pages and two 2M heads, all of which have the actor's write lock. The detached
state still has those pages; the fill transfers their owner before unlock.
Consequently the raw observer condition is unavailable in that path.
The `retired_container_remove_with_perm_implies_other_threads_holdings_kept`
fixture uses these actual owner and writer facts and invokes the raw
container-map removal directly. The real container-object helper proves R immediately after this raw
map removal and exports that exact cut using its final container map
and the otherwise unchanged input K. The detach caller checks reflexive R,
process/thread exclusion, and owner-page writer coverage after unlink and
page-list transfer, before it calls the helper. The distinct
`cpu_offline_mp_remove_with_perm_carries_holdings` fixture invokes the raw
offline-flag-map removal with its nested flag-lock guard. The real detach
and fill operations use their verified old/final contracts. The detach
retains the page array, so the actor ownership supplied by the earlier
page-permit producer remains available when checking the next operation.

## Initialization

`finish_init_from_boot` consumes component representations by value and
assembles a fresh `KernelK`, then installs it through an uninitialized
`PointsTo<KernelK>`. Its root setup mutates local maps and the boot glue fills
unpublished backing storage, including the static BAR table and lock-cell
arrays. The boot glue supplies tracked CPU register, CPU-operation and kernel-call
permissions before publication. Bootstrap contexts have empty lock maps
and no aligned runtime peer at this point. The boot CPU calls initialization before bringing up the APs and
before entering the first thread. An AP enters its modeled Off wait after
initialization. These construction writes have no prior initialized invariant
kernel on which another kernel thread could have an aligned observer context.
An artificial requirement to compare arbitrary pre/post representations of a
boot constructor would be outside the thread-section premise of the original
goal.
