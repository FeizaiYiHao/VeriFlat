# U gaps: clauses U lacks that K guarantees

Cited by `src/world.rs`, `src/lib.rs`, and the family files whose restrictions or hypotheses it lists.

The original list lived in a session scratch directory and was lost; it was never committed (no commit of any branch
adds a file named `*u_gaps*`). This file is rebuilt from the live code, the commit messages of 694811ea, 3de11e80 and
1aa7194c, and the project's own notes of 2026-11-13 to 2026-11-20. Paths below are relative to the repository root.

A gap is a fact K establishes that the U step specs do not state. The crate handles an open gap in one of two ways:

- a **restriction**: a clause of `world_post_allowed(u, u2, l, d)` (`src/world.rs`; until round 32 also of
  `world_allowed(u, l, d)`, now gone), so world behaviours take no step that violates it; or
- a **hypothesis**: a premise of a theorem.

Numbers follow the original list. Entries whose content cannot be recovered are listed as such.

## Open

| # | Name and form | U spec | What K guarantees, and where | Handling |
|---|---|---|---|---|
| G26 (share directory room) | `share_directory_room` (`src/family_share_caller.rs`), on a step and its successor (`world_post_allowed` in `src/world.rs`): a directory step of a pager or a pages rendezvous that leaves a 2M window of its target range missing leaves its payer (the pager's caller, the rendezvous receiver) 4K quota | `share_4k_directory_step_pre` (`map_4k/share_mapping_4k_spec.rs:126`) needs one quota of the payer for these origins (`share_4k_directory_pre_at`: `quota_4k > 0`) and states neither that a target window is missing nor that the page it installs leads to one (unlike `mmap_4k_directory_step`, which requires a missing window, an L3 or non-repeated L4 level, and a new window of the range). U therefore admits directory steps that spend the payer's quota without adding a window, after which the sharer, still write-holding its target, has no enabled step | [inferred, from `syscall_ipc_share_caller_4k_fill.rs` and `syscall_ipc_pages_fill.rs`] the fill checks `quota_4k >= 3 * len` when a table page is missing and then fills page by page, at most three directory pages (L3, L2, L1) per page; while it works on page `i`, a missing window belongs to page `i` (whose L2 page is not yet installed, so at most one of its directory pages is spent) or to a later page, which leaves at least `3 * (len - i) - 1 >= 2` quota | Restriction on world steps (`world_post_allowed`). Kernel-side attempt 2026-12-01 failed the cost gate (`install_missing_mmap_4k_l3_l2_directories` rlimit +198%); patch kept outside the repository |

| G36 (container pages backing) | `kc_pages_backed` (`src/kill_container.rs`), part of `kc_allowed` in `world_post_allowed` (`src/world.rs`): a container killer at stage `Pages` whose target still has 4K, 2M, or 1G quota finds at least 1, 512, or 512 * 512 pages in the target's `owned_pages` | `kill_container_move_page_step` (`syscall_kill_container/syscall_kill_container_spec.rs:237`) moves a set of exactly 1, 512, or 512 * 512 pages out of `target.owned_pages` (`moved.len() == ...`, `kept.subset_of(target.owned_pages)`) for one unit of quota, and `kill_container_retire_stage_step` (`:267`) needs all three quotas zero. No U fact relates a container's quota to its owned pages, so U admits a target with quota and too few pages, which has no enabled step | [inferred] the kernel moves pages out of the container's free-page pools (`syscall_kill_container_pages*.rs`), whose page count backs the quota (`container_process_allocator_quota_*_wf`; `kernel_inv_implies_container_allocator_2m_quota_bounded`, `free_4k_page/kill_container_quota_fold.rs:44`: quota `<=` total free pages) | Restriction on world states (every step's start state) |
| G37 (container retire room) | `kc_retire_room` (`src/kill_container.rs`), part of `kc_allowed`: a container killer at stage `Retire` has `quota_4k + 5 <= usize::MAX` and `quota_2m + 2 <= usize::MAX` in its own container | `kill_container_retire_step` (`syscall_kill_container_spec.rs:281`) sets the killer's container's `quota_4k` to `owner.quota_4k + 5` and `quota_2m` to `owner.quota_2m + 2` as `usize` values. `kernel_u_container_quota_room_wf` gives only `quota_4k < usize::MAX`, and U says nothing of `quota_2m` | quota `<=` total free pages `<= NUM_PAGES * 4096 + NUM_CPUS * ALLOCATOR_MAX_WATERMARK` (`kernel_inv_implies_container_allocator_4k_quota_bounded`, `lemma/allocator_quota_fold.rs:1312`; the 2M twin above), far below `usize::MAX - 5` | Restriction on world states |
| G38 (root process parentless) | `kc_root_parentless` (`src/kill_container.rs`), part of `kc_allowed`: a container killer at stage `Walk` whose target has no child container and owns processes finds the target's `root_process` without a parent | `kill_container_mark_root_step` (`:132`) marks `target.root_process` and starts the process walk there; `kill_process_retire_step` (`syscall_kill_process_spec.rs:474`) retires a target with a parent and walks to it, `kill_container_retire_root_step` (`:154`) only a parentless one. U's ownership facts say a container with processes owns its root process (`kernel_u_container_root_process_wf`) but not that it has no parent, so U admits a root with a parent: the walk would retire the root, move to the unmarked parent, and stop (`kill_process_step_pre` needs a marked, write-held target) | `process_root_wf` (`process_management/process_tree.rs:67`): the root process has depth 0 and every other member a parent and a nonzero depth, with `uppertree_seq.len() == depth`; a container's root process is created without a parent (`kernel_step_wrappers/projection.rs:889`) | Restriction on world states |
| G39 (container kill step count) | `kill_container_syscall_trace_implies_len_bounded`, `kill_container_syscall_trace_table_clause_implies_len_bounded` (`src/bounds.rs`); not wired into `world_call_bound` | Closed except for killed-thread reclaim steps. `kill_container_syscall_trace` on this branch (its step-bound clauses live only in `proofs`' `src/`; `main` carries none) carries four count clauses: table steps of the processes it kills, at most `3 * process_tables_step_bound()` per retired process (aa3d0020; the container scope credits each freed page in its own step); own-stage steps other than free page moves, at most `NUM_CPUS + 6` per retired container (a8ce11b0); the remaining process-stage steps, at most 2 per retired process, 35 per thread taken from a process and 1 per killed-thread reclaim step (a8ce11b0; 35 since the empty-tombstone merge); and free page moves, at most `3 * NUM_PAGES` per retired container (7ec8debd: one move per page of the target's 4K, 2M and 1G global pools, which hold at most `NUM_PAGES` pages each by `allocator_free_page_ptrs_wf_implies_global_pool_len_le_num_pages` and which the kill write-holds, with the target's processes retired, from the length it reads to the last move). The bounds are per retired or taken object, not fixed at entry, because a descendant the kill has not reached yet can still create containers, processes and threads and receive cpus. Since the empty-tombstone kill (merge of 65953c5ef, 2026-12-16) a thread taken from a process costs at most 35 = `MAX_NUM_ENDPOINT_DESCRIPTORS` + 3 steps (descriptor drops of a waiting thread, its lock, and its cut), `kill_container_thread_count` counts the cut, and a dead caller is freed in at most two steps; the thread_exit call-depth term is gone. Still open: killed-thread reclaim steps stay one count of their own | the reclaim chain `reclaim_killed_thread_chain` is bounded per link (at most 35 steps) | `kill_container_syscall_trace_table_clause_implies_len_bounded` takes the clauses from the trace spec: `trace.len() <= 2 + (3 * process_tables_step_bound() + 2) * retired processes + (NUM_CPUS + 6 + 3 * NUM_PAGES) * retired containers + 35 * taken threads + reclaim steps`; the reclaim steps remain the one count of a class of steps. Like the kill, the container kill stays out of `in_world` and `WorldCall` |
| G43 (held-step start) | `held_step_allowed` (`src/behavior.rs`), on a step's start state: in `world_post_allowed` (`src/world.rs`) and in `pilot_step` and `traced_step`. A cpu that takes the container lock step, the release step, a container quota step (`alloc_quota_*`, `return_quota_*`), a child hotplug step, or new_container's child release step runs a thread that records no syscall progress (`thread_without_progress`) | `container_lock_step_pre` (`kernel_step_spec/kernel_u_container_lock.rs`) asks for an unlocked Running cpu and an unlocked live container, and says nothing of the running thread (the offline check's hold pre does, since 234433b9). `container_release_step_pre` and the pres of the quota and child hotplug steps ask for `cpu_and_container_held` (the release only for the two write locks and a recorded owner) and, the quota steps, an unlocked process. A cpu inside a container kill, a container creation, a root exit, or endpoint creation after its enter step also holds its cpu and its container under its process's depth, so U lets it release both in the middle of its call (and, where its process is unlocked, take a quota step), after which it holds its process and thread without its cpu | the kernel takes these steps only in calls that hold nothing but the cpu and the container: `wlock_own_container_and_end_step` from an unlocked cpu, and `release_container_and_cpu_and_end_step` or the call's closing wrapper after every other lock of the call is released (`release_and_finish_syscall.rs`, `kernel_step_wrappers/container_lock_step.rs`) | Restriction on world, pilot, and traced steps, narrowed to the progress half. The not-write-held half is closed on main: G43 put `cpu_thread_not_held` into the release, quota, child hotplug and child release pres and G45 (d57a39cb4) into `container_lock_step_pre`; `held_label_step_implies_thread_not_held` reads it from the pres. The progress half cannot go into the pres without a new kernel invariant: the kernel ties a thread's progress only to some write hold of it (`thread_syscall_progress_only_when_wlocked`), and a killer may write-hold a running victim thread. Closing it here instead needs a world invariant that a cpu's running thread with progress is write-held by that cpu, or one that accounts every container held with a recorded owner to a lock-first call or `in_container_hold`; both need a preservation proof for every world family, and the holds of the IOMMU and container creation families must gain the running thread's lock. The root exit releases from an Idle cpu without a thread, which `thread_without_progress` admits |
| G44 (held container owner) | `held_own_containers_owned` (`src/frame.rs`) on the successor state of every world step, in `world_post_allowed` (`src/world.rs`), and in `world_inv`. A cpu inside a syscall that write-holds its own container records an owner in it | U records the owner at the container lock step and clears it only at a step that releases the container, but the world frames keep lock modes, not owners (`object_locks_same`, `kill_d_frame`), and the world invariant does not carry `cpu_and_container_held` for a holder | the container lock step writes `write_owner`; only the dynamic unlock clears it, and only the holder unlocks | Restriction on world steps (successor state). Since the offline check's release pre asks that the cpu not hold its container (G43 on main), property (a) for a holder, and for the finish step of a root exit, needs the release step's recorded owner; this gives it. Closing it: frame `write_owner` of every container another cpu holds in the world frames and prove the clause step by step |

Start-state assumptions that are the same kind of gap (U lacks the clause, K's invariant has it); the theorems take them
at the start and every world step keeps them:

- `queue_inv` (`src/run_queue.rs`): every waiting thread stands in its shard; K: `container_thread_scheduler_wf`.
- `kill_quiescent` (`src/family_kill.rs`), part of `world_quiescent`: `threads_wf` and `processes_wf`, the thread and
  process-tree well-formedness that `kernel_u_ownership_wf` leaves out. Since round 34 it also asks that no container is
  marked, as after boot (only `kill_container` marks a container, and `killed_ctns_held` keeps every mark on its killer's
  chain).

## The successor's ownership facts in the invariant step (dropped, 234433b9)

Until 234433b9 `world_step_implies_world_inv_kept` (`src/world.rs`) took `kernel_u_ownership_wf` of the successor state as
well, because `kernel_u_dangling_thread_reclaimed` admitted removing a killed thread that its process still lists (a
killer's recorded victim at its Thread stage). That spec now states that no process lists the removed thread, so
`reclaim_frame` (`src/reclaim.rs`) records it for a removed thread, and the premise is gone from
`world_step_implies_world_inv_kept`, the kill, exit, and dangling-reply invariant and own-post lemmas
(`kill_step_implies_own_post`, `kill_step_implies_kill_world_inv_kept`, `exit_step_implies_own_post`,
`exit_step_implies_kill_world_inv_kept`, `reply_dangling_step_implies_own_post`, the private base-inv lemmas), and
`reclaim_frame_implies_processes_wf` and `reclaim_frame_implies_kill_holds_kept`; the invariant `outside_progress_none`
(`src/run_queue.rs`) now reads a running thread only where the thread map has it, which the ownership facts of every world
state give. No lemma keeps the premise. The same clause excludes, in the reclaim
never-blocked theorem, a held thread a process still lists (`reclaim_held`, `src/reclaim_enabled.rs`): U no longer has a
dangling reclaim step for it, and the kernel reclaims a victim only after unlinking it.

## Not a gap: what the scheduling theorem assumes about kills

`fair_world_implies_unblocked_thread_eventually_runs` (`src/run_fair.rs`) assumes that once the waiting thread waits
forever, the cpu of its shard runs a killed thread or process only finitely often (`shard_cpu_runs_killed_finitely`).
This is not a missing U clause: K behaves the same way. The
IPC entry checks only the cpu's and the threads' kill marks (`wlock_cpu_if_running`,
`wlock_current_running_thread_unless_killed`, `wlock_endpoint_waiting_peer_unless_killed` in
`syscall_ipc/syscall_ipc_dispatch.rs`), the call and reply handoffs lock no process (`process_lock_map().dom().is_empty()`
in `ipc_call_handoff` and the reply handoff), and `schedule` returns `Continue` without switching while the running
process or thread is marked (`syscall_schedule/syscall_schedule.rs:336-338`). Only the killer's `KillProcessCpuToIdle`
takes such a thread off its cpu.

## Convention: a held cpu can always release

`mmap_4k_release_step_pre` (`src/kernel/implementation/map_4k/mmap_4k_build_structure_spec.rs:224`) names only the cpu
and its running thread, both write-held by the cpu, and no progress. `Mmap2mRelease` uses the same pre
(`noninterference/src/theorem.rs:121`), and `share_caller_4k_release_step_pre`
(`syscall_ipc/syscall_ipc_share_caller_4k_spec.rs:242`) adds only the recorded caller. In K the release follows a fill
section that was rejected after taking the page-table lock; in U it needs no table lock. `in_world` counts the held cpu
as inside `mmap_4k` (`src/family_split_merge.rs`), so "never blocked" for a held cpu rests on this always-enabled U
step, not on the table lock being free. The same holds for the offline check's release
(`cpu_offline_check_release_step_pre`), and for the dangling-caller reply path: `ipc_reply_dangling_caller_held_step_pre`
(`syscall_ipc/syscall_ipc_call_spec.rs:245`) names only the cpu and its running thread, so its release is enabled at any
point of the reclaim chain (`world_quiescent_behavior_implies_reply_dangling_never_blocked`). This is not a restriction;
it qualifies the never-blocked claim for held cpus.

## Convention: a flush cpu's next pre while a cpu set is write-held

Since 35127346 the flush step relations (`unmap_4k_tlb_flush_step`, `unmap_4k_tlb_va_flush_step`,
`unmap_caller_4k_tlb_flush_step`, `unmap_caller_4k_tlb_va_flush_step`) require that the container's cpu set is not
write-locked, but the flush pres they are paired with in `labeled_step` (`unmap_4k_flush_step_pre`,
`unmap_2m_flush_step_pre`, `mmap_2m_flush_step_pre`, `mmap_1g_flush_step_pre`, `unmap_1g_flush_step_pre`,
`map_pci_bar_2m_l1_step_pre`, `unmap_pci_bar_4k_flush_step_pre`, `unmap_pci_bar_2m_flush_step_pre`,
`unmap_caller_4k_flush_step_pre`) do not. `new_container` write-holds its container's cpu set from enter to publish, so
while it does, a cpu of that container at its flush stage has its next pre (`world_next_pre`) but no successor: it waits
for the publish step, which `world_quiescent_behavior_implies_new_container_never_blocked` shows enabled. The
never-blocked claim for such a flush cpu is a claim about its pre, as for a held cpu's release above. Moving the guard into
the flush pres would make the claim exact, and the flush stage would then need a "cpu set not write-held" wanted-free
hypothesis.

## Closed (U spec tightened on main), closed by a derived U fact, or dropped

- G40 (freed dead caller held), closed by b2a81baaa: `kernel_u_killed_thread_dead_caller_freed` states that the freed dead caller is unlocked or write-locked by the cpu; `dead_caller_freed_implies_reclaim_frame` derives `removed_threads_held`, and the world restriction is gone.
- G41 (reply waiters idle), closed by e298a4e3e, stated in the stronger form by 5108a9ccd: `Thread::inv`
  (`src/proc/thread_def.rs`) states that a thread recording syscall progress is running (the transitions out of `RUNNING`
  require no progress, a created thread has none, and `set_thread_syscall_progress` records progress only on a running thread
  or over earlier progress), so a thread in `WAITING_REPLY` records none. `kernel_wf_implies_u_ownership_wf` lifts it as
  `kernel_u_progress_only_running_wf` (`noninterference/u_facts/src/ownership.rs`), a conjunct of `kernel_u_ownership_wf`,
  from which the cut steps in `src/kill_own.rs` derive the `WAITING_REPLY` case; `reply_waiters_idle` and its place in
  `world_post_allowed` are gone.
- G42 (reply path from a held cpu), closed by b2a81baaa: `ipc_reply_wake_take_over_step_pre` is two-case (cpu, running thread and dead caller all unlocked, or all write-held by the cpu with the cpu in a step), so a step from a held cpu is inside the path (`in_reply_dangling`) by the pre itself; `reply_dangling_allowed` is gone.

Closed by the kernel round of 2026-12-01 (U spec tightened on main):

- G20 (i) (234433b9): restriction `offline_hold_at_rest` is gone. `cpu_offline_check_hold_step_pre`
  (`syscall_cpu_hotplug/syscall_cpu_offline_check_spec.rs:152`) states that the cpu does not write-hold its running thread,
  proved from the empty thread lock map at the hold; `offline_step_implies_frame` (`src/family_offline.rs`) reads it from
  the pre. With G20 (ii) (below) the hold step needs nothing from the crate.
- G27 (4d71bd1b): restriction `pager_caller_idle` is gone. `share_caller_4k_enter_step_pre`
  (`syscall_ipc/syscall_ipc_share_caller_4k_spec.rs`) requires, for phase `Fill`, that the caller records no progress, and
  `share_caller_4k_release_step_pre` that the caller is a thread other than the running one, `WAITING_REPLY { in_interrupt:
  true }`, without progress; `share_caller_step_implies_caller_known` (`src/family_share_caller.rs`) reads `pager_caller_ok`
  from the pres. The earlier part is listed below (G27 (part)).
- G29 (4d71bd1b): restriction `ipc_pages_read_windows` is gone. `ipc_pages_lock_tables_step_pre`
  (`syscall_ipc/syscall_ipc_spec.rs`) requires, to read with both ranges user ranges, every 2M window of the target range
  (`pagetable_range_windows_exist`).
- G30 (4d71bd1b): restriction `ipc_pages_downgrade_windows` is gone. `ipc_pages_downgrade_step_pre` requires every 2M window
  of the target range.
- G31 (4d71bd1b): restriction `ipc_pages_channel_own` is gone. `ipc_pages_held`, part of the finish pre, requires the channel
  `WriteLocked { writer: cpu_id }`.

With G20 (i), G27 and G29 to G31 closed, `world_allowed` is gone; the only restriction left is `share_directory_room` (G26)
in `world_post_allowed`. Round 34 (`kill_container` in the world) adds `kc_allowed` (G36 to G38), which reads only the
step's start state.

Closed by derived U facts (fd36d2e2): each is a conjunct of `kernel_u_ownership_wf` (`noninterference/u_facts/src/ownership.rs`),
proved in `kernel_wf_implies_u_ownership_wf` from the kernel invariant, so every world state carries it. The liveness side
dropped the restriction or hypothesis in the commit after it.

- G8 (quota room): hypothesis `kill_retire_quota_room` (part of `kill_wanted_free`) is gone. `kernel_u_container_quota_room_wf`:
  every container's `quota_4k < usize::MAX`, from `kernel_inv_implies_container_allocator_4k_quota_bounded`
  (`src/kernel/lemma/allocator_quota_fold.rs:1312`, quota `<=` total free pages `< usize::MAX`).
- G11: hypothesis `exit_endpoint_room` of `world_quiescent_behavior_implies_exit_never_blocked` is gone.
  `kernel_u_endpoint_waiter_holds_wf`: a thread in an endpoint's queue holds a descriptor of it, from `Thread::inv`
  (`src/proc/thread_def.rs`, a waiter's `blocking_endpoint_index` names its blocking endpoint) and `thread_endpoint_queue_wf`.
  With `kernel_u_endpoint_ownership_wf` a waiter's descriptor is a reference, so a last reference held by a running or
  killed thread has an empty queue (`sole_reference_not_waiting_implies_queue_empty`, `src/family_exit.rs`).
- G21: restriction `new_process_depth_room` is gone. `kernel_u_process_depth_room_wf`: every process's `depth < usize::MAX`,
  from `process_perms_wf` (distinct ancestors, `depth` of them), the process tree facts, and
  `distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages`, as in `syscall_new_process_publish_create.rs`.
- G28: restriction `ipc_pages_peer_range_wf` is gone. `kernel_u_ipc_payload_wf`: every thread's `ipc_payload.wf()`, from
  `Thread::inv` through `thread_perms_wf`.
- G32: the first clause of `reclaim_room`, by the same fact as G11.
- G33, G34: the other two clauses of `reclaim_room`, so `reclaim_room` and the hypothesis of
  `world_quiescent_behavior_implies_reclaim_never_blocked` are gone. `kernel_u_thread_caller_wf` now also says that a
  thread's caller is reply-waiting (`WAITING_REPLY` or `DANGLING`) with that thread as its callee, and that a thread has a
  callee exactly while it is reply-waiting, from `thread_caller_callee_wf` and `Thread::inv`.

Closed inside the crate (G35, ee2f45c9): `new_container_transfer_ready` is gone, and
`world_quiescent_behavior_implies_new_container_never_blocked` is unconditional; `new_container` is in `in_world` and
`WorldCall` (bound `4 * len + 3`). `world_base_inv` carries `off_cpus_unlocked` (every Off cpu is unlocked), and
`new_container_holds_at` keeps the recorded transfer cpu an Off cpu of the creator's container until publishing. Every
world step has `off_cpus_frame` (part of `cpu_frame`, `src/run_queue.rs`; `world_step_implies_cpu_frame`,
`src/run_steps.rs`): a cpu Off after the step is unlocked or was Off with the same lock, and an Off cpu changes its state or
container only while its container's cpu set is unlocked (`cpu_online`, `cpu_online_child`, the IPC cpu handover) or by the
publish step that recorded it, which the creator's cpu-set write hold excludes for other cpus. U's start states admit a
read-locked Off cpu, which no step unlocks and which would block the publish step forever, so `world_quiescent` now also
requires every Off cpu to be unlocked (as after boot).

Closed inside the crate (G20 (ii), the commit after ee2f45c9): the progress half of `offline_hold_at_rest` is gone.
`world_base_inv` carries `outside_progress_none` (a cpu that is not write-locked runs a thread without syscall progress),
kept by every world step through `progress_frame` (a running thread of another cpu keeps its progress) and
`own_progress_frame` (the acting cpu, outside after its step, runs a thread without progress, or one that keeps its progress
and was unlocked before, hence progress-free by `threads_wf`, or was already its thread while it was outside), both part of
`cpu_frame`; the offline check's release step is covered by `offline_step_implies_frame`. The hold step starts from an
unlocked cpu, so its running thread has no progress. `world_quiescent` also asks that no running thread record progress
(as after boot): U's start states otherwise admit an unlocked cpu running a thread with progress.

- G23: the twelve read-hold TLB-flush steps (`unmap_4k_tlb_flush_step`, `unmap_4k_tlb_va_flush_step`,
  `unmap_caller_4k_tlb_flush_step`, `unmap_caller_4k_tlb_va_flush_step`, which every flush label uses) require
  `!(cpu_set_lock is WriteLocked)` in the old state (35127346), as the exit's flush step already did (G10). The guard is in
  the step relation, not in the flush pres (`unmap_4k_flush_step_pre` and the others), so a flush cpu's next pre can hold
  while a cpu set is write-held and the step cannot be taken.
- G24: restriction `enter_ranges_wf`, removed once `src/define/types.rs` gained `VaRange2M::wf_implies_covering_4k_range_wf`,
  `va_4k_valid_implies_one_page_range_wf` and `va_2m_valid_implies_va_4k_valid` (0358fb3c); `map_2m_enter_implies_covering_range_wf`
  (`src/family_map_2m.rs`) and `pci_bar_enter_implies_one_page_range_wf` (`src/family_pci_bar.rs`) derive it from the enter pres.
- G25: restriction `endpoint_transit_source_valid`, removed once `ipc_endpoint_transit_step_pre` required `SENDING` or
  `RECEIVING` and, for a receiver, `edp_idx_valid` of the peer's recorded payload index (61c742de).
- G27 (part): the clauses caller `Some`, in the thread map, distinct, and `WAITING_REPLY { in_interrupt: true }` at the
  fill enter, and `Some` and in the thread map at the release, left `pager_caller_idle`: the pres state them
  (`page_fault_caller_at_entry` at the enter; the release pre). The 61c742de clause of `share_4k_locked` covers none of the
  remaining clauses, since it is not part of these two pres. The rest stays open (above).
- G1: `new_process_publish_step_pre` requires `process.depth < usize::MAX` (694811ea). Its liveness side is G21 (closed).
- G4, G5: the `mmap_4k` and `mmap_2m` Fill-enter pres require that `cpu_id` write-holds its cpu and thread, and the
  release steps get the projections they need (694811ea).
- G8 (pinning): `kill_container` steps pin the cpu, container, process, thread, killer, target and target cpu-set locks
  to `WriteLocked { writer: cpu_id }` (694811ea). The quota-room part is closed above.
- G9: the killed-thread reclaim specs take the acting `cpu_id` and require that it write-holds the killed or dangling
  thread (694811ea; `kernel_u_dangling_thread_reclaimed`, `kernel_u_killed_descriptor_dropped`,
  `kernel_u_killed_endpoint_released`, `kernel_u_killed_caller_woken`, `kernel_u_killed_caller_taken_over`).
- G10: `thread_exit_tlb_flush_step` requires `!(cpu_set_lock is WriteLocked)` (694811ea;
  `syscall_thread_exit/syscall_thread_exit_spec.rs:244`). The same-shape flush steps of the other calls were not
  changed; see G23.
- G19: restriction `offline_window_only`, removed in round 12 once the mmap release and fill-enter steps pinned the
  acting cpu (`src/family_offline.rs`).
- G22: restriction `exit_quota_after_unown`, removed in 3de11e80 once `thread_exit_quota_step_pre` required an empty PCI
  function array.

## Not recoverable

G2, G3, G6, G7, G12 to G17, and G18. Of G18 the notes say only that the reclaim labels were blocked on it (round 12);
the reclaim specs now pin their writer (G9), and the current obstacles are listed in `src/family_kill.rs`. The round-12
notes also name an "uppertree workaround" whose content is not recoverable.

## cpu-set read hold (G23, closed by 35127346): check of design 3.8 (ii)

Claim: U's TLB-flush steps take a read hold on the container's cpu-set lock with `with_reader` and no precondition, so
in U they can overwrite a write hold. **Confirmed** for twelve labels; one flush step (the exit's) is guarded.

The lock cell (`src/locks/lock_cell.rs:45`):

```rust
pub open spec fn with_reader(self, cpu_id: CpuId) -> LockStateU { LockStateU::ReadLocked { readers: self.readers().insert(cpu_id) } }
```

with `readers()` empty unless `ReadLocked`, so `WriteLocked { writer: w }.with_reader(c) == ReadLocked { readers: {c} }`.

The U step (`src/kernel/implementation/map_4k/unmap_4k_spec.rs:76-86`):

```rust
pub open spec fn unmap_4k_tlb_flush_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thread = old_u.thread_map.spec_index(old_u.cpu_array[cpu_id as int].current_thread->Some_0);
    let locked = KernelU {
        container_map: old_u.container_map.insert(thread.owning_container,
            ContainerU { cpu_set_lock: old_u.container_map.spec_index(thread.owning_container).cpu_set_lock.with_reader(cpu_id), ..old_u.container_map.spec_index(thread.owning_container) }),
        ..old_u
    };
    new_u == locked || kernel_u_cpu_tlb_cleared(locked, new_u, old_u.process_map.spec_index(thread.owning_proc).pcid, Some(thread.owning_container))
}
```

`unmap_4k_tlb_va_flush_step` (same file, line 91) and `unmap_caller_4k_tlb_flush_step` / `unmap_caller_4k_tlb_va_flush_step`
(`map_4k/unmap_caller_4k_spec.rs:79, 91`) build `locked` the same way. None of the pres these labels pair them with in
`labeled_step` (`unmap_4k_flush_step_pre`, `unmap_2m_flush_step_pre`, `mmap_2m_flush_step_pre`, `mmap_1g_flush_step_pre`,
`unmap_1g_flush_step_pre`, `map_pci_bar_2m_l1_step_pre`, `unmap_pci_bar_4k_flush_step_pre`,
`unmap_pci_bar_2m_flush_step_pre`, `unmap_caller_4k_flush_step_pre`) reads the cpu-set lock.

The guarded counterpart (`syscall_thread_exit/syscall_thread_exit_spec.rs:244`):

```rust
    &&& !(old_u.container_map.spec_index(thread.owning_container).cpu_set_lock is WriteLocked)
```

The K side: the K locker `rlock_cpu_set` (`src/kernel/implementation/locker_unlocker/locker_unlocker_cpu_set.rs:233`)
ensures `rlock_ensures(old(self).cpu_set_mp.spec_index(cpu_set_ptr), final(self).cpu_set_mp.spec_index(cpu_set_ptr), ..)`,
whose clause `old.wlocked() == false` (`src/locks/lock_cell.rs:315`) says the set was not write-locked when the read
hold was taken. The step-boundary wrapper `kernel_step_boundary_cpu_tlb_updated_cpu_set_rlocked`
(`src/kernel/kernel_step_wrappers/cpu_set_read_lock.rs:128`) records the step with `lock_state_u() ==
old.lock_state_u().with_reader(cpu_id)` and does not carry that clause into U.

Affected labels (`noninterference/src/theorem.rs` `labeled_step`): `Unmap4kTlbFlush`, `Unmap4kTlbVaFlush`,
`Mmap2mFlush`, `Unmap2mTlbFlush`, `Unmap2mTlbVaFlush`, `Mmap1gFlush`, `Unmap1gTlbFlush`, `MapPciBar2mFlush`,
`UnmapPciBar4kFlush`, `UnmapPciBar2mFlush`, `UnmapCaller4kTlbFlush`, `UnmapCaller4kTlbVaFlush`. Not affected:
`ThreadExitTlbFlush` (guarded), `KillProcessTlbCleared` (`kernel_u_cpu_tlb_cleared(.., None)`, no cpu-set change) and
`IommuUnmap4kFlush` (no cpu-set change).

Since the integration round of 2026-11-30 all twelve are world labels. 35127346 added the exit step's guard to the four
step relations, so in U no flush step overwrites a write hold. The guard is in the step relations, not in the flush pres.
