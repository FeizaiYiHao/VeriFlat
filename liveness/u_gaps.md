# U gaps: clauses U lacks that K guarantees

Cited by `src/world.rs`, `src/family_offline.rs`, `src/family_new_process.rs`, `src/family_new_container.rs`, `src/family_exit.rs` and
`src/lib.rs`.

The original list lived in a session scratch directory and was lost; it was never committed (no commit of any branch
adds a file named `*u_gaps*`). This file is rebuilt from the live code, the commit messages of 694811ea, 3de11e80 and
1aa7194c, and the project's own notes of 2026-11-13 to 2026-11-20. Paths below are relative to the repository root.

A gap is a fact K establishes that the U step specs do not state. The crate handles an open gap in one of two ways:

- a **restriction**: a clause of `world_allowed(u, l, d)` (`src/world.rs`), so world behaviours take no step that
  violates it; or
- a **hypothesis**: a premise of a theorem.

Numbers follow the original list. Entries whose content cannot be recovered are listed as such.

## Open

| # | Name and form | U spec | What K guarantees, and where | Handling |
|---|---|---|---|---|
| G8 (quota room) | `kill_retire_quota_room` (`src/family_kill.rs`): the target's container has `quota_4k < usize::MAX` | `kill_process_retire_step` (`src/kernel/implementation/syscall_kill_process/syscall_kill_process_spec.rs:474`) requires `container.quota_4k < quota_4k` (new value), so it has no successor at `usize::MAX` | Not re-located in this pass. The 2026-11-13 notes call the room clauses "redundant" and keep them as premises | Hypothesis: conjunct of `kill_wanted_free`, premise of `world_quiescent_behavior_implies_kill_never_blocked` |
| G11 | `exit_endpoint_room` (`src/family_exit.rs`): the endpoint of the exiter's next descriptor, when that is its last reference, has an empty queue | the drop step (`thread_exit_drop_step`, `syscall_thread_exit_spec.rs:125`) needs `owning_threads.len() > 1`; the release step's `kernel_u_endpoint_released` (`src/kernel/kernel_step_spec/kernel_u_steps.rs:1139`) needs `queue == Seq::empty()`. U states no fact that rules out a last reference to an endpoint with waiters | Not re-located in this pass. `thread_endpoint_queue_wf` (`src/kernel/process_management/thread_endpoint_spec.rs:56`) ties queue members to their blocking endpoint, but no K invariant found here ties them to a descriptor | Hypothesis of `world_quiescent_behavior_implies_exit_never_blocked` |
| G20 | `offline_hold_at_rest` (`src/family_offline.rs`): `CpuOfflineCheckHold` starts from a running thread with no syscall progress that the cpu does not write-hold | `cpu_offline_check_hold_step_pre` (`syscall_cpu_hotplug/syscall_cpu_offline_check_spec.rs:152`) names only the cpu (unlocked, op after a step, not killed, not Off, request bit set) | `cpu_offline_check` requires `cpu_op` Trap or Idle, `no_locks_held()` and `all_objects_unlocked(..)` (`syscall_cpu_hotplug/syscall_cpu_offline_check.rs:211-214`), so the running thread is unlocked and between syscalls | Restriction in `world_allowed` |
| G21 | `new_process_depth_room` (`src/family_new_process.rs`): `NewProcessEnter` starts from a process of depth `< usize::MAX` | `new_process_publish_step_pre` requires `process.depth < usize::MAX` (`syscall_new_process/syscall_new_process_spec.rs:126`, added for G1); U bounds no depth, so a cpu inside could reach publish without that room | `syscall_new_process_publish_create.rs:191` proves the parent's depth `< usize::MAX` from its ancestor sequence having no duplicates and at most `NUM_PAGES` members | Restriction in `world_allowed`; `new_process_holds` keeps the room from enter to publish |
| G26 (share directory room) | `share_directory_room` (`src/family_share_caller.rs`), on a step and its successor (`world_post_allowed` in `src/world.rs`): a directory step of a pager or a pages rendezvous that leaves a 2M window of its target range missing leaves its payer (the pager's caller, the rendezvous receiver) 4K quota | `share_4k_directory_step_pre` (`map_4k/share_mapping_4k_spec.rs:126`) needs one quota of the payer for these origins (`share_4k_directory_pre_at`: `quota_4k > 0`) and states neither that a target window is missing nor that the page it installs leads to one (unlike `mmap_4k_directory_step`, which requires a missing window, an L3 or non-repeated L4 level, and a new window of the range). U therefore admits directory steps that spend the payer's quota without adding a window, after which the sharer, still write-holding its target, has no enabled step | [inferred, from `syscall_ipc_share_caller_4k_fill.rs` and `syscall_ipc_pages_fill.rs`] the fill checks `quota_4k >= 3 * len` when a table page is missing and then fills page by page, at most three directory pages (L3, L2, L1) per page; while it works on page `i`, a missing window belongs to page `i` (whose L2 page is not yet installed, so at most one of its directory pages is spent) or to a later page, which leaves at least `3 * (len - i) - 1 >= 2` quota | Restriction on world steps |
| G27 (pager caller at fill enter and release, narrowed) | `pager_caller_idle` (`src/family_share_caller.rs`): `ShareCaller4kEnter` with phase `Fill` and `ShareCaller4kRelease` start with the recorded caller of the running thread without progress, and `ShareCaller4kRelease` also with that caller distinct from the running thread and `WAITING_REPLY { in_interrupt: true }` | The fill-enter pre states the rest through `page_fault_caller_at_entry` (`syscall_ipc/syscall_ipc_page_fault_spec.rs:64`: caller `Some`, in the thread map, distinct, `WAITING_REPLY { in_interrupt: true }`); the release pre (`syscall_ipc_share_caller_4k_spec.rs:242`) states that the caller is `Some` and in the thread map and that this cpu write-holds it. Neither states the caller's progress, and the release pre nothing of its state. Between the hold step and these steps the cpu is in `mmap_4k`'s held state, which no invariant ties to a caller; without the caller's progress, its unlock at the release breaks `threads_wf`. The clause 61c742de added to `share_4k_locked` (caller `Some` and in the map) is part of the directory, leaf and downgrade pres only, not of these two pres | The hold step's pre (`page_fault_caller_at_entry`, caller unlocked) gives these facts, and the caller, write-held by the cpu, cannot change in between | Restriction in `world_allowed` |
| G28 (pages peer range) | `ipc_pages_peer_range_wf` (`src/family_ipc_pages.rs`): `IpcPagesEnter` takes a queue head whose recorded payload is a well-formed Pages range | `ipc_pages_enter_step_pre` (`syscall_ipc/syscall_ipc_spec.rs:417`) checks the caller's own range (`range.wf()`) and, through `ipc_rendezvous_result`, that the head's Pages range has the same length; U states no bound on the payload a blocked thread records (`ipc_block_step_pre` checks none), so the transfer's other range may be ill formed | A Pages call with an invalid range fails before entering IPC (`ipc_pages_args_invalid`, same file line 50), so a blocked Pages waiter recorded a valid range; the check of the blocked peer's range was not located in U | Restriction in `world_allowed` |
| G29 (pages read lock) | `ipc_pages_read_windows` (`src/family_ipc_pages.rs`): `IpcPagesLockTables` with `tables` `Read` and both ranges user ranges starts with every 2M window of the target range in the receiver's table | `ipc_pages_lock_tables_step_pre` (line 449) lets the transfer read-lock the receiver's table whatever page-table pages exist, and the check (`ipc_pages_check_result`) looks only at leaves; two such transfers into one table with a missing window could then share into overlapping pages, and the second leaf finds its page taken | [inferred, `syscall_ipc_pages_lock.rs` `ipc_pages_target_l2_present`] the read attempt goes on only when the target's page-table pages are present, and otherwise retries to fill | Restriction in `world_allowed` |
| G30 (pages downgrade) | `ipc_pages_downgrade_windows` (`src/family_ipc_pages.rs`): `IpcPagesDowngrade` starts with every 2M window of the target range in the receiver's table | `ipc_pages_downgrade_step_pre` (line 541) needs no window; the same overlap as G29 follows | [inferred, `syscall_ipc_pages_fill.rs`] the fill installs every missing page-table page before downgrading | Restriction in `world_allowed` |
| G31 (pages channel) | `ipc_pages_channel_own` (`src/family_ipc_pages.rs`): `IpcPagesFinish` names a channel the acting cpu write-holds | `ipc_pages_finish_step_pre` (line 718) requires, through `ipc_pages_held`, only that the endpoint at the named descriptor is `WriteLocked`, by any cpu, and the finish unlocks it, which would release another cpu's hold | The finish releases the channel the transfer locked at its enter step | Restriction in `world_allowed` |
| G32 (reclaim endpoint queue) | `reclaim_room`, first clause (`src/reclaim_enabled.rs`): the endpoint of a held killed thread's lowest descriptor, when that descriptor is its last reference, has an empty queue | `kernel_u_killed_descriptor_dropped` (`src/kernel/kernel_step_spec/kernel_u_steps.rs:1162`) needs `owning_threads.len() > 1`; `kernel_u_killed_endpoint_released` (line 1192, through `kernel_u_endpoint_released`, line 1139) needs `queue == Seq::empty()`. As for G11, U states nothing that rules out a last reference to an endpoint with waiters | Not located in this pass (same as G11) | Hypothesis of `world_quiescent_behavior_implies_reclaim_never_blocked` |
| G33 (reclaim caller link) | `reclaim_room`, second clause: the caller of a held killed thread without descriptors waits for its reply (`WAITING_REPLY`) or is `DANGLING`, and names that thread as its callee | `kernel_u_killed_caller_woken` (line 1214) and `kernel_u_killed_caller_taken_over` (line 1244) pick the caller by `caller.callee` and need `thread.caller == Some(caller_ptr)`; U's `kernel_u_thread_caller_wf` (`noninterference/u_facts/src/ownership.rs`) says only that the caller exists in the same container | Not located in this pass; the K reclaim (`reclaim_dangling_thread/reclaim_killed_thread_chain_trace.rs`) wakes or takes over the caller it reads from the killed thread | Hypothesis of the same theorem |
| G34 (reclaim callee) | `reclaim_room`, third clause: a held killed thread with neither descriptors nor caller has no callee | `kernel_u_dangling_thread_reclaimed` (line 1109) needs `callee is None`; U bounds no callee of a killed thread | Not located in this pass | Hypothesis of the same theorem |
| G35 (new_container transfer cpu, crate visibility and a missing frame) | `new_container_transfer_ready` (`src/family_new_container.rs`): before publishing, the recorded transfer cpu is `Unlocked`, `Off`, and owned by the running container | `new_container_publish_step_pre` (`syscall_new_container/syscall_new_container_spec.rs:133`) needs the transfer cpu `Unlocked`, `Off`, and of the container. The enter pre checked `Off` and the container, not the lock. U has no fact that an `Off` cpu is unlocked, and this crate has no frame that keeps an unlocked cpu's state and container across the steps of other cpus | `cpu_online` and `cpu_online_child` need the container's cpu set unlocked (`syscall_cpu_hotplug_spec.rs:81, 205`), which the creation write-holds until publish, and only the publish step changes a cpu's container; K's `state is Off ==> op is Off \|\| InStep` (`cpu_op_spec.rs:28`, design N7) with `locked_cpus_in_step` would give the lock | Hypothesis of `world_quiescent_behavior_implies_new_container_never_blocked` |

Start-state assumptions that are the same kind of gap (U lacks the clause, K's invariant has it); the theorems take them
at the start and every world step keeps them:

- `queue_inv` (`src/run_queue.rs`): every waiting thread stands in its shard; K: `container_thread_scheduler_wf`.
- `kill_quiescent` (`src/family_kill.rs`), part of `world_quiescent`: `threads_wf` and `processes_wf`, the thread and
  process-tree well-formedness that `kernel_u_ownership_wf` leaves out.

## Not a gap: the successor's ownership facts in the invariant step

`world_step_implies_world_inv_kept` (`src/world.rs`) takes `kernel_u_ownership_wf` of the successor state as well as of
the current one. Every state of a world behaviour has it (`world_step` requires it of each step's start). It is needed
because `kernel_u_dangling_thread_reclaimed` admits removing a killed thread that its process still lists (a killer's
recorded victim at its Thread stage): that removal leaves a state without `kernel_u_process_threads_wf`, so no world
behaviour takes it, but the U spec alone does not exclude it. The U-side fix would add to that spec that the removed thread
is listed by no process.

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
for the publish step, which `world_quiescent_behavior_implies_new_container_never_blocked` shows enabled under G35. The
never-blocked claim for such a flush cpu is a claim about its pre, as for a held cpu's release above. Moving the guard into
the flush pres would make the claim exact, and the flush stage would then need a "cpu set not write-held" wanted-free
hypothesis.

## Closed (U spec tightened on main) or dropped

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
- G1: `new_process_publish_step_pre` requires `process.depth < usize::MAX` (694811ea). Its liveness side is G21.
- G4, G5: the `mmap_4k` and `mmap_2m` Fill-enter pres require that `cpu_id` write-holds its cpu and thread, and the
  release steps get the projections they need (694811ea).
- G8 (pinning): `kill_container` steps pin the cpu, container, process, thread, killer, target and target cpu-set locks
  to `WriteLocked { writer: cpu_id }` (694811ea). The quota-room part stays open (above).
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
