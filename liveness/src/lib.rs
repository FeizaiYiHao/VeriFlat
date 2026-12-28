//! Liveness theorems over the kernel's user-visible step specifications. Round 1 below was a pilot; `world` (round 5 on)
//! is the closed world of every covered syscall.
//!
//! A behaviour is an infinite sequence of `Snap`s: the user state at each index with the label and cpu of the step taken
//! from it, consecutive states related by `labeled_step` of the noninterference crate, every state satisfying
//! `kernel_u_ownership_wf` as the noninterference trace theorems assume. The pilot covers `new_endpoint` (two steps),
//! `mmap_4k` (per-page loop with lock phases), and `alloc_quota_4k` (one step that can return
//! `ErrorContainerLockOrderConflict` while another cpu holds its container), and its behaviours take only steps of these
//! three syscalls. `pilot` holds the per-step facts both routes share; `route_explicit` proves the theorems with explicit
//! indices and fairness witnesses (IronFleet style), `temporal` is a small temporal logic, and `route_temporal` proves the
//! same theorems with it (Anvil style). Fairness and every environment assumption are explicit theorem hypotheses.
//! The rounds below are history, each as it stood then. The only restriction on world steps left is `world_post_allowed` (gaps
//! G26 and G36 of `u_gaps.md`); G39, the container kill's step count, is open without one; `world_allowed` is gone, and with it
//! its clauses for G24, G25, and G27 to G31.
//! Round 2: `trace` adds `unmap_4k` and behaviours whose per-cpu invocations are prefixes of the traces the exec contracts
//! ensure, which bounds every invocation's own steps by its arguments; `contention` derives the lock invariants from a
//! quiescent start and proves waiters' progress under bounded contention.
//! Round 3: `pagetable_locks` proves pagetable and 2M window lock holder consistency inductive over traced steps from a
//! quiescent start. Round 4 adds that holders hold every window of their range, VA progress, and quota sufficiency,
//! so a cpu inside `unmap_4k`, or inside `mmap_4k` outside the fill phase, is never blocked.
//! Round 5: `world` is the closed world of every syscall covered so far, listed once in `world_label`, with one
//! `family_*` file per syscall family and the shared step frames in `frame`. It proves the two target properties for every
//! cpu inside a world syscall: never blocked, and a per-call bound on its own steps. The pilot and traced behaviours of
//! rounds 1 to 4 stay for their waiter theorems.
//! Round 6: `family_env` adds the trap, register, return-value, and TLB and context-cache fill events to the world. They
//! are not syscall steps, so they do not count toward a call's bound.
//! The kernel's four pending-write events (a user store issued or committed, a DMA request issued or completed) change no
//! U state (`kernel_k_*_implies_u_unchanged` in `src/kernel/kernel_step_wrappers/env_steps.rs`), so they have no label.
//! Round 7: `fill_quota` closes the fill phase of `mmap_4k`, so the world theorems no longer exclude it, and
//! `family_split_merge` adds `split_2m` and `merge_2m`.
//! Round 8: `family_kill` adds `kill_process` to the world without its five killed-thread reclaim steps (`kill_label` lists
//! the rest). Their U specs now pin the reclaiming cpu; what keeps them out is on this side: `kill_holds` tracks one
//! victim while a take-over leaves the killer holding more threads, a reclaim removes a killed thread, which the kill
//! frames do not allow, and `kill_wanted_free` names none of the callers and endpoints they lock. The kill invariants
//! (`kill_world_inv`: killers hold their walk, every marked process lies on its killer's walk, and well-formed threads,
//! cpus, and process tree, which the ownership facts leave out) start at the quiescent state and every world step keeps
//! them: `kill_frame` for the other families, `kill_steps` and `kill_own` for the kill's own steps. A killer whose
//! wanted locks are free has an enabled step (`kill_enabled`, `world_quiescent_behavior_implies_kill_never_blocked`). The
//! kill stays out of `in_world`: its trace spec bounds no length, so it has no per-call bound.
//! Round 9: `family_new_process` adds `new_process` and its two variants to the world. A cpu inside holds its thread,
//! (until round 35) the PCID allocator of its container until publish, and the child process after it (`new_process_locks_held`); as a
//! creation `table_sharer` it read-holds its process's page table and write-holds the windows of its range there and, once
//! published, the child's page table (`sharer_tables`). Its next step is always enabled, and a call takes at most
//! `4 * len + 3` steps.
//! Round 10: `family_exit` and `exit_own` add `thread_exit` to the world without its five killed-thread reclaim steps. An
//! exiting cpu holds its thread, its process, and, for its container's root process, its container (`exit_locks_held`,
//! part of `world_inv`), and a process's last thread reclaiming its tables is a `table_killer`. An exiting cpu whose wanted
//! objects are free has an enabled step (`world_quiescent_behavior_implies_exit_never_blocked`). Like the kill, the exit
//! stays out of `in_world`: its trace spec bounds no length.
//! Round 11: `family_offline` adds `cpu_offline_check`. Between its hold and its release or offline step the cpu is
//! write-locked without holding its running thread (`cpu_unbound`), so `cpus_wf` and `cpu_kept` keep only that thread's
//! empty progress there. The world restricts its steps by `world_allowed`, whose clauses are gaps of U (`u_gaps.md`).
//! `family_ipc` adds ordinary IPC (block and rendezvous, one step each) as the IPC representative.
//! Round 12: the release and fill-enter steps of mmap pin the thread to the acting cpu, so `offline_window_only` is gone;
//! publishing a process needs depth room, kept by `new_process_holds` from the restriction `new_process_depth_room`.
//! `bounds` states per-call step bounds of `syscall_thread_exit` and `syscall_kill_process`.
//! Round 14 (PCI functions per page table): the kill and the exit lock only the page table, then after the flush release the
//! process's PCI functions and write-lock its IOMMU table (`KillProcessUnownFunctions`, `ThreadExitUnown`), whose wanted lock is
//! that IOMMU table.
//! `pci_claim` joins the PCI family, a cpu inside `unmap_4k` has only RAM leaves left to clear, and `bounds` reads the step
//! bounds of the BAR map and unmap syscalls, which stay out of the world, from their trace specs.
//! Round 15: thread scheduling liveness. `run_queue` defines where a waiting thread stands (`waiting`, `shard_of`, `pos`),
//! the run-queue invariant `queue_inv`, and `waiting_step`, what one world step does to a waiting thread; `run_steps` proves
//! it for every world label. `run_measure` states part A without fairness: the run queues are FIFO, each head pop of a
//! waiting thread's shard lowers its position, a Schedule of the shard's cpu at the head runs it, and it changes shard
//! only from the head by a pull. `run_fair` states part B: under explicit fairness hypotheses a thread that is not
//! blocked eventually runs, or is killed or gone.
//! Round 16 (zombies): a refused exit (`ThreadExitZombie`, in `exit_label`) makes the running thread a zombie, which is
//! blocked, and idles its cpu; a killer kills a zombie victim in place (`KillProcessZombieVictim`, in `kill_label`).
//! Round 17 (zombie reclamation): a zombie of a process that is not its container's root process is reclaimed (killed or
//! gone) once the `kill_process` call of the killer that write-holds its marked process has returned
//! (`world_zombie_killer_returned_implies_zombie_reclaimed`). Root-process zombies wait for a `kill_container`, which
//! the world leaves out, so they are out of scope; in world behaviours they arise only from a start state with a marked
//! container.
//! Round 18 (one-step calls): `family_call_reply` adds `call`, the page-fault entry, `receive_call`, `reply_and_receive`
//! and `reply` to a live caller, `set_pager`, and `caller_pcid`, which records no step; `ipc_label` takes the rendezvous
//! with a PCI payload. A call or reply handoff changes the acting cpu's running thread without a Schedule, and the kernel
//! hands off to and from threads of kill-marked processes, so part B assumes that once a thread waits forever, the cpu
//! of its shard runs a killed thread or process only finitely often (`run_fair`). `u_gaps.md` lists the clauses U lacks that the world restricts or the theorems assume.
//! Round 19 (freeze of the page-table holders): `pagetable_locks` names every call that holds a page table or a window
//! across steps, though only `mmap_4k`, `unmap_4k` and `new_process` are in the world yet. A `table_op` holds one table:
//! the 4K, 2M and 1G map and unmap calls, the IOMMU map, the four PCI BAR calls, and `unmap_caller_4k`, whose table is its
//! recorded caller's. A `table_sharer` holds two: process and container creation, `share_caller_4k` (`pager_sharer`), and
//! a pages rendezvous between locking and unlocking its tables (`ipc_pages_tables_holder`); it read-holds its source table
//! and write-holds the table it shares into or, a pager or rendezvous after filling, reads it. Writers, readers, windows,
//! shapes, and VA progress are stated per kind; a holder write-holds the threads it names (`cpu_refs_held`), and a step
//! of another cpu keeps them (`holder_refs_kept`, given by the kill frames). The share steps of the world carry no origin,
//! so `new_process_holds` keeps every share in the world one of process creation until the other origins join.
//! Round 20 (memory-mapping calls): `family_map_1g`, `family_pci_bar`, `family_map_2m`, `family_iommu` and
//! `family_unmap_caller` add `mmap_1g`, `unmap_1g`, the four PCI BAR calls, `mmap_2m`, `unmap_2m`, `iommu_map_4k`,
//! `iommu_unmap_4k` and `unmap_caller_4k` to the world. `world_inv` gains the 2M fill quota (`fill_quota_2m`), the holds of
//! the IOMMU calls (`iommu_ops_hold`), and the caller of `unmap_caller_4k` (`unmap_callers_hold`); `iommu_frame` shows that
//! the steps of the other families keep every IOMMU table held with its process (`iommu_tables_kept`), and `proc_kept`
//! admits the change of a caller's page table (`caller_table_changed`). `world_allowed` gains `enter_ranges_wf` (G24), the
//! well-formed 4K ranges of the BAR map and 2M enter steps, which this crate cannot prove.
//! Round 21 (IPC endpoint transfer): `family_ipc_endpoint` adds the transit and finish steps of `send_endpoint` and
//! `receive_endpoint`. The finish needs the payload endpoint unlocked, which other cpus hold across steps, so the transfer
//! stays out of `in_world` and has the conditional theorem `world_quiescent_behavior_implies_ipc_endpoint_never_blocked`
//! (hypothesis `ipc_endpoint_wanted_free`). `world_inv` gains `ipc_endpoints_hold` (the transfer holds its peer, which
//! `thread_kept` now freezes in its payload too), and `world_allowed` gains `endpoint_transit_source_valid` (G25).
//! Round 22 (`share_caller_4k`): `family_share_caller` adds the pager's caller share. Its directory and leaf steps are the
//! `Share4k` labels of `new_process_label`, routed by the acting cpu's origin (`share_caller_step`); `in_new_process` no
//! longer counts a pager. `sharer_holds_tables` gains `downgrader_fill_ok` (shared at most the range, nothing while the
//! target is write-held, and a filling pager has every target window or caller quota), `other_cpu_unchanged` gains
//! `sharer_counts_same`, `holder_refs_kept` freezes the quota of held threads, and `world_inv` gains `share_callers_hold`.
//! `world_allowed` gains `pager_caller_idle` (G27), and the world steps the successor-state restriction `share_directory_room`
//! (G26, `world_post_allowed`).
//! Round 23 (IPC pages): `family_ipc_pages` adds the pages transfer. It waits for both page tables before locking them, so it
//! stays out of `in_world` and has the conditional theorem `world_quiescent_behavior_implies_ipc_pages_never_blocked`
//! (hypothesis `ipc_pages_wanted_free`). After locking it is a downgrading sharer like the pager, whose lemmas now hold for
//! both (`downgrader_fill_ok` with the payer `sharer_payer`); `world_inv` gains `ipc_pages_hold`, `proc_kept` and
//! `held_procs_kept` admit the change of the transit peer's table (`transit_peer_table_changed`), and `world_allowed` gains
//! `ipc_pages_allowed` (G28 to G31).
//! Round 24 (killed-thread reclaim): `kill_label` and `exit_label` gain the five reclaim steps each (`kill_reclaim_label`,
//! `exit_reclaim_label`). `reclaim` states what any reclaim step of `d` changes (`reclaim_frame`): killed threads `d`
//! write-holds, the unlocked caller of such a thread (woken onto shard `d`, or taken over), unlocked endpoints, and
//! container sets, run queues, and 4K quotas; it removes at most one killed thread `d` write-holds, so `kill_d_frame` admits
//! that removal. A removed thread belongs to no process by the successor state's ownership facts, which
//! `world_step_implies_world_inv_kept` now takes (every state of a world behaviour has them). Zombie reclamation concludes
//! "reclaimed, or removed at some index in between", since a removed pointer can be reused. `reclaim_enabled` proves the
//! conditional theorem `world_quiescent_behavior_implies_reclaim_never_blocked` (wanted objects free:
//! `reclaim_wanted_free`; thread shape: `reclaim_room`, gaps G32 to G34). Kill and exit stay out of `in_world`; `bounds`
//! shows every reclaim step is a middle step of its call's trace spec, whose bounds count it.
//! Round 25 (kernel round of 2026-11-30, `new_container`): the kernel now states what G24 and G25 needed, so
//! `enter_ranges_wf` and `endpoint_transit_source_valid` leave `world_allowed`, and `pager_caller_idle` (G27) keeps only the
//! clauses no pre states. `family_new_container` adds `new_container` and `new_container_with_endpoint`: its share steps are
//! routed by origin like the pager's (`new_container_step`; `in_new_process` no longer counts origin `NewContainer`), and
//! `world_base_inv` gains `new_container_locks_held`. Other cpus keep its holds because `foreign_holds_kept`,
//! `object_locks_same` and `kill_d_frame` keep a cpu-set write hold of another cpu (the flush steps are guarded since
//! 35127346), and `kill_frame` and `kill_d_frame` keep every container with its root process and parent (`containers_kept`).
//! `sched_frame` and `cpu_frame` admit a new container with empty shards and no kill mark, and `others_slices_same` speaks
//! only of write-locked cpus, since publishing moves an unlocked Off cpu. The family stays out of `in_world`: its
//! conditional theorem `world_quiescent_behavior_implies_new_container_never_blocked` takes `new_container_transfer_ready`
//! (G35).
//! Round 26 (dangling-caller reply, family 11): `family_reply_dangling` adds the take-over, reclaim, and release steps of a
//! reply to a dangling caller. Its reclaim step is any killed-thread reclaim step, whose `reclaim` frame gives the kill
//! frame of its cpu; the run-step lemmas of the reclaim chain take it, woken or not. Its release pre names only the cpu and
//! its running thread, so `world_quiescent_behavior_implies_reply_dangling_never_blocked` needs no hypothesis; its trace
//! specification bounds no number of reclaim steps, so it stays out of `in_world` and `WorldCall`.
//! Round 27 (derived U facts, fd36d2e2): `kernel_u_ownership_wf` gains facts proved from the kernel invariant, so the
//! container quota room (G8), the process depth room (G21), a queue head's well-formed Pages range (G28), a last endpoint
//! reference without waiters (G11, G32), and a killed thread's caller link and missing callee (G33, G34) leave the crate:
//! `new_process_depth_room` and `ipc_pages_peer_range_wf` leave `world_allowed`, `kill_retire_quota_room` leaves
//! `kill_wanted_free`, and the exit and reclaim never-blocked theorems lose `exit_endpoint_room` and `reclaim_room`.
//! Round 28 (G35): every Off cpu is unlocked (`off_cpus_unlocked`, part of `world_base_inv`; `world_quiescent` now asks it
//! of the start), every world step has `off_cpus_frame` (part of `cpu_frame`, proved without the run-queue invariant by
//! `world_step_implies_cpu_frame`), and `new_container_holds_at` keeps the recorded transfer cpu an Off cpu of the creator's
//! container, so the publish step is always enabled: `new_container` joins `in_world` and `WorldCall` (bound `4 * len + 3`)
//! and its never-blocked theorem is unconditional.
//! Round 29 (G20 (ii)): a cpu outside every syscall runs a thread without syscall progress (`outside_progress_none`, part of
//! `world_base_inv`; `world_quiescent` asks it of the start), kept through `progress_frame` and `own_progress_frame` in
//! `cpu_frame`, so `offline_hold_at_rest` keeps only the lock half (G20 (i)).
//! Round 30 (kernel 234433b9, G20 (i)): `cpu_offline_check_hold_step_pre` states that the cpu does not write-hold its
//! running thread, so `offline_hold_at_rest` leaves `world_allowed`.
//! Round 31 (kernel 4d71bd1b, G27): the fill-enter pre of `share_caller_4k` states that the caller records no progress, and
//! the release pre that the caller is another thread, waiting for its page-fault reply without progress, so
//! `pager_caller_idle` leaves `world_allowed`.
//! Round 32 (kernel 4d71bd1b, G29 to G31): the pages read-lock pre (user ranges) and downgrade pre require every 2M window of
//! the target range, and `ipc_pages_held` the channel write-held by the acting cpu, so `ipc_pages_allowed` is gone, and with
//! it `world_allowed`: the only restriction left is `world_post_allowed` (G26).
//! Round 33 (kernel 234433b9): `kernel_u_dangling_thread_reclaimed` states that no process lists the removed thread, so
//! `reclaim_frame` records it and the invariant step and the kill, exit, and dangling-reply lemmas no longer take the
//! successor state's ownership facts; `outside_progress_none` reads a running thread only where the thread map has it, and
//! `reclaim_held` asks that no process lists the held thread.
//! Round 34 (`kill_container`): the eleven `KillContainer*` labels join the world (`kc_label`); a container killer walks the
//! processes of its target with the `kill_process` labels (stage `Process`). `in_kill` covers both kills, `kill_holds` adds
//! `kc_holds` (its cpu, own container, target container, the parent chain `kc_chain` between them, and the facts of its
//! stage) and generalises the process walk (`kill_walk_holds`: a container kill holds every ancestor of its process target),
//! and `kill_world_inv` gains `killed_ctns_held` (a marked container lies on its killer's chain); `world_quiescent` asks that
//! no container is marked. `kill_container` proves a container step's own facts and its enabled step at each container
//! stage. `world_quiescent_behavior_implies_kill_never_blocked` now covers container killers
//! (`world_quiescent_behavior_implies_kill_container_never_blocked`; for a process killer the container labels in
//! `kill_enabled` are never enabled, `process_killer_enabled_implies_kill_label_enabled`). `world_post_allowed` gains
//! `kc_allowed` (G36 to G38). The frames keep containers (`containers_kept`: removal only of a marked container the
//! stepping cpu holds, marks only by it, processes and children of a container without processes that it does not hold,
//! cpus moving only into containers with processes), `cpu_frame` admits the cpu-set mark of a container without processes,
//! a retired container, and Off cpus moved under the killer's cpu-set hold, and the scheduling theorem keeps its statement
//! through `kc_marks_ok`. `bounds` splits a container kill's trace; its step count stays relative (G39), and the container
//! kill stays out of `in_world` and `WorldCall`, as the process kill does. Root-process zombies are reclaimable now in
//! world behaviours, but `zombie_reclaim` still covers only non-root ones.
//! Round 35 (kernel 71db417f, PCID counters): the PCID allocator lock is step-internal and outside U, a container's free PCIDs
//! are a stack, process creation pops its PCID at entry into its progress, and exit and zombify push a PCID back only when no
//! other live process of the container has it. `new_process_holds`, `exit_wanted_free`, `kill_wanted_free` (zombify) and
//! `kc_wanted_free` (retire) drop their PCID allocator clauses, the frames drop the allocator hold, and `thread_exit` loses
//! its lock-allocator step. `new_process_share_pcid` (syscall 74) joins the world with process creation: its enter step
//! (`NewProcessSharePcidEnter`) records the caller's PCID, and its publish, share, and finish steps are those of
//! `new_process`; `NewProcessCall` selects it with `share_pcid`, bounded by the same `4 * len + 3`.
//! Round 36 (kernel fbe73be3b, empty-tombstone kill): a dead thread keeps no descriptors and no caller and is freed in one step
//! by whoever reaches it. The kill walks a first thread waiting for its reply by write-locking it, dropping its descriptors
//! one per step (`KillProcessWaiting*`), and cutting it loose alone, waking its live caller, or freeing its dead caller
//! (`KillProcessDangling`, `KillProcessDanglingCallerWoken`, `KillProcessDanglingCallerFreed`, after `KillProcessLockDeadCaller`
//! when the cache must be drained); `kill_thread_wanted` names the endpoint of the lowest descriptor and the caller, and
//! `kill_enabled` covers each case. `reclaim_thread_kept` admits the waiting thread write-locked, so those steps and the
//! killed-thread dead-caller lock and free have the `reclaim` frame. The dead-caller reply path is a lock step and a free
//! (`family_reply_dangling`, at most two steps), `thread_exit` frees a dead caller inside its entry and has no reclaim labels,
//! and `world_post_allowed` gains `reply_waiters_idle` (G41; G40 and G42 closed by the step texts of fbe73be3b). The held-cpu
//! exit entry (`ThreadExitEnterHeld`, `ThreadExitDanglingCallerLocked`) stays out of the world.
//! Round 37 (kernel 96163b2f9, G41): `Thread::inv` states that only a running thread records progress, so a thread waiting
//! for its reply records none, and `kernel_u_ownership_wf` carries it as `kernel_u_progress_only_running_wf`, so
//! `reply_waiters_idle` leaves `world_post_allowed`.
//! Round 38 (kernel c6d56db24, container lock as its own step): `new_endpoint`, the container quota moves, the child hotplug requests and
//! `iommu_unmap_4k` open with the container lock step (`ContainerLock`), which write-locks the cpu and its container, and
//! close, when nothing else closes them, with the release step (`ContainerRelease`); both are pilot labels. Between the two
//! a cpu holds its cpu and nothing of its running thread (`in_container_hold`, inside as the offline check's window is).
//! `alloc_quota_4k` is two steps and `new_endpoint` four; call bounds grow by one or two. `single_step_frame` admits a
//! step that starts from the held cpu and container (`held_idle`) and releases both. The holder of a container is
//! `container_holder`, from its lock step to its release or quota step; `container_owner_held`, `container_lock_held`, the
//! release theorems and the contention counts are stated for it, and theorem (c) assumes no container lock step of a
//! shallower process. U lets a cpu inside another call take these steps only from an idle running thread: the steps' pres
//! say the cpu does not write-hold it, and a thread with progress is write-held by its own cpu (`held_label_step_implies_thread_idle`).
//! Round 39 (kernel c6d56db24, the cpu kill mark at commit points): the kill forces a running victim's cpu to idle
//! in two steps, `KillProcessMarkCpu` (write-lock and mark the cpu) and `KillProcessCpuToIdle` (unmark, idle, release), and
//! the cpu stays write-held by the killer and marked between them while it runs the victim outside a kernel step and takes
//! trap and register events. `kill_label` lists the mark step; a running victim's wanted cpu is unlocked or write-held by its
//! killer (`kill_victim_wanted`). Only a cpu write-held by itself runs inside its kernel step (`locked_cpus_in_step`); a cpu
//! write-held by another is the marked cpu of a running victim (`victim_cpus_held`, part of `world_inv`), stepped only by its
//! environment events (`victim_env_frame`) and its killer's two steps, which `others_kept` and `kill_d_frame` exempt and
//! `cpu_frame` / `cpu_locks_frame` describe. Hypothesis (1) counts a would-pull-nothing orphan tick only while the cpu is
//! unmarked (S3); the scheduling proof's served-shard cpu is unmarked by `stuck_ctx_implies_shard_cpu_unmarked` (a marked cpu
//! runs a marked thread, `kc_marks_ok`, which (3b) excludes).
//! Round 40 (G37, G38, kernel side): `kc_kernel` proves from the kernel invariant that every container has room for the
//! object pages a container kill's retire step credits to it and that the root process of a container with processes has no
//! parent, and that with the kill invariants these give the G37 and G38 parts of `kc_allowed`. The restriction stays in
//! `world_post_allowed` until `kernel_u_ownership_wf` carries the two facts.
//! Round 41 (G37, G38 closed by a kernel-proved per-state fact): the two facts are `kernel_u_kill_container_facts` (opaque,
//! `kc_kernel`), a condition of `world_step` on every step's start state next to `kernel_u_ownership_wf` and, like it, proved
//! of the projection of every well-formed kernel (`kernel_wf_implies_u_kill_container_facts`); `kc_allowed` keeps only the
//! pages part (G36), and `kc_allowed_at` derives the other two clauses of each container killer from the new predicate.
//! The predicate lives in this crate only; `kernel_u_ownership_wf`, noninterference and usermem are unchanged.
#![feature(adt_const_params)]

use vstd::prelude::*;

use veriflat_kernel_core::*;
use veriflat_u_facts::*;
use veriflat_noninterference::{StepLabel, labeled_step};

pub mod behavior;
pub mod pilot;
pub mod route_explicit;
pub mod temporal;
pub mod route_temporal;
pub mod trace;
pub mod contention;
pub mod pagetable_locks;
pub mod fill_quota;
pub mod frame;
pub mod family_traced;
pub mod family_alloc;
pub mod family_new_thread;
pub mod family_cpu;
pub mod family_pci;
pub mod family_schedule;
pub mod family_env;
pub mod family_split_merge;
pub mod family_kill;
pub mod kill_enabled;
pub mod kill_frame;
pub mod kill_steps;
pub mod kill_own;
pub mod kill_container;
pub mod kc_kernel;
pub mod reclaim;
pub mod reclaim_enabled;
pub mod sharer_tables;
pub mod family_new_process;
pub mod family_new_container;
pub mod family_reply_dangling;
pub mod family_exit;
pub mod exit_own;
pub mod family_offline;
pub mod family_ipc;
pub mod family_call_reply;
pub mod family_map_1g;
pub mod family_pci_bar;
pub mod family_map_2m;
pub mod family_iommu;
pub mod family_unmap_caller;
pub mod iommu_frame;
pub mod family_ipc_endpoint;
pub mod family_share_caller;
pub mod family_ipc_pages;
pub mod bounds;
pub mod world;
pub mod run_queue;
pub mod run_steps;
pub mod run_queue_steps;
pub mod sched_frame_steps;
pub mod sched_frame_kill_steps;
pub mod run_measure;
pub mod run_fair;
pub mod zombie_reclaim;

pub use behavior::*;
pub use pilot::*;

verus! {
global size_of usize == 8;
}
