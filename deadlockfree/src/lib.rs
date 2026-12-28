//! Lock-order deadlock freedom over the kernel's own `KernelK` and `LocalContext`.
//!
//! # 1. What the theorems state
//!
//! `two_aligned_acquirers_with_ordered_wants_implies_no_wait_cycle` (two cpus),
//! `aligned_acquirers_with_ordered_wants_implies_no_wait_cycle` (a ring of any length, every edge a holder edge) and
//! `aligned_acquirers_with_holder_or_same_want_edges_implies_no_wait_cycle` (a ring whose edges are holder edges or
//! same-want edges, `holder_or_same_want_edge`, at least one a holder edge) state that cpus whose contexts are aligned
//! with one kernel state cannot wait on each other in a cycle. Their `requires` clauses and how each is discharged:
//! - `krnl.inv()`: **Verified**, every locker requires `old(self).inv()` and `kernel_step_boundary_raw` re-establishes it.
//! - `typed_lock_maps_aligned(krnl, lctx_i)` for every cpu: **Verified** per cpu by every locker, unlocker and
//!   `kernel_step_boundary_raw`; that all cpus align with the same `KernelK` at one instant is **TCB** (a).
//! - each cpu is in the Acquire phase: **Verified**, `wlock_requires` (`src/locks/lock_cell.rs`) and each locker
//!   require it (the deletion test shows the theorems do not use it).
//! - holder edge, `typed_lock_entry(obj) is Some` for the next cpu's wanted object: follows from alignment once the
//!   physical lock word is held, which is **TCB** (b).
//! - each wanted id is at most `kernel_obj_lock_id(krnl, obj)` (equal except for containers): for mapped pages, the guard
//!   lemmas of section 4 (**Verified**) plus the guard each waiter holds, which section 4 lists in each waiting
//!   function's `requires`; for containers, **TCB** (b) (section 5); for the other families, **Argued** (a).
//! - `lock_id_acyclic(want)` for each cpu: **Verified** at every call site of a blocking primitive, **Argued** (b).
//! - same-want edge (a cpu waits behind a per-cpu reader-lock writer that has not taken every slot): **TCB** (b).
//!
//! # 2. TCB
//!
//! - (a) Step atomicity. At any instant every cpu's `LocalContext` aligns with the same `KernelK`: each top-level field of
//!   `KernelK` is touched only under its lock (the `&mut KernelK` aliasing argument), and the external_body
//!   `kernel_step_boundary_raw` (`src/kernel/kernel_k_define_spec.rs`) hands each cpu a state that satisfies `inv`,
//!   keeps its held objects (`kernel_step_boundary_framing`, same file) and stays aligned with its context. In
//!   particular a cpu spinning in a lock word still holds, at every instant, what it held when it called the locker.
//! - (b) The external_body lock words in `src/locks/lock_inner_t.rs` implement their contracts: a cpu holding the word
//!   has the typed entry, and a waiter spins only while another cpu holds it. This includes the per-cpu reader-lock
//!   writer (`wlock_unless_killed_with`), which sets `SLOT_PENDING` and takes the slots one by one; the pending state is
//!   not in `KernelK`, so a cpu blocked behind it enters the theorem as a same-want edge. It also includes the per-cpu
//!   reader-lock reader that gives up on a mark (`rlock_unless_killed`): it spins only while its own slot is busy, polls
//!   slot 0's kill mark while spinning, and returns as soon as it sees the mark. It also includes the dynamic container
//!   lock word (`dynamic_wlock`) and the killable lock words of section 5.
//! - (c) The NMI handler (`handle_nmi` in `boot/kernel/src/platform.rs`) serves every pending flush request, takes no
//!   lock, and NMIs arrive whatever the interrupt flag, so the flush waits in `veriflat_remote_flush_pcid` and
//!   `veriflat_remote_flush_va_range` (same file) end.
//! - (d) `ipi_remote_running_to_idle_raw` (`src/cpu/atomic_pcid_cr3.rs`): its contract requires the target outside a
//!   kernel step (`!(cpu_op[cpu_id] is InStep)`, so its interrupt flag is set) with its cpu lock marked; the target takes
//!   the IPI and acknowledges in its idle loop (`acknowledge_running_to_idle` in `platform.rs`).
//! - (e) The IOMMU completes every queued invalidation, so the holder of `INVALIDATION_LOCK` (`boot/kernel/src/iommu.rs`,
//!   taken by `acquire_invalidation_lock`), a leaf lock outside `LocalContext` whose holder only polls hardware,
//!   releases it.
//! - (f) Interrupts are delivered: the maskable IPIs of (d) and the wake-up IPIs of `ipi_wake` and
//!   `ipi_wake_for_work` (`src/cpu/cpu_ipi.rs`) reach their targets (TrustedBase §6.7, HW5).
//! - (g) The trap layer's halt (`halt_until_interrupt` in `src/cpu/cpu_ipi.rs`, whose hook
//!   `veriflat_enable_interrupts_and_halt` in `boot/kernel/src/platform.rs` executes `sti; hlt`; called only by the idle
//!   loop and the Off wait right after a kernel step that left interrupts off; no verified code halts) returns after the
//!   event that ends it (TrustedBase §6.7, HW3).
//!
//! # 3. Argued
//!
//! - (a) A spinning cpu's wanted id stays the K id. The locker computes the id from the current `KernelK` in the step that
//!   starts the spin (`lock_id_acyclic(k.<family>.lock_id_by_*(obj))`, the locker per family is in `lock_order.rs`), and
//!   the waiter reaches the object only through objects it holds or their read-only owner data, which the step boundary
//!   keeps. A victim thread of a killer whose state is unknown is ordered by depth: `wlock_kill_victim_thread`
//!   (`locker_unlocker_thread.rs`) requires the victim deeper than the killer's cpu (`killer_any_thread_lock_context`)
//!   and proves `lock_id_acyclic` from that before spinning, for every non-killed state of the victim.
//!   Re-keying: an id changes only by `update_lock_id` (`src/locks/local_context.rs`), in the Release phase, on an
//!   object the cpu write-holds. The theorems may be instantiated with each want set to the wanted object's current K
//!   id, so what a waiter needs is that every lock it holds stays below that id; a re-key that raises the id keeps this,
//!   and so does any re-key of an object whose locker proves `lock_id_acyclic` from depth for every state (killed-victim
//!   threads, `wlock_cpu` targets in a deeper container). Ids order owner first (Some below None), then the major.
//!   The sites below are examples of each category, not a complete list of `update_lock_id` calls.
//!   Raising or equal, no effect: thread RUNNING to SCHEDULED, blocked or idle, blocked or IPC_TRANSIT to SCHEDULED,
//!   rebalance moves (`schedule_switch_commit`, `ipc_finish_endpoint_transit`, `rebalance_pull_move_head`);
//!   thread RUNNING to ZOMBIE at a refused exit (`thread_exit_running_to_zombie`); cpu Running to Idle and Idle to Off
//!   (`cpu_offline_commit_take_cpu_off`); page owned to typed, mapped to free, and typed to free or merged
//!   (`create_endpoint_from_staged_page`, `remove_last_4k_mapping_to_allocator`).
//!   Lowering, by transition:
//!   - thread endpoint-waiting to IPC_TRANSIT or RUNNING: no waiter at the old id; others reach the thread through its
//!     endpoint queue, whose lock the re-keyer holds, or as a kill victim (depth) (`ipc_begin_endpoint_transfer`,
//!     `ipc_call_handoff`).
//!   - thread reply-waiting to RUNNING: no waiter at the old id; only its callee (the re-keyer's held running thread) or
//!     a killer holding that callee as its waiting victim (`wlock_kill_victim_caller`) reaches it (`ipc_reply_handoff`).
//!     A reply-waiting thread's id carries its call depth in the minor (major 997, minor `call_depth` zeros, then 1, then
//!     its address), so a callee held while its caller is locked orders below that caller
//!     (`call_depth_lock_rank_deeper_implies_ranked_lock_minor_lt`).
//!   - thread SCHEDULED to RUNNING: no waiter at the old id; the re-keyer holds the scheduler shard that queues it, which
//!     a scheduler user or rebalance (holding every shard up to the victim's) must hold (`schedule_switch_commit`).
//!   - thread marked killed (to the minimal id): no edge, section 5 (`mark_thread_kill`).
//!   - cpu Off to Idle: no waiter at the old id; `wlock_off_cpu` requires the cpu set write-held, which the re-keyer
//!     holds, `wlock_cpu` excludes Off, and `wlock_own_cpu` waiters hold nothing (`syscall_cpu_online`).
//!   - cpu Running to Running at another process (`schedule_switch_commit`, `ipc_handoff_switch_to_thread`): no re-key
//!     while a waiter spins; `wlock_cpu` has two callers: the kill_process one (`kill_mark_running_victim_cpu`)
//!     write-holds the marked victim thread running there, and a switch must re-key that thread under its lock; the
//!     kill_container one (`kill_container_move_cpu_lock`) takes an Idle target in a deeper container, ordered by depth
//!     for any state.
//!   - thread reply-waiting to DANGLING (major 998) at the kill's cut: no waiter at the old id; the victim is reached only
//!     through its process, which the killer write-holds, or as the caller of its callee, which then waits on the new id.
//!     A dead thread is freed in one section by whoever holds its callee (reply, reply_and_receive, thread exit, the
//!     killed-thread reclaim); nothing re-keys it.
//!   - `fresh_to_scheduled` (`process_subsystem_create_scheduled_thread`, `retype_boot_root_thread`): raises, RUNNING to
//!     SCHEDULED, on a thread born held by retype that no other cpu can know yet.
//!   - idle cpu moved to an ancestor container, (Some c, None) to (Some ancestor, None)
//!     (`kill_container_move_cpu_commit`): no waiter at the old id holding a lock; `wlock_own_cpu` waiters hold nothing,
//!     the kill_process `wlock_cpu` caller needs a running victim on the cpu, the kill_container one needs the cpu's
//!     owning set, which the re-keyer write-holds, and `wlock_off_cpu` needs Off.
//!   - page free to owned at allocator pops (`pop_stage_2m_page` and the 4K and 1G pops): no waiter at the old id; the
//!     popper holds the cache or pool list holding the page, and every free-page locker holds that list: pops, drains and
//!     refills (both lists), `merge_2m` (`freeze_merge_2m_sources` locks every 4K source list), `split_2m` (the 2M list)
//!     and kill_container drains and moves (the killed container's lists, `kill_container_pages_move_{4k,2m,1g}`).
//!   - a waiter on a mapped page: section 4.
//! - (b) Every blocking primitive requires `lock_id_acyclic` of the id it spins on, so every call site proves it
//!   (Verified); `l2_entry_lock` (`src/pagetable_concurrent/l2_entry_lock_t.rs`) does not, and its caller `lock_window`
//!   (`pagetable_concurrent_lock.rs`) does; `wlock_kill_victim_thread` proves it in its own body. So do, for an unmarked
//!   object, `rlock_cpu_set_unless_killed` (`locker_unlocker_cpu_set.rs`, from its requires: every held cpu set is below
//!   the wanted one or marked, and no scheduler, needflush or allocator lock is held), which the orphan pull calls under
//!   its own cpu lock (`rebalance_orphan_pull_lock_cpu_set`), and `wlock_scheduled_thread_unless_killed`
//!   (`locker_unlocker_thread.rs`), re-audited with its weaker requires: the cpu's process and thread lock maps are only
//!   subsets of its current process and thread, and cpu sets may be held; its body still proves the thread's id above
//!   every held one (callers `schedule_lock_queue_head`, `rebalance_pull`, `rebalance_orphan_pull_locked`).
//! - (c) Primitives that never wait add no edge: `downgrade` (`lock_inner_t.rs`), locks born held by retype, and
//!   `l2_entry_lock` of an unpublished L2 page (`create_entry_l3` in `pagetable_concurrent_impl_base.rs`).
//! - (d) From no wait cycle to no cpu waiting forever: every holder releases because every syscall finishes in finitely
//!   many steps; every exec loop and recursion carries `decreases` (repository rule), and the `liveness` crate gives the
//!   U-level step bounds per syscall. The spin locks are not fair, so no theorem states that a particular waiter
//!   eventually wins; that is out of scope.
//!
//! # 4. Waiters on a mapped page
//!
//! The case: a cpu W computes a mapped page's id (major `MAPPED_PAGE_LOCK_MAJOR`) and spins on it; meanwhile another cpu
//! removes the page's last mapping (the page becomes free, a raise), and an allocator pop then takes it (owned, major 1, a
//! lowering). W's wanted id would then be above the page's K id.
//!
//! Every kernel function that waits on a mapped page reaches it through a leaf that names it, and holds the guard of
//! that leaf: the table write lock, the table read lock plus the leaf's window write lock, or the IOMMU table write lock.
//! Removing the leaf needs the same guard, so while W holds it the page keeps that leaf and stays mapped.
//!
//! What is verified, in `lock_order.rs`: `aligned_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id`
//! (4K leaf), `aligned_2m_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id`,
//! `aligned_1g_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id` and
//! `aligned_iommu_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id` state that a cpu aligned with
//! `krnl` that holds the guard of a leaf naming page `pg_idx` sees that page at exactly the mapped-page id
//! `(None, None, MAPPED_PAGE_LOCK_MAJOR, [pg_idx])`, which is the id `wlock_page` checks for a mapped page. For mapped
//! pages these lemmas justify the hypothesis `want <= kernel_obj_lock_id` of the ring theorems of section 1; the ring
//! theorems themselves keep that hypothesis and are not restated over the guard.
//!
//! Where the guard is in the waiting function's own `requires`:
//! - table write: `reclaim_nonempty_{4k,2m,1g}_page`, `kill_reclaim_nonempty_{4k,2m,1g}_page_scoped`;
//! - table read plus the leaf's window write: `reclaim_unmapped_4k_page_in_window`,
//!   `reclaim_unmapped_2m_page_in_window`, `map_shared_page_into_iommu_4k` (its window clause came with commit
//!   95333998), and, when the source table is read-held, `share_mapping_4k_source_owner_check_at` and
//!   `share_one_mapping_4k_copy_leaf` (their window clauses came with commit 44fabad4);
//! - IOMMU table write: `reclaim_unmapped_iommu_4k_page`, `reclaim_detached_iommu_4k_page`,
//!   `kill_reclaim_unmapped_iommu_4k_page_scoped`.
//!
//! With those clauses no mapped-page waiter remains whose guard is only argued. The other `wlock_page` callers lock
//! pages that are not mapped: free pages under their list (allocator pops, drains and refills, `merge_2m`,
//! `kill_container_pages_move_{4k,2m,1g}`), page-table pages (the kill_process retire locks,
//! `reclaim_hidden_l1_page_in_window` and its `_wlocked` variant, `mmap_1g_reclaim_table_page`), thread pages
//! (`reclaim_dangling_thread`, `free_dead_caller`, the thread-exit finish) and endpoint pages (`release_endpoint_last_reference`).
//!
//! What stays trusted: that W, while spinning, still holds the guard it held when it called the locker. That is the
//! instant-alignment assumption, TCB (a).
//!
//! # 5. Side conditions that reduce to the TCB or are verified
//!
//! - Containers: the want `dynamic_container_lock_id(.., r)` is at most the K id because the lock word waits only while
//!   the holder's recorded owner `h >= r` and returns `DepthConflict` when `h < r` (`dynamic_wlock` in
//!   `lock_inner_t.rs`): **TCB** (b).
//! - Marked (killed) objects have id (Min, Min, `KILLED_LOCK_MAJOR`, minor). Killable waiters return as soon as they
//!   see `WORD_KILLED` or `SLOT_KILLED`, so they add no wait edge: **TCB** (b). `unkill` requires the Acquire phase, as the
//!   first release of its section; the killer enters the Release phase right after it and so acquires nothing before it
//!   unlocks, and plain per-cpu reader-lock readers (`rlock`), which do not check the mark,
//!   require `lock_id_acyclic` against the marked (minimal) id: **Verified**. `rlock_unless_killed`
//!   (`has_kill_state_rlock_unless_killed` in `locked_points_to.rs`; wrapper `rlock_cpu_set_unless_killed`) returns as
//!   soon as it sees the mark and requires `lock_id_acyclic` only when the object is unmarked, like
//!   `wlock_unless_killed`; a reader stopped by a writer's pending bit is a same-want edge, as for plain readers.
//! - A halting cpu holds no lock: the trap layer halts only between kernel steps, after the step's last release, so no
//!   cpu waits on it (glue, TCB); the halt itself is TCB (g).
#![feature(adt_const_params)]

use vstd::prelude::*;

use veriflat_kernel_core::*;

pub mod lock_order;

pub use lock_order::*;

verus! {
global size_of usize == 8;
}
