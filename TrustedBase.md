# Trusted computing base

This document lists what the verification of VeriFlat does not check. A verified result holds only if every item below
behaves as stated. It covers the trusted items inside the verified sources (`src/`), the assumptions on the boot glue,
the hardware and the environment, the unverified components, and the hypotheses of the theorems on branch `proofs`. The
items, the counts of §1 and the line numbers of §9 were collected from the code of `interrupt-model` 7c8364b77 (column
`main` of §1) and `interrupt-model-proofs` f1469e785 (column `proofs`: the kernel's trusted items are the same and the
theorem crates add none); the counts exclude comments. The fixes that landed in c6d56db24 changed trusted contracts
(§3.2, §3.6) and the trap layer (§6.3), not the set of trusted items. The idle-loop fix of 44f7db668 removed one trusted
item, `halt_until_ipi` (an `external_body` function and its platform hook `veriflat_halt_until_ipi`): no verified code
halts, and the trap layer alone decides to halt (§6.2). The interrupt model (branch `interrupt-model`, not yet approved)
adds five trusted items and the uninterpreted `cpu_present` (§3.6), the platform hook
`veriflat_enable_interrupts_and_halt`, five environment events (§5), and the hardware facts, glue duties and platform
assumptions of §6.7. It changes the contracts of ten existing trusted items, each of which now states what it does to
the interrupt state and the halt decisions (§3.6): `CpuLockedArray::wlock_own_cpu_enter_step` and
`exit_step_wunlock_own_cpu`, `CpuOpArray::enter_step`, `exit_step`, `ipi_running_to_idle` and `mark_idle_after_wake`,
`ipi_wake`, `ipi_remote_running_to_idle_raw`, `flush_remote_pcid` and `flush_remote_va_range`; `ipi_wake` and
`mark_idle_after_wake` also require the target present, and the step entry ensures the own cpu present. It changes the
boot contract too (§4): every cpu's interrupt flag clear, no cpu halted, no halt decided, and `cpu_present(0)`. The trap
layer still alone decides to halt, through the trusted `halt_until_interrupt`, and only right after a verified step that
found no work and decided the halt (§6.2). A changed contract or a new trusted item needs the owner's approval
([style-and-discipline.md](.agents/skills/veriflat-proof/references/style-and-discipline.md), "Proof discipline").

## 1. Counts

| Kind | `main` | `proofs` |
|---|---|---|
| `#[verifier::external_body]` | 172: 152 exec functions, 16 proof functions, 4 structs | 172, the same items |
| `#[verifier::external]` | 1 (`LockCell::new_wlocked_for_retype`) | 1 |
| `uninterp spec fn` | 10 | 10 |
| `assume_new` in `src/` | 65 on 53 lines: 61 `Tracked::assume_new`, 4 `Ghost::assume_new` | 65 |
| `assume_new` in the boot glue (`boot/kernel/src/`) | 66 on 35 lines: 52 `Tracked`, 14 `Ghost` | 66 |
| `assume(...)`, `admit()`, `assume_specification`, `external_fn_specification` | 0 | 0 |
| Boot-only constructors sealed by `requires false` | 5 | 5 |
| Platform hooks declared in `src/` (`extern "C"`) | 12 | 12 |
| Environment events (`kernel_k_*` in `src/kernel/kernel_env_step_spec.rs`) | 18 | 18 |
| Trusted items in the theorem crates | - (not on `main`) | 0 of every kind above |

Every `assume_new` in `src/` lies in an `external_body` function except one line: the three `Ghost::assume_new()` of
the `#[verifier::external]` function `LockCell::new_wlocked_for_retype` (`src/locks/lock_cell.rs`). The boot glue is
built by plain `cargo` and never verified, so every `assume_new` there creates a ghost value or token that no tool
checks.

The counts can be re-derived with `git grep` from the repository root:

```sh
git grep -h -E '^\s*#\[verifier(::|\()external_body' -- src | wc -l                   # 172
git grep -h -E '^\s*#\[verifier(::|\()external(\]|\))' -- src | wc -l                 # 1
git grep -h -E '\buninterp\s+spec\s+fn' -- src | grep -v -E '^\s*//' | wc -l          # 10
git grep -h -E '\bassume_new\b' -- src | grep -v -E '^\s*//' | wc -l                  # 53 lines
git grep -h -E '\bassume_new\b' -- src | grep -v -E '^\s*//' | grep -o assume_new | wc -l   # 65
git grep -h -E '\bassume_new\b' -- boot | grep -v -E '^\s*//' | grep -o assume_new | wc -l  # 66
git grep -h -E '\b(assume|admit)\s*\(|assume_specification|external_fn_specification' -- src boot | grep -v -E '^\s*//' | wc -l  # 0
```

On `proofs`, add the theorem crates (`noninterference liveness usermem deadlockfree pagesafety`) to the paths.

## 2. Toolchain and build checks

- Verus, the fork in submodule `verus` (commit 820e92f7a, branch `veriflat-verus-perf-series`): the verifier, the
  erasure of ghost code, and `vstd`, whose own `external_body` items and axioms are trusted.
- Z3 4.16.0 (`verus/source/z3`).
- The Rust compiler 1.99.1 (`boot/rust-toolchain.toml`): code generation, `asm!`, atomics, and the layout that the
  compile-time `const _: () = assert!(...)` checks in `src/` rely on.
- Scripts that check the built images, not proofs:
  - `boot/tools/check-kernel-soft-float.sh`: the kernel ELF has no x87, MMX, SSE, AVX or AVX-512 instruction outside
    the boot FP setup, the four `CpuFpControl` primitives and the running-to-idle handler.
  - `boot/tools/check-dom0-fp-scope.sh`: dom0's root thread contains no FP code outside its FP self-test routines.
  - `boot/tools/check-dom0-log.sh` (run by `boot/run.sh` after every passing boot, and by `boot/run-all.sh` for each
    boot variant): dom0 logged its plan, every planned syscall and check logged `ok` or `skipped` exactly once, only
    the skips the boot's configuration implies, and no error, panic or timed-out wait.
  - `compare-kernel-exec.sh` (`proofs` only): the kernel's executable sections are identical on `main` and `proofs`,
    which carries the ghost-only step-bound clauses.

## 3. Trusted items in `src/`

Each row is one item, grouped by subsystem. "Trusted to" is what the item's contract claims and no proof checks. The
contracts themselves are in the files named.

### 3.1 Lock words (`src/locks/lock_inner_t.rs`, 33 `external_body`)

The runtime lock words have no Verus contract: the traits in `src/locks/lock_inner_traits.rs` are exec only. What
each operation does to the ghost lock state is stated by the primitives of §3.2. `SpinWord` is a lock taken only by
writers; `PerCpuReaderSlots` is a reader-writer lock with one 64-byte slot per cpu (a reader takes its own cpu's
slot, a writer takes every slot in increasing cpu order, slot 0 carries the kill mark).

| Item | `SpinWord` | `PerCpuReaderSlots` | Trusted to |
|---|---|---|---|
| the struct | 1 | 2 (`ReaderSlot`, `PerCpuReaderSlots`) | hold the lock word (`SpinWord`: bit 0 writer, bit 1 kill mark, bits 2-3 owner tag, the rest the owner depth) |
| `new_unlocked` | 1 | 1 | produce an unlocked, unmarked word |
| `new_wlocked_for_retype` | 1 | 1 | produce a word already write-held under the recorded owner |
| `wlock`, `wunlock` | 2 | 2 | take and release the write lock (acquire / release ordering) |
| `rlock`, `runlock`, `rlock_unless_killed`, `downgrade` | - | 4 | take and release the own cpu's slot; refuse a marked lock; turn the write lock into the only read lock |
| `wlock_unless_killed`, `wlock_unless_killed_cli` | 2 | 2 | take the write lock unless it is marked, the `_cli` form with the interrupt flag cleared before the acquisition is visible |
| `try_wlock_and_mark_kill`, `mark_kill`, `unkill` | 3 | 3 | take and mark in one step, mark a held lock, clear the mark of a held lock |
| `wunlock_sti` | 1 | 1 | release, then set the interrupt flag |
| `dynamic_wlock`, `dynamic_wunlock` | 2 | 2 | report a mark, then a holder whose owner is below the requested one, else take the lock under the requested owner; release and clear the owner (`PerCpuReaderSlots` records no owner) |
| `wlock_slot`, `wlock_unless_killed_with` | - | 2 | the writer's slot acquisition with the pending bit, and the shared body of the two `wlock_unless_killed` forms |

The owner encoding (`encode_owner`, `decode_owner`), the word constants, and the inlined fast paths lie outside `verus!`
in the same file: the releases and the first round of `wlock`, `wlock_unless_killed`, `wlock_unless_killed_cli` and
`rlock` run at the call site (`#[inline(always)]`), and a failed first round spins in the `#[cold]` `spin_until`; the
items above and their contracts are unchanged by this.

The spin and compare-and-swap loops of these items (`spin_until` and the loops in `SpinWord::try_wlock_and_mark_kill`,
`SpinWord::dynamic_wlock`, `wlock_slot`, `wlock_unless_killed_with` and `rlock_unless_killed`), and the one in
`l2_entry_lock` (§3.3), carry no `decreases` clause, and Verus does not ask an `external_body` function for one. They
end only when another cpu releases the lock (or marks it, for the operations that refuse a marked lock) and the waiter
then wins the word, so their termination is a hypothesis about the other cpus: that a waiter spins only while another
cpu holds the word is TCB (b) of `deadlockfree`, that every holder releases is its Argued (d) (§8.4), and that the
waiter eventually takes its step is the fairness hypothesis `weakly_fair_witness` of `liveness` (§8.2).

### 3.2 Lock primitives with contracts (`src/locks/`, 37 `external_body`, 1 `external`, 1 uninterpreted)

| Item | File | Trusted to |
|---|---|---|
| `wlock`, `wunlock` | `locked_points_to.rs` | write-lock / release an object without kill mark through its pointer, registering the lock id in `LocalContext` (`wlock_ensures`, `lock_ensures`) |
| `rlock`, `runlock`, `downgrade` | `locked_points_to.rs` | read-lock / read-release / downgrade a reader-writer object for this cpu |
| `wlock_unless_killed` | `locked_points_to.rs` | write-lock an object with a kill mark unless it is marked; a marked object returns `None`, nothing changed |
| `try_wlock_and_mark_kill`, `mark_kill` | `locked_points_to.rs` | take and mark an unmarked object in one step, which ends the Acquire phase; mark an object the caller write-holds, which requires the Release phase |
| `dynamic_wlock`, `dynamic_wunlock` | `locked_points_to.rs` | the dynamic container lock (§2 R9 of [SystemCalls.md](SystemCalls.md)): acquire under the requested owner, which ends the caller's Acquire phase (other cpus read the recorded owner without the lock, so the acquisition is the section's serialization point), or report the mark or a shallower live holder with the lock and the local context unchanged (`dynamic_wlock_ensures` in `lock_cell.rs`); release, which requires the Acquire phase, so it is the first release of its section (`dynamic_wunlock`; the verified `LockedMap::dynamic_wunlock` in `locked_map.rs` passes the same requirement on) |
| `try_wlock_dynamic_and_mark_kill` | `locked_points_to.rs` | `try_wlock_and_mark_kill` of a dynamic object for the killer owner `Min` |
| `has_kill_state_wunlock`, `has_kill_state_rlock`, `has_kill_state_rlock_unless_killed`, `has_kill_state_runlock` | `locked_points_to.rs` | the release and read operations of objects with a kill mark; `rlock` readers do not check the mark, so the caller proves it absent |
| `wlock_unless_killed_array_cell`, `wlock_unless_killed_cli_array_cell`, `has_kill_state_wunlock_array_cell`, `wunlock_sti_array_cell` | `locked_points_to.rs` | the same for cell `index` of a lock array with kill marks (the cpu table), under the lock id derived from the cell |
| `wlock_array_cell`, `wunlock_array_cell` | `locked_points_to.rs` | lock / release cell `index` of a lock array without kill marks |
| `wlock_object_minor`, `wunlock_object_minor` | `locked_points_to.rs` | lock / release an object under the lock id derived from its own minor |
| `unkill` | `locked_points_to.rs` | clear the mark of a cpu lock that its killer still write-holds, as the first release of its section: it requires the Acquire phase, and `mark_kill` requires Release, so a mark and its clear never fall in one section (the verified `LockedArray::unkill` in `lock_array.rs` requires the same); no other object is ever unmarked |
| `take`, `put` | `locked_points_to.rs` | move the payload out of / into a write-held lock cell |
| `borrow`, `borrow_rodata`, `borrow_mut` | `locked_points_to.rs` | borrow the payload or the read-only data of a locked cell; `borrow_mut` keeps lock state, ghost and control, and links the `&mut` to the final value |
| `update_ghost` (proof) | `locked_points_to.rs` | replace the ghost field of a `LockCell` behind its `PointsTo`, lock-free (`update_ghost_ensures`) |
| `LockCell::borrow`, `borrow_mut`, `borrow_rodata` | `lock_cell.rs` | the same borrows on a `LockCell` value |
| `LockCell::new_wlocked_for_retype` (`#[verifier::external]`) | `lock_cell.rs` | build the runtime image of a retyped object, write-held under `control`; unverified, called only by the retype primitives of §3.4, whose contracts supply the ghost state |
| `lock_cell_addr` (uninterpreted), `lock_cell_addr_exec` | `lock_array.rs` | cell `i` of a lock array of `E` cells lies `i` cells past `base` |
| `LockedArray::borrow` | `lock_array.rs` | borrow cell `index`'s payload under a matching lock permission |
| `enter_kernel_view_release` (proof) | `local_context.rs` | close the Acquire phase without changing either held-lock representation |
| `update_lock_id` (proof) | `local_context.rs` | replace one held object's dynamic lock id during Release |

### 3.3 Lock wrappers of embedded lock arrays (24 `external_body`)

| Item | File | Trusted to |
|---|---|---|
| `wlock_quota`, `wunlock_quota`, `borrow_mut_quota` | `src/allocator/page_allocator_lock_t.rs` | lock, release, borrow the quota of a page allocator |
| `wlock_cache`, `wunlock_cache`, `borrow_mut_cache` | same | the same for the per-cpu cache `cpu_id` of a page allocator |
| `wlock_global_pool`, `wunlock_global_pool`, `borrow_mut_global_pool` | same | the same for the global pool of a page allocator |
| `set_total_free_pages_ghost` (proof) | same | replace the zero-sized ghost free-page count of an allocator; no memory touched |
| `wlock_flag`, `wunlock_flag`, `borrow_mut_flag` | `src/cpu/cpu_offline_flags_lock_t.rs` | lock, release, borrow flag `cpu_id` of a container's offline-request table |
| `wlock_shard`, `wunlock_shard`, `borrow_mut_shard` | `src/proc/scheduler_lock_t.rs` | lock, release, borrow run-queue shard `cpu_id` of a scheduler |
| `l2_entry_lock`, `l2_entry_unlock` | `src/pagetable_concurrent/l2_entry_lock_t.rs` | take / release the lock bit (bit 9) of an L2 entry (the window lock); while it is held only the holder writes the entry, hardware included, because every present L2 word has A and D preset |
| `l2_entry_store_release` | same | release-store an L2 word whose lock bit matches the recorded holder |
| `l2_entry_take_l1`, `l2_entry_put_l1`, `l2_entry_take_l1_unlocked`, `l2_entry_put_l1_unlocked` (proof) | same | move the L1 page token out of / into an L2 entry, with the entry's lock held or with the table's big lock write-held; no memory touched |
| `L2EntryLock::load_acquire` | `src/pagetable_concurrent/l2_page_map.rs` | acquire-load an L2 word; it may differ from the recorded word only in bits that decoding ignores |

"Only while the caller write-holds the table's big lock" is a convention that no tool checks at the primitives for
`l2_entry_take_l1_unlocked`, `l2_entry_put_l1_unlocked`, and `l2_entry_store_release` on an entry that no thread has
locked: their `requires` state that the entry is unlocked, not who holds the big lock, since the `PointsTo<L2PageMap>`
they take does not name its table. What limits the calls today: the three are `pub(super)`. The unlocked take and put
are called only by `unlink_unresolvable_l1_page` (take) and `clear_nonempty_4k_leaf` (take and put); the unlocked store
goes through the verified `l2_entry_set_published_unlocked` (`src/pagetable_concurrent/l2_page_map.rs`, also
`pub(super)`, with no lock clause of its own), called only by `unlink_unresolvable_l1_page` and
`clear_nonempty_2m_leaf`. These three functions (`src/pagetable_concurrent/pagetable_concurrent_impl_remove_base.rs`)
require that the typed lock map holds the big lock of page table `root` in Write mode and take a write-lock permission
of the calling thread. That `root` is the table they are called on is still a convention: a `PageTableHigher` does not
record its own key, and the callers in `src/kernel/memory_management/subsystem_mutation_pagetable_map.rs` and
`subsystem_mutation_pagetable_map_l3.rs` pass the key under which they borrowed it.

### 3.4 Memory retype, permission split and raw writes (40 `external_body`, 1 uninterpreted)

These turn owned page permissions into kernel objects and back. The approved list is in
[style-and-discipline.md](.agents/skills/veriflat-proof/references/style-and-discipline.md).

| Item | File | Trusted to |
|---|---|---|
| `retype_region_perm_to_rwlock` (private) | `src/proc/thread_util_t.rs` | write a fresh write-held `LockCell<T>` into an owned region starting a 4K page and mint its lock permission |
| `retype_page_perm_2m_to_rwlock` | same | the same for one owned 2M page (a dynamic lock is created write-held under its recorded owner) |
| `retype_container_page_perm_to_rwlock` | same | consume a 2M container page less its tail node slot, write the container lock in its first 4K, and hand out the second 4K as the `CpuOfflineFlagsRegionPerm` only this retype mints |
| `split_region_tail_into_node` | same | split the last `NODE_SLOT_SZ` bytes off an owned region as an unlinked `Node<usize>` |
| `split_region_tail_into_trap_frame` | same | split the trap-frame slot off a thread page and zero it |
| `split_region_tail_into_fp_area` | same | split the FP save area (bytes [1024, 3712)) off a thread page as the sealed `FpAreaPerm`; with `init`, write `FP_INIT_IMAGE` into its first 576 bytes |
| `retype_thread_rwlock_to_4k_page_perm` | same | turn a write-held, unreferenced thread object back into its 4K page (requires the parked frame and the FP area at their addresses) |
| `retype_process_rwlock_to_4k_page_perm` | `src/proc/process_util_t.rs` | turn a write-held, killed process with no child and no thread back into its 4K page |
| `retype_container_rwlock_to_2m_page_perm` | same | turn a write-held, killed, childless container and its offline table back into its 2M page |
| `split_pcid_allocator_page_into_counters` | same | split the owned 2M PCID-allocator page into its 64 KiB header and `PCID_MAX` counter cells written in place (PCID 1 counts the root process) |
| `retype_pcid_allocator_rwlock_to_2m_page_perm` | same | the inverse: header and every counter cell, all held, back into the 2M page |
| `retype_cpu_set_rwlock_to_4k_page_perm`, `retype_scheduler_to_4k_page_perm`, `retype_allocator_to_4k_page_perm` | same | turn a retired container's cpu set, scheduler (empty queues, all shards held) or page allocator (empty, all locks held) back into its 4K page |
| `retype_endpoint_rwlock_to_4k_page_perm` | `src/proc/endpoint_util_t.rs` | turn a write-held endpoint with an empty waiter queue and no descriptor back into its 4K page |
| `retype_4k_page_perm_to_scheduler` | `src/proc/scheduler_map.rs` | write a container `Scheduler` into an owned 4K page |
| `retype_4k_page_perm_to_allocator` | `src/allocator/page_allocator_map.rs` | write a `PageAllocator` into an owned 4K page |
| `retype_container_page_tail_to_offline_flags` | `src/cpu/cpu_offline_flags_map.rs` | write the offline-request table into the second 4K a container retype handed out |
| `retype_pagetable_rwlock_to_4k_page_perms`, `retype_iommu_table_rwlock_to_4k_page_perms` | `src/pagetable_seq/pagetable_util_t.rs` | turn a write-held page table or IOMMU table whose only table page is its root back into its object page and root page (the IOMMU form also assumes the remapping unit reaches the root only through context entries and its caches) |
| `page_perm_to_page_map`, `page_map_to_page_perm` | `src/pagetable_seq/pagemap_util_t.rs` | a 4K page becomes an empty table page (all 512 words zero); an unlinked table page that no usable paging-structure cache names is a 4K page again |
| `page_perm_to_l2_page_map`, `l2_page_map_to_page_perm` | `src/pagetable_concurrent/l2_page_map.rs` | the same for L2 pages (512 empty, unlocked entries that own no L1 page) |
| `iommu_page_perm_to_page_map`, `iommu_page_map_to_page_perm` | `src/iommu_table/iommu_page_map_t.rs` | the same for IOMMU table pages, zeroed and written back to memory before linking; the unit reaches a table page only through its links or through the caches `IommuTLB` models |
| `IommuArray::set` | same | store one word of an IOMMU table page, then write its cache line back to memory |
| `retype_managed_4k_region_to_2m` | `src/kernel/implementation/merge_2m/merge_2m_metadata.rs` | the 512 free 4K permissions of an aligned managed region become one 2M permission |
| `retype_managed_2m_region_to_4k` | `src/kernel/implementation/split_2m/split_2m_metadata.rs` | one aligned managed 2M permission becomes its 512 4K permissions |
| `zero_4k_page`, `zero_2m_page`, `zero_1g_page` | `src/page/page_zero_t.rs` | zero the bytes the matching permission owns |
| `node_perm_disjoint` (proof) | `src/linkedlist/node.rs` | a held node permission names an address distinct from every node permission in a map |
| `node_update_value`, `node_update_prev`, `node_update_next` | same | raw write of one field of a list node through its permission |
| `ArrayBuilder` (struct), `new`, `push`, `finish`; `view` (uninterpreted) | `src/primitive/array.rs` | fill an array of non-`Copy` elements in index order; `finish` reads all `N` initialized elements out as `[A; N]` |

### 3.5 Static storage and fixed addresses (8 `external_body`, 4 uninterpreted)

| Item | File | Trusted to |
|---|---|---|
| `cpu_cells_base_spec` (uninterpreted), `cpu_cells_base`, `cpu_cell_init` | `src/cpu/cpu_cells_t.rs` | the address of the static cpu lock cells; write cell `i` once at init and mint its token |
| `pcid_needflush_cells_base_spec` (uninterpreted), `pcid_needflush_cells_base` | `src/cpu/pcid_needflush_cells_t.rs` | the address of the static PCID needflush cells, written in place by boot |
| `page_cells_base_spec` (uninterpreted), `page_cells_base` | `src/page/page_cells_t.rs` | the address of the static page lock cells, written in place by boot |
| `irt_cell_base_spec` (uninterpreted), `irt_cell_base`, `irt_cell_init` | `src/iommu/irt_cell_t.rs` | the address of the IOMMU root-table lock cell; write it once and mint its token |
| `default_pagetable_cell_init` | `src/kernel/init/default_pagetable_cell_t.rs` | move the default page table into its static cell once |
| `TrustedAtomicUsize::new` | `src/cpu/cpu_hw_cr3_pcid_cells_t.rs` | write the boot value of cpu `cpu_id`'s hardware cr3/pcid word and mint its token |

The cells themselves are `static` items with `unsafe impl Sync` outside `verus!` in the same files.

"Init only, once per cell" of `cpu_cell_init`, `irt_cell_init`, `default_pagetable_cell_init` and
`TrustedAtomicUsize::new` is a convention that no tool checks: no `requires` states it, and a second call for the same
cell would overwrite a live cell and mint a second token for it (for the default page table, write a cell that is
already borrowed as `&'static`). What limits the calls today: `cpu_cell_init` and `irt_cell_init` are `pub(crate)` and
`default_pagetable_cell_init` is `pub(super)`, each with one caller, `Cpu::new_boot_array` (one call per cpu index) for
the first and `finish_init_from_boot` for the other two; `TrustedAtomicUsize::new` is `pub`, with the one caller
`AtomicPcidCr3::new`. `Cpu::new_boot_array` and `AtomicPcidCr3::new` are closed to verified code by `requires false`
(§4), but `finish_init_from_boot` is not: that the glue calls each of the three once (per cpu for the last) is part of
the boot contract.

### 3.6 CPU, interrupts and TLBs (20 `external_body`, 1 uninterpreted)

| Item | File | Trusted to |
|---|---|---|
| `CpuLockedArray::wlock_own_cpu_enter_step` | `src/cpu/cpu_def.rs` | take the own cpu lock unless it is marked, clear the interrupt flag under the lock guard, move the kernel-call permission into `LocalContext`, set `cpu_op` to `InStep`; a round that loses the lock sets the flag again, so a refused attempt leaves `cpu_op` unchanged only because every caller enters with the flag set (§6.1) |
| `CpuLockedArray::exit_step_wunlock_own_cpu` | same | the inverse: `cpu_op` to the resting state, permission back, release, then set the interrupt flag |
| `CpuLockedArray::exit_step_wunlock_own_cpu_for_halt` | same | as `exit_step_wunlock_own_cpu`, but no `sti` follows the release: the interrupt flag stays clear, and the cpu has decided to halt, for the `sti; hlt` of `halt_until_interrupt` |
| `CpuOpArray::enter_step`, `exit_step`, `exit_step_for_halt` (proof) | `src/cpu/cpu_op.rs` | the ghost `cpu_op` change of those three, with the interrupt state: at the entry the flag clear, not halted and no halt decided, and the cpu present (`cpu_present`); at the exit the flag set; at the exit without `sti` the flag unchanged and the halt decided; the locked instruction that grants the lock drains the cpu's store buffer |
| `CpuOpArray::ipi_running_to_idle`, `mark_idle_after_wake`, `ipi_wake_for_work` (proof) | same | the remote cpu moves to its idle loop (running-to-idle IPI, draining its store buffer, its interrupt state and halt decision unchanged: the IPI is one synchronous step outside the pending set; the wake-up IPI that releases a present cpu from `wait_until_online`, the wake-up vector pending); the wake-up vector joins the pending vectors of a cpu that is present, and nothing changes for one that is not |
| `cpu_present` (uninterpreted) | same | whether a processor with this cpu id exists and was started at boot (the trap layer's started flag, fixed once `smp::start_aps` has returned); an id without one stays Off for good, and the glue sends it no IPI and refuses to online it (§6.1, §6.2) |
| `ipi_remote_running_to_idle_raw` | `src/cpu/atomic_pcid_cr3.rs` | the running-to-idle IPI (`veriflat_ipi_running_to_idle`): the marked target loads the default cr3, diverts its next trap exit to the idle loop, resets and disables its extended registers without saving them, and acknowledges in its idle loop; the caller spins for the acknowledgement; returns the target's `TrapFramePerm`. It requires the Acquire phase: it opens the section that later clears the mark (`unkill`), never the section that set it, so every own-cpu acquisition the target makes while marked lies between a recorded state that shows the mark and the end of that section |
| `ipi_wake` | `src/cpu/cpu_ipi.rs` | the wake-up IPI (`veriflat_send_ipi`), sent in the Release phase to an Off cpu that is present (`cpu_present`, required), releases it from `wait_until_online` into its idle loop; the wake-up vector joins its pending vectors |
| `ipi_wake_for_work` | same | the wake-up IPI to another cpu, sent in the Release phase: the wake-up vector joins the target's pending vectors (owed by the sending section, on its way, or accepted) if the target is present; nothing else changes |
| `halt_until_interrupt` | same | `sti; hlt` (`veriflat_enable_interrupts_and_halt`), called by the trap layer only, right after a step of the same cpu that decided to halt, with a token the glue fabricates (§4, §6.1); its model effect is the event `kernel_k_sti_hlt_executed` (§5); it returns after the event that ends the halt or keeps it from happening (§6.7, HW3), and its contract states the cpu at the return: flag set, not halted, no halt decided |
| `CpuTLB::write_cr3_pcid` | `src/cpu/cpu_tlb_def.rs` | the cr3 write; the walker may refill the new PCID only from present entries of the table `cr3` roots |
| `flush_remote_pcid`, `flush_remote_va_range` | `src/cpu/cpu_tlb_def/cpu_tlb_flush.rs` | INVPCID single-context / individual-address flushes run by the target cpu in its NMI handler, which drains its store buffer; the target is not halted afterwards (the NMI ends a `hlt`; one taken between the `sti` and the `hlt` of a halt makes its handler skip that `hlt`, §6.7) |
| `flush_local_va_range`, `flush_all_local_pcids` | same | the local INVPCID flushes of a range, and of every non-default PCID before the cpu goes Off; an individual-address flush, local or remote, drops the TLB entries and the paging-structure-cache entries that translate its addresses and may leave every other one (§6.6), and a cpu that runs the PCID may load what a walk from the root or from any directory entry cached before the flush reads |
| `TrustedAtomicUsize::load`, `store` | `src/cpu/cpu_hw_cr3_pcid_cells_t.rs` | acquire load and release store of a cpu's published cr3/pcid word, ordered by the needflush entry lock; a store that leaves a PCID for the default one (`block_current`, the running-to-idle IPI in its caller's Acquire phase) is harmless in both directions: a flusher that loads the new word skips a flush the target no longer needs, one that loads the old word sends a spurious one |

Three restrictions of this table are conventions that no tool checks. The six trusted proof functions of `CpuOpArray`
are `pub(in crate::cpu)`, so Verus rejects a call from outside `src/cpu/`, but verified code inside `src/cpu/` could
call one outside the trusted primitive it belongs to; today each is called only from its own primitive.
`halt_until_interrupt` is `pub`: a verified caller could meet its `requires` right after a step that decided to halt
(`release_cpu_and_finish_syscall_for_halt`), but could not prove `KernelK::inv` afterwards, since its `ensures` leave
the rest of `cpu_op` open, so no verified entry can use it; that only the trap layer calls it is a convention.

The contracts of `write_cr3_pcid` and of the four flushes state what the walker may hold right after the flush in
terms of a ghost argument `k`, the kernel state of the call. They do not require the fields they read (`pt_mp`,
`pt_lower`, and for the four flushes `cpu_arr`) to be the caller's; a caller that passed another state could conclude
that a PCID holds less than the hardware may hold. Every call site passes the current `KernelK`, except
`block_current`, which names no table (`next_table` is `None`), so that the contract does not read `k`. For `None`,
`write_cr3_pcid` states that a flushed PCID is empty, but it does not require `cr3` to be the default page table's,
which maps nothing the TLB model tracks; a caller that passed `None` with the cr3 of a user table could conclude the
same falsehood. That `None` goes only with the default cr3 is part of this convention: `None` comes only from
`block_current`, whose callers pass the cr3 of `dflt_pt`. `Cpu::flush_current_tlb` forwards the cpu's `current_pt`,
but its one kernel caller requires a non-default PCID, with which `cpu_array_wf` gives the cpu a page table.

The contracts of `flush_local_va_range` and `flush_remote_va_range` state what the processor does, not what the kernel
needs (`cpu_tlb_va_range_flushed_kept_or_walked`, `src/kernel/kernel_env_step_spec.rs`). Such a flush may leave a cached
L4, L3 or L2 entry that the page table no longer resolves, and the processor may start a walk from it instead of from the
root (Intel SDM Vol. 3A, "Using the Paging-Structure Caches to Translate Linear Addresses"). So, while the cpu runs the
PCID, a translation or directory entry that is new after the flush is a present entry read by a walk from the root or from
any directory entry cached when the flush began, one that the flush drops included, since a walk may run before the drop.
The contracts say which pages such a walk reads only while the cpu's cr3 roots a well-formed page table that holds every
cached entry; otherwise, as when a cached entry names a page the table no longer has, they promise nothing about the PCID.

That these walks load nothing stale is proved, not trusted
(`running_table_not_wlocked_implies_va_range_flush_loads_only_resolving_entries`,
`src/kernel/cpu_tlb_management/structure_cache_wf_spec.rs`), at the two calls in `flush_local_va_range_and_clear` and
`flush_remote_va_range_and_restore_needflush` (`src/kernel/implementation/map_4k/unmap_4k_tlb.rs`), whose callers read-hold
the table. The table holds every cached entry (`cpu_structure_cache_wf`). It lists no cpu stale as a whole
(`pagetable_table_stale_cpus_only_when_wlocked`), so every cached L4 and L3 entry resolves; a cached L2 entry that does not
resolve names a hidden L1 page, which holds no present entry (`WholePageTable::wf_l1`). A caller that write-holds the table
while it lists stale cpus has no such proof and flushes the whole PCID instead.

### 3.7 Extended registers (4 `external_body`, 3 uninterpreted, one ghost token, two statics)

| Item | File | Trusted to |
|---|---|---|
| `CpuFpControl::save` | `src/cpu/cpu_fp_control.rs` | `xsavec64` when `FP_SAVE_COMPACTED`, else `xsaveopt64`, with RFBM = XCR0: the area then holds an image that decodes to this cpu's extended registers |
| `CpuFpControl::enable` | same | `clts`: the extended registers become usable with the content they hold |
| `CpuFpControl::restore` | same | `xrstor64` of a valid area: the cpu's content becomes the area's |
| `CpuFpControl::reset_and_disable` | same | `xrstor64` of `FP_INIT_IMAGE`, then CR0.TS set: the content becomes `fp_init_state()` and the registers are disabled |
| `fp_components` (uninterpreted) | `src/cpu/cpu_fp.rs` | the enabled state components, the set bits of XCR0: {0, 1, 2} or, with AVX-512, {0, 1, 2, 5, 6, 7}, the same on every cpu |
| `fp_component_init` (uninterpreted) | same | the bytes of a component in its initial configuration |
| `fp_image_decodes_to` (uninterpreted) | same | `xrstor` of the image, standard or compacted, does not fault and loads exactly the given content; only `save` and the creation split establish it |
| `CpuFpArray` (ghost token) | same | the per-cpu extended-register content; created only by the boot glue, every entry `fp_init_state()` |
| `FP_INIT_IMAGE`, `FP_SAVE_COMPACTED` (statics outside `verus!`) | `src/cpu/cpu_fp_control.rs` | the 576-byte init image (MXCSR 0x1F80); the save-instruction choice, written once by the boot cpu |

The four primitives require the own cpu `InStep` and are called only through the verified wrappers `fp_save_own`,
`fp_switch_own` and `fp_off_own`. Related trusted items elsewhere: `split_region_tail_into_fp_area` (§3.4), the
extended-register line of the step boundary (§3.9), the reset in `ipi_remote_running_to_idle_raw` (§3.6), the event
`kernel_k_fp_regs_written` (§5), and the boot assumptions of §6.4.

### 3.8 IOMMU (4 `external_body`)

| Item | File | Trusted to |
|---|---|---|
| `IommuTLB::invalidate_domain` | `src/iommu/iotlb.rs` | drop the context-cache entries tagged `did`, then empty the domain's IOTLB and paging-structure caches, draining its pending DMA (`veriflat_iommu_invalidate_domain`) |
| `IommuTLB::invalidate_iotlb_domain` | same | empty only the domain's IOTLB and paging-structure caches, draining its pending DMA (`veriflat_iommu_invalidate_iotlb_domain`) |
| `IommuRootTable::publish_context_entry` | `src/iommu/root_table.rs` | two ordered volatile 64-bit stores, upper word first, P-carrying lower word last, then a write-back to memory |
| `IommuRootTable::clear_context_entry` | same | the clearing stores in the opposite order, then a write-back to memory |

Both invalidations state what the unit may hold right after them in terms of a ghost argument `k`, and require only that
`k.iommu_tlb` is the IOTLB they invalidate and that `k.it_mp` is well formed. `iommu_root_table_detach_owned` and
`iommu_root_table_detach_array` pass the live root table and IOTLB and require `k.it_mp` to be the live IOMMU tables;
that `k.prc_mp` is the caller's is a convention that no tool checks. Every call site passes the current `KernelK`.

The table-page items are in §3.4. The boot checks the IOMMU model depends on are in §6.5.

### 3.9 Kernel model (2 `external_body`)

| Item | File | Trusted to |
|---|---|---|
| `KernelK::kernel_step_boundary_raw` (proof) | `src/kernel/kernel_k_define_spec.rs` | the interleaving of other cpus between two atomic sections: what survives is `kernel_step_boundary_framing` (held objects keep their protected state, the own cpu keeps its cr3/pcid word, trap-frame slot and extended registers while `InStep`, its running state stays or drops to Idle), `KernelK::inv` holds again, and the completed section's U change is recorded |
| `adopt_boot_dom0_pagetable` | `src/kernel/init.rs` | adopt the dom0 page-table pages the loader filled, reinterpreting each L2 page in place; assumes the loader left bit 9 (the window lock bit) of every L2 word clear |

### 3.10 Unverified Rust inside `src/`

Code outside `verus!` blocks is compiled but not verified:
- the 12 platform hooks declared `extern "C"` and implemented by the boot glue (§6.2): `veriflat_disable_interrupts`,
  `veriflat_enable_interrupts` (`src/locks/lock_inner_t.rs`), `veriflat_ipi_running_to_idle`
  (`src/cpu/atomic_pcid_cr3.rs`), `veriflat_send_ipi`, `veriflat_enable_interrupts_and_halt` (`src/cpu/cpu_ipi.rs`),
  `veriflat_remote_flush_pcid`, `veriflat_local_flush_all_pcids`, `veriflat_local_flush_va_range`,
  `veriflat_remote_flush_va_range` (`src/cpu/cpu_tlb_def/cpu_tlb_flush.rs`), `veriflat_iommu_invalidate_domain`,
  `veriflat_iommu_invalidate_iotlb_domain`, `veriflat_iommu_flush_to_memory` (`src/iommu/iotlb.rs`);
- the static cells of §3.5 and the statics of §3.7;
- the lock word encoding of §3.1;
- compile-time layout assertions (`const _: () = assert!(...)`), which `rustc` checks.

## 4. Boot-only constructors and the boot contract

The boot glue builds the initial kernel state and hands it to verified code. Nothing checks the glue's side.

- Five constructors are `pub` with `requires false`, so only the glue can call them: `Cpu::new_boot_array`
  (`src/cpu/cpu_def.rs`), `CpuTLB::new_empty` (`src/cpu/cpu_tlb_def.rs`), `IommuTLB::new_empty`
  (`src/iommu/iotlb.rs`), `PciBarTable::new` (`src/define/pci_bar.rs`), `AtomicPcidCr3::new`
  (`src/cpu/atomic_pcid_cr3.rs`). Their `ensures` are what the glue gets without proof.
- `finish_init_from_boot` (`src/kernel/init.rs`) is verified, but its `requires` state what the glue guarantees:
  the layout and alignment of every boot object; dom0's page tables (disjoint, well formed, every L2 lock bit clear,
  matching the manifest); the page array, free lists and pools; the PCI BAR table (`pci_bar_table_wf`, BAR pages
  Unavailable; the glue's `check_bar_slots` checks that BARs of different functions share no 4K page and no two BARs
  overlap); the default page table, needflush cells and cr3/pcid words; every cpu unlocked, unmarked, holding its
  kernel-call permission, cpu 0 Idle and the others Off, FP off; empty TLBs, paging-structure caches, IOTLBs,
  context cache, pending DMA and store buffers; every `cpu_regs` entry equal to the root thread's initial
  registers, every `cpu_fp` entry `fp_init_state()`, and `fp_components()` one of the two sets of §3.7; in `cpu_op`,
  every cpu's interrupt flag clear, no cpu halted and no halt decided (cpu 0 runs its boot path with interrupts off;
  the `sti` of `enter_first_thread` on cpu 0 and of `enter_off_cpu` on an AP is the event `kernel_k_interrupts_enabled`,
  §5); nothing is assumed about pending vectors (§6.7, "Not assumed"); `cpu_present(0)`.
- The loader's PCI scan (`boot/aloader/src/pci.rs`, unverified) records a memory BAR only when its sizing readback is
  one run of ones up to bit 63 (a power-of-two size of at least 16 bytes) and its base is a multiple of its size
  (`check_memory_bar`), the two facts the glue's `check_bar_slots` asserts; any other BAR register, and a 64-bit BAR
  in the last BAR register, gets one warning line and no BAR slot, and a recorded NVMe, Ethernet or edu function whose
  BAR0 is such a register is not recorded. Assumed: a register the loader skips decodes no memory range (on a CloudLab
  c6320 the Haswell-EP power control unit reads a constant at its BAR0). A base + size that overflows still panics.
  The skip has not been run on a real c6320.
- `Cpu::new_boot_array` requires one kernel-call permission per cpu id.
- The ghost tokens the glue creates with `Tracked::assume_new()`: `CpuOpArray`, `CpuRegsArray`, `CpuFpArray`, the
  `KernelCallPerm` map, the page-table, page and object permissions passed to `finish_init_from_boot`, the default page
  table's L4 permission passed to `PageTable::new`, the token cells of the page and needflush arrays, the free-list node
  permissions, and the three permissions inside every `Page` (`perm_4k`, `perm_2m`, `perm_1g`, set by `new_page`)
  (`boot/kernel/src/glue.rs`); and, for each `halt_until_interrupt` call, a second `CpuOpArray`, unrelated to the
  kernel's own (§6.1).
- The ghost values the glue creates with `Ghost::assume_new()` (same file); no code gives them a value, so each is
  whatever the `requires` of its consumer says: the two reverse maps of every page (`mappings`, `iommu_mappings`), the
  allocator pointer of every free page's state (`Free4k`, `Free2m`, `Free1g`), the ghost field of every page and
  needflush lock cell, the cpu and PCID indices of every `PcidNeedFlush`, the kernel L4 entries passed to
  `PageTable::new`, and the four ghost arguments of `finish_init_from_boot` (the kernel's L4 entries, dom0's 4K
  manifest, the page pointers, the boot table reverse maps).

## 5. Environment events

These spec functions (`src/kernel/kernel_env_step_spec.rs`) are the only changes the model allows outside kernel
steps, besides other cpus' kernel steps (§3.9). That each event preserves `KernelK::inv` is proved for any cpu (the
`*_implies_inv_preserved` lemmas in `src/kernel/kernel_env_step_lemmas.rs`). That it fits the step-boundary framing of a
thread between two of its sections (the `*_implies_kernel_step_boundary_framing` lemmas, same file) is proved for any
cpu for the fill, store and DMA events and the five interrupt events, and only for a cpu other than the thread's own
(`remote_*`) for the trap entry, return and divert and the three register writes. Trusted: that hardware, user code and
the trap glue do nothing else, and that each event is faithful.

| Event | What happens |
|---|---|
| `kernel_k_cpu_tlb_filled` | a cpu caches translations and paging-structure entries its walker may read: present entries of the table it runs |
| `kernel_k_iommu_tlb_filled` | the IOTLB caches present entries of the IOMMU table attached under the domain |
| `kernel_k_iommu_context_cache_filled` | the context cache caches a present context entry |
| `kernel_k_trap_enter` | a cpu leaves user mode for its trap path; its registers are saved into its trap-frame slot |
| `kernel_k_trap_return` | a cpu returns to user mode, loading its registers from the frame |
| `kernel_k_trap_divert` | a marked cpu leaves its trap path for its idle loop |
| `kernel_k_regs_written` | user code in user mode writes the cpu's registers |
| `kernel_k_fp_regs_written` | user code in user mode, extended registers enabled, writes well-formed content to them |
| `kernel_k_trap_return_values_written` | the trap glue writes a syscall's return values (rax, rdx, rsi) into the frame |
| `kernel_k_user_store_issued`, `kernel_k_user_store_committed` | a user store enters the cpu's store buffer through a writable TLB entry; the buffer writes it to memory |
| `kernel_k_dma_issued`, `kernel_k_dma_completed` | a device issues a DMA request translated through its domain's IOTLB entry; the request completes |
| `kernel_k_timer_raised` | a cpu's local APIC timer raises the timer vector, at any time; it joins the cpu's pending vectors |
| `kernel_k_interrupt_delivered` | a cpu with its interrupt flag set takes a pending vector (the APIC dispatches it, the cpu enters its gate; from user mode this comes before the trap entry): the vector leaves the pending set and the cpu is no longer halted |
| `kernel_k_sti_hlt_executed` | a cpu that decided to halt executes `sti; hlt`, in one event: the flag is set and the halt decision is cleared; whether the cpu is halted afterwards is left open, since each case occurs: no halt after an NMI between the two instructions (whose handler skips the `hlt`) or with a vector already accepted, a halt with a vector still on its way (until it arrives) or with nothing pending (§6.7, HW1, HW2 and P2) |
| `kernel_k_halt_ended` | a halted cpu resumes without a modelled delivery of its own: an NMI of the platform, a flush NMI that arrives after a halt begun later than its sender's step, an SMI whose handler does not restart the halt, a vector outside the model, or a further instance of a modelled vector that the pending set had merged (§6.7) |
| `kernel_k_interrupts_enabled` | a cpu outside a kernel step, with its interrupt flag clear and no halt decided, executes `sti`: the boot `sti` of `enter_first_thread` on cpu 0 and of `enter_off_cpu` on an AP |

The IPI effects on a remote cpu (`CpuOpArray::ipi_running_to_idle`, `mark_idle_after_wake`, `ipi_wake_for_work`) are
trusted proof functions (§3.6); `kernel_env_step_lemmas.rs` has the framing lemmas of the first two and the invariant
lemma of the third (`ipi_wake_for_work_implies_inv_preserved`), whose effect lies inside the sender's section. The
interrupt flag of the model is the cpu's RFLAGS.IF before and after every kernel step and every event
(`CpuInterruptState` in `src/cpu/cpu_op.rs`). Between those points it changes by the `cli` and `sti` of a step's entry
and exit, the boot `sti` and the `sti; hlt`; every other stretch with the flag clear lies inside one event that begins
and ends with it set (a gate or `syscall` up to the trampoline's `sti` in `kernel_k_trap_enter`, a handler run in ring 0
up to its `iretq` in `kernel_k_interrupt_delivered`, `restore_frame` from its `cli` in `kernel_k_trap_return` and
`kernel_k_trap_divert`), or inside an excursion that writes no model state and is no event (a lost round of the own-cpu
lock, a ring-3 `int3`, an NMI, a machine check, the trap layer's console output). What the five interrupt events rest on
is in §6.7.

## 6. Boot glue, trap layer and hardware assumptions

The boot glue (`boot/kernel/src/`) is unverified Rust and assembly. It calls verified code, implements the platform
hooks, and runs the trap and idle paths.

### 6.1 Calls into verified code

- Every verified entry the glue calls (the syscall entries in `boot/kernel/src/syscalls/mod.rs`, `rebalance_pull`,
  `rebalance_orphan_pull`, `cpu_offline_check`, `cpu_halt_check`, `cpu_online_resume`, `syscall_page_fault`,
  `finish_init_from_boot`) is called with its `requires` assumed, not checked. For each call the glue passes a fresh
  `LocalContext` and `KernelSteps` created with `Tracked::assume_new()`. `syscall_schedule`, for example, requires a
  context of this cpu holding no lock, in the Acquire phase, `KernelK::inv`, all objects unlocked by this context,
  typed lock maps aligned, and a step snapshot equal to the kernel.
- While it builds the boot state, `init_kernel` (`boot/kernel/src/glue.rs`) also calls verified constructors and helpers
  directly, and their `requires` are assumed in the same way: `ExternalNode::new_parked` (an initialized node permission
  for the address), `ExternalNode::take` (the node is parked), `LinkedList::push_tail` (a well-formed list, an
  initialized node permission, a value not yet in the list), `LockCell::new_unlocked` (the value's `inv()`),
  `PageLockedArray::from_token_cells` (`TokenCells::wf`), `PcidNeedFlushArray::from_token_cells` (`perms_wf`),
  `PcidNeedFlush::new` (valid cpu and PCID indices) and `PageTable::new` (a valid, initialized, well-formed L4 page that
  holds the kernel entries); the trusted `node_update_value` (§3.4) and the five `requires false` constructors of §4
  belong here too. `LinkedList::new`, `ReadOnlyNode::new`, `ReadOnlyNode::borrow` and the address functions
  `page_cells_base`, `pcid_needflush_cells_base` and `irt_cell_base` of §3.5 are called as well but have no `requires`.
- Every verified entry but `finish_init_from_boot`, which takes no cpu lock, is called with the interrupt flag set.
  Outside a kernel step, and apart from the stretches inside one event and the excursions listed in §5, the flag is
  clear in two stretches only: on each cpu before its boot `sti` (`kernel_k_interrupts_enabled`), which precedes its
  first entry, and from a step that decided to halt to its `sti; hlt`, where the trap layer calls nothing. Everywhere
  else an entry finds it set: by the `sti` of the trampoline or exception path of a ring-3 frame (a syscall, a page
  fault, the end of a thread whose ring-3 exception ends it, a tick from user mode; a tick taken in ring 0 calls no
  entry), by the `sti` of the previous step's exit, by the `sti` on the idle stack that ends a diverted trap exit
  (`kernel_k_trap_divert`), or by the return of `halt_until_interrupt`; an attempt refused on a kill mark leaves the
  flag set, so the idle-loop entry that follows a refused syscall, fault or tick finds it set too. The own-cpu lock
  relies on this: a round that loses the lock executes `sti` after its `cli`, and `wlock_own_cpu_enter_step` states
  that a refused attempt leaves `cpu_op` unchanged.
- `halt_until_interrupt` gets a `CpuOpArray` created with `Tracked::assume_new()`, a second token besides the kernel's
  own: its `requires` (the halt decided) and its `ensures` (at the return the flag set, not halted, no halt decided)
  stand for facts of the kernel's own `cpu_op` at the call and at the return, which the step before it and the events
  of §5 produce and which nothing ties to the value passed.
- The glue refuses `cpu_online` and `cpu_online_child` for a cpu id without a started processor (`cpu::present_cpus`)
  before it calls verified code, which discharges the `requires cpu_present(target)` of `syscall_cpu_online` and
  `syscall_cpu_online_child`.
- `glue::kernel()` (`boot/kernel/src/glue.rs`) returns `&'static mut KernelK` to every cpu at once. Soundness rests on
  an argument outside the proof: verified code touches a field only under the lock that protects it.
- The own cpu's `current_thrd`, read by the glue outside a kernel step, is stable.

### 6.2 Platform hooks

The 12 hooks of §3.10 are implemented in `boot/kernel/src/platform.rs` and `boot/kernel/src/iommu.rs`: interrupt
flag control (`veriflat_disable_interrupts` is `cli` only), the running-to-idle IPI handler and its acknowledgement,
the wake-up IPI, the `sti; hlt` of the halt, the NMI-based remote TLB flushes and local INVPCID flushes, and the VT-d
queued invalidations and cache write-backs. Each is trusted to do what the matching `external_body` contract states;
`veriflat_send_ipi` sends only to a cpu that was started, which the contracts state as `cpu_present`. The remote-flush
hooks and the running-to-idle hook likewise do nothing for a cpu that was not started; such a cpu has cached nothing and
is never Running, so their contracts hold. In the
`nmi-storm` test build `veriflat_send_ipi` also sends the target a flush NMI and waits until it is served, which no
contract states; no claim is made for that build (§6.7).

The halt is the trusted `halt_until_interrupt` (§3.6), whose hook `veriflat_enable_interrupts_and_halt` executes `sti;
hlt`. The trap layer calls it only from the idle loop (`run_idle`, when `cpu_halt_check` answered Halt) and from the Off
wait (`wait_until_online`, when `cpu_online_resume` answered StillOff) in `boot/kernel/src/syscalls/mod.rs`, right after
that kernel step, which left the interrupt flag clear and decided the halt (`exit_step_wunlock_own_cpu_for_halt`), with
no instruction in between that sets the flag. A step that gives a cpu work (a thread on its own shard, its offline
request bit, or a new owning container whose shard for it may hold threads) sends it the wake-up IPI
(`ipi_wake_for_work`) in the same section, in its Release phase, so after its last acquisition, while it holds the
lock under which it writes the work (each such section sends before that write): the shard, the request cell, or, for
`kill_container`'s move of a cpu that is not Off, the moved cpu's own lock. The target's `cpu_halt_check` takes its cpu lock, its request cell and its own shard
and leaves with the flag clear, so its look either ends before the section took that lock, and the vector then finds
the flag clear until the `sti; hlt`, or starts after the section released it and sees the work.

Proved: the two halting invariants of `KernelK::inv` (`src/kernel/cpu_tlb_management/cpu_op_spec.rs`: a cpu that is
halted or decided to halt and has no vector pending has no offline request and, when Idle, an empty own shard), for
sections as atomic steps. Not proved: that real executions are such steps, which is the reduction of a section to one
step at its serialization point, between its last acquisition and its first release ([Methodology.md](Methodology.md),
"Kernel-view atomicity" and "Words read without their lock"; `kernel_step_boundary_raw`, §3.9). For the send it needs
one more fact, because the target's hardware reads its pending vectors without any lock: the ICR write must not come
before that point. Otherwise the target could take the vector before the sender's step, where the model cannot place
it, and, if the section took the work's lock only after the send, look, find nothing and halt before the work is
written. The Release phase rules that out (no acquisition follows the send), so every delivery of the vector comes
after the sender's step. A target whose look ended before the section took the lock can really halt between the section's
serialization point and its ICR write; the model allows that halt (`kernel_k_sti_hlt_executed` lets a cpu halt with a
vector still on its way), and the vector ends it when it arrives (HW1, HW5). The rest rests on the facts of §6.7.

An IPC wake onto a shard that is not the target's own is sent as well; no invariant covers that thread
([README.md](README.md), "Known limitations"). Nor does one cover the third wake-up, of a cpu that `cpu_online`
publishes Idle while it is in its Off wait (the model does not tell that cpu from one in its idle loop); it rests on
the same mechanism, since `cpu_online` sends with `ipi_wake` in the Release phase under the target's cpu lock, and
`cpu_online_resume` reads the cpu's state under that lock and, on StillOff, decides the halt. Trusted: that no cpu that
later takes a kernel step halts anywhere else. Besides the trusted halt the kernel image has three `hlt` loops, after
each of which that cpu takes no kernel step: `spin_forever` (`boot/kernel/src/boot/mod.rs`), the end of `exit_qemu` when
neither QEMU's exit device nor a reset stops the machine, which leaves the interrupt flag as its caller had it, so that
an interrupt taken there ends a `hlt` and its handler returns into the loop; `ramlog::reset`
(`boot/ns16550a/src/ramlog.rs`, reached from `exit_qemu` with `ramlog=` and from the timer handler at the `reset_after=`
deadline), which executes `cli` first and halts when its reset attempts fail; and the loop after the call of `ap_main`
in `ap_start.asm`, which is not reached (`ap_main` does not return).

The trap layer's return path has one edge case the model does not cover. `restore_frame`
(`boot/kernel/src/syscalls/mod.rs`) returns with `sysretq` when the saved continuation address is a canonical
lower-half address and with `iretq` otherwise (it tests bits 63:47 of the saved `rcx`). A user thread that executes
`syscall` — or `int3`, or takes an interrupt — at the last byte of the lower-half address space (the page at
`0x7fff_ffff_f000`, which `spec_va_4k_valid` allows to be mapped) saves the non-canonical continuation
`0x8000_0000_0000`; `iretq` then raises #GP in ring 0 before returning to user space, and the trap layer's
`fatal_exception` ends the machine (`exit_qemu` below). `user_ip_ok` gates only the entry address of a new thread,
not this continuation. Confirmed on KVM (branch `repro/a21`): the page-end case halts the machine, a mid-page
syscall returns normally. This is a robustness gap, not a violation of any proved property (the fatal path is
outside the model). A future improvement will detect a non-canonical saved continuation in the common return path,
before `swapgs`, and end only the faulting thread.

Once a cpu has entered `exit_qemu` (a panic, a fatal exception, a machine check, or the debug syscall `NR_DEBUG_EXIT`,
which every thread may call) or the reset of the `reset_after=` deadline (`check_reset_deadline` in the timer handler,
which calls `ramlog::reset` directly), the model no longer describes that cpu, and nothing in this document is claimed
for the machine any more. Where the machine does not end, that cpu stays in a `hlt` loop for ever while the other cpus
go on; it takes no further kernel step and keeps every lock it held. With a RAM log (`ramlog=`), and at the
`reset_after=` deadline, the loop is that of `ramlog::reset`, reached when its reset attempts fail, with the interrupt
flag clear (that function executes `cli`). Without a RAM log, where QEMU's exit device is absent, the loop is that of
`spin_forever`, with the interrupt flag its caller left (set after `NR_DEBUG_EXIT`, which is dispatched after the `sti`
of `sys_entry`; clear after a fatal exception or a machine check, whose gates clear it; after a panic, as the panicking
code had it: clear inside a kernel step or during boot). Either way the model's `interrupt_flag` need not match it;
with the flag set, a tick or an IPI it takes ends a `hlt`, and the handler returns into the loop (a tick after the
`reset_after=` deadline resets the machine). It still serves flush NMIs, unless it stopped inside its NMI handler. It
never reaches its idle loop, so it never acknowledges a
running-to-idle IPI: a cpu that sends it one waits for ever, and so does a cpu that waits for one of its locks.

### 6.3 Trap path and registers

Listed in [SystemCalls.md](SystemCalls.md) §15 ("Boot-glue assumptions"): the trap frame of a thread is at offset
3736 of its page (`thread_trap_frame_addr`); the cpu lock-cell value offset equals `size_of::<SpinWord>()` rounded
to `align_of::<Cpu>()` (boot-asserted); `rsp` points into a thread page only with IF=0; ring-3 interrupts push at
`TSS.rsp0`, the running thread's frame top; exceptions, a ring-3 `int3` included, use IST1 and the NMI IST2. The
`ds`/`es`/`fs`/`gs` selectors and the FS and user GS bases are not per-thread state and not modelled; the trap layer
(trusted, not verified) makes them the same for every thread (`boot/kernel/src/syscalls/mod.rs`, module comment, and
`restore_frame`): every return to ring 3 but an
NMI's return to the thread it interrupted goes through `restore_frame`, which loads the null selector into all four
when any is nonzero (`gs` between two `swapgs`, so only the user GS base can change); `cpu::init_cpu` writes
`IA32_FS_BASE` = 0 and both bases stay 0 (CR4.FSGSBASE clear, every descriptor ring 3 can load has base 0); every GDT
code and data descriptor is marked accessed from boot (`gdt`), so the processor never writes the GDT and `lar` reads
the same for every thread. A thread's own selector loads therefore last only until its next kernel entry other than an
NMI. The self-test `segment_selectors` (`boot/dom0/src/selector_test.rs`) checks this across containers.

### 6.4 Extended registers at boot

Also SystemCalls.md §15: every cpu runs with CR4.OSFXSR, OSXMMEXCPT and OSXSAVE set, CR0.MP and NE set and EM
clear, and XCR0 equal to `FP_XCR0` on every cpu (x87, SSE, AVX, plus the three AVX-512 components when the machine
has AVX-512; boot panics when a cpu's XCR0 or XSAVEC support differs from the boot cpu's); the standard and
compacted save sizes of these components are at most `FP_AREA_SZ` (2688, boot-checked); `FP_SAVE_COMPACTED` is written once by the boot cpu before any cpu enters
user mode; every cpu enters user mode the first time with CR0.TS set and its registers in the initial
configuration; CR0.TS is cleared only by `CpuFpControl::enable` and set only by `reset_and_disable`, the
running-to-idle handler and boot; the kernel contains no FP or vector instruction except at those sites (checked by
`boot/tools/check-kernel-soft-float.sh`, §2).

### 6.5 IOMMU at boot

[Methodology.md](Methodology.md), "Trusted IOMMU boundary": boot fails closed unless each unit reports `CAP.CM = 0`,
`CAP.RWBF = 0`, `CAP.ND >= 6`, 4-level SAGAW, `ECAP.QI`, `ECAP.IR`, `CAP.DRD` and `CAP.DWD`, keeps its registers in
the mapped page, and starts with translation and interrupt remapping off; the root table is 4 KiB aligned below 48
bits (legacy mode); every invalidation goes through the invalidation queue; a unit with `ECAP.C = 0` gets every
store into a structure it reads written back. That a queued IOTLB invalidation with DW set drains pending DMA writes
in legacy mode is taken from the VT-d specification and has not been tested on hardware.

For interrupts (§6.7) the boot masks each unit's own event interrupts, which interrupt remapping does not cover (VT-d
5.1): fault, invalidation completion, page request (`ECAP.PRS`) and performance monitoring (`ECAP.PMS`), and fails when a
mask does not read back set. A DMA or interrupt request that remapping blocks is then only recorded in the unit's
fault-recording registers, until they are full, and stays blocked; nothing but the DMA self-test reads the records.
Interrupt remapping is on in every unit, with a 256-entry table whose entries are all not present (an immutable all-zero
static) and with CFI clear (cleared in a write of its own, then checked), so every MSI and every other write to the
interrupt address range is blocked, in either APIC mode (IRTA.EIME stays 0; with no entry present the destination format
never matters). The loader fails unless every PCI function its bus scan finds lies in some unit's device scope (a unit
with INCLUDE_PCI_ALL, or an entry that names the function or a bridge above it), every I/O APIC of the MADT is listed in
some unit's scope, and the MCFG names PCI segment 0 alone. What remains assumed is P4 of §6.7.

### 6.6 Page walker

The kernel and the loader preset the Accessed and Dirty bits of every present page-table entry
(`page_entry2usize` in `src/pagetable_seq/entry.rs`, `with_present` in `boot/aloader/src/memory/paging.rs`), so the
walker never writes a table word the proof owns. Further assumed: 8-byte page-table writes are atomic for the
walker, the walker reads only present entries, and paging-structure caches are dropped by the same INVPCID flushes as the
TLB entries: all those of a PCID by a whole-PCID flush, and by an individual-address flush only those used to translate its
addresses (Intel SDM Vol. 3A, "Operations that Invalidate TLBs and Paging-Structure Caches", INVPCID type 0; dropping the
others is allowed but not required, so the contract does not promise it).

A walk may start from a cached directory entry. The two per-address flush contracts allow this (§3.6); the fill event
`kernel_k_cpu_tlb_filled` (§5) does not: it adds only entries on paths that resolve from the root. The difference shows only
while a table is write-locked with every cpu listed stale, after `hide_user_l4_entries` (process exit and kill) or
`mmap_1g_hide_l3_entry` hides an L4 or L3 entry and before the whole-PCID flush that follows: a cpu that still caches the
hidden entry may load a present entry below it, and no event of the model describes that load. In every other state such a
walk loads nothing that the event does not allow, for the reasons given in §3.6.

### 6.7 Interrupt hardware and platform

The interrupt model (`CpuInterruptState`, the halt decisions and the module text of `src/cpu/cpu_op.rs`, the trusted
items of §3.6, the events `kernel_k_timer_raised`, `kernel_k_interrupt_delivered`, `kernel_k_sti_hlt_executed`,
`kernel_k_halt_ended` and `kernel_k_interrupts_enabled` of §5) is faithful only under the hardware facts, glue duties and
platform assumptions below. Sections are those of the Intel SDM Vol. 3A (order 253668-080US) unless said otherwise; the
target machines are Intel. Under QEMU/KVM the boots test the glue's side only: KVM delivers no NMI in an STI shadow (it
waits for the shadow to end before it injects one) and never dispenses the spurious vector, so in a test the NMI
handler's skip of the `hlt` runs only in the boot's self-check (`check_nmi_halt_skip`: a frame at the `hlt` pushed
through the NMI gate), and the spurious gate never runs. The `nmi-storm` variant of `boot/run-all.sh` builds the
feature `nmi-storm`, in which `veriflat_send_ipi`, after each wake-up IPI, waits a random time, sends the target a
flush NMI and waits until it is served; that is outside the hook's contract, so no claim is made for that build, and
under KVM it cannot exercise the case the skip exists for, an NMI between the `sti` and the `hlt`.

Hardware facts:
- HW1. A maskable interrupt is delivered only while the cpu's interrupt flag is set (§6.8.1). A fixed interrupt
  accepted by a cpu's local APIC while its interrupt flag is clear stays in its IRR until the flag is set and its
  priority class is above the processor priority; further instances of the same vector merge into that IRR bit, and one
  more can be accepted while one is in service (§11.8.4). In the model an IPI is pending from the step of the section
  that sends it on: owed by that section (between its serialization point and its ICR write), on its way, or accepted.
  A `hlt` executed before the local APIC has accepted it does halt, until it arrives; `kernel_k_sti_hlt_executed`
  allows that halt with the vector pending. Two instances that are on their way at once are one entry of the model's
  set; the delivery of the second, when the first was delivered before it was accepted, is not a modelled delivery
  (see the ends of a halt below).
- HW2. After an `sti` that sets the flag, no maskable interrupt is delivered on the instruction boundary that follows
  it (§6.8.1), so none between the `sti` and the `hlt` of `veriflat_enable_interrupts_and_halt`; a `hlt` executed with a
  deliverable interrupt pending resumes at once, with the saved `rip` after the `hlt` (Vol. 2, HLT). An NMI may be
  delivered on that boundary (§6.8.1: NMIs "may" be inhibited there), and its delivery ends the inhibition, so an
  interrupt pending then could be taken before the `hlt`, which would halt with it consumed; the NMI handler therefore
  skips the `hlt` (glue duties below).
- HW3. `hlt` ends on a deliverable maskable interrupt, an NMI, an SMI unless the SMI handler restarts the halt, INIT,
  BINIT# or RESET; after an interrupt or an NMI the saved `rip` is the instruction after the `hlt` (Vol. 2, HLT, which
  also names a debug exception: the kernel sets no debug register and runs with TF clear).
- HW4. NMIs are delivered whatever the interrupt flag; they come from the remote flushes and possibly from the
  platform (P5); further NMIs are held while an NMI handler runs, until its `iretq` (§6.7.1).
- HW5. A fixed IPI to a software-enabled local APIC is accepted in finite time (a failed delivery is retried,
  §11.7); a vector in a cpu's IRR is delivered in finite time once the flag is set, given the glue duties below (TPR 0,
  EOI first).
- HW6. A one-shot local APIC timer armed with a nonzero count raises its vector once, when the count runs out, and a
  write of 0 to its initial count stops it (§11.5.4); it keeps counting in the C-state that `hlt` enters (CPUID.06H:EAX
  ARAT, which a timer build requires of every cpu at boot: it stops with a panic when one lacks it).
- HW7. The sender's stores before an IPI are visible to the target's handler: in x2APIC mode the glue's `mfence;
  lfence` before the ICR write orders them, and in xAPIC mode the ICR write is an uncached store, ordered after them
  (§11.12.3).
- HW8. The spurious vector is dispensed only for an interrupt that was masked between its request and its
  acknowledgement (§11.9); it sets no in-service bit.

Besides a delivery of a modelled vector (`kernel_k_interrupt_delivered`), a halt can end on an NMI, on a delivery of a
vector outside the model (one that arrives despite the glue duties below, or the spurious vector), on an SMI that does
not restart it (P2), on a machine check (P3), or on INIT, BINIT# or RESET (a reset of the machine, P1). None of them
changes any other model state: the NMI handler and the handlers of other vectors touch nothing else the model sees, SMM
leaves the state alone, after a machine check nothing is claimed any more (§6.2), and a reset ends the machine. A halt
ended by one of the kernel's flush NMIs is ended in the sender's step when the cpu was halted at that step (the
remote-flush contracts state the target not halted). When the cpu halted only after that step, which can happen because
the flush runs in the sender's Release phase, so that its NMI can arrive after the step, and for the other ends of the
first three kinds,
the end is the event `kernel_k_halt_ended`. The same event stands for the delivery of a further instance of a modelled
vector that was on its way while an earlier instance was delivered: the pending set holds one entry per vector, so that
delivery is no `kernel_k_interrupt_delivered`. So every end of a halt is an event or the sender's step of a remote
flush, and `halt_until_interrupt` returns with the cpu's flag set, not halted and no halt decided, as its contract
states.

Glue duties (`boot/kernel/src/`; trusted, checked by no tool):
- On every cpu, in both APIC modes (`lapic::program`): the local APIC software-enabled with spurious vector 0xff; TPR
  0; one EOI for every in-service bit the firmware left; the error entry masked first, with a legal vector (an LVT write
  with a vector below 16 may signal an illegal-vector error, §11.5.2); the timer stopped (one-shot, which disarms a TSC
  deadline, initial count 0, divide by 2), then unmasked with vector 32, or left masked in a `no-timer` build, where
  only cpu 0 with `reset_after=` unmasks it, in TSC-deadline mode, for one interrupt; LINT0, LINT1 and the
  performance-counter, thermal and CMCI entries masked as far as they exist (CMCI only where IA32_MCG_CAP reports it),
  except an entry the firmware routed to SMI. With LINT1 masked the platform's NMIs through the NMI pin do not reach a
  cpu; the kernel's own NMIs are IPIs, which no LVT entry masks.
- `interrupt::init`: the PICs moved to vectors 0xe0-0xef and masked; vector 0xff goes to `spurious_interrupt`, which
  signals no EOI unless vector 0xff is in service (an interrupt really sent with vector 0xff, which nothing is
  programmed to send; a spurious dispense sets no in-service bit); every other vector from 32 without a handler of its
  own goes to `unexpected_irq`, which signals EOI first, then logs, and changes no model state; every gate is an
  interrupt gate.
- `iommu::init_unit` (§6.5): interrupt remapping on every unit with a table of not-present entries and CFI cleared and
  checked, so every MSI and every I/O APIC message is blocked; the units' fault, invalidation-completion, page-request and
  performance-monitoring interrupts, which bypass interrupt remapping, masked and read back, so a blocked request is only
  recorded. The I/O APIC and the HPET are never programmed.
- The premises of leaving the in-service register, EOI and priorities out of the model: every source is
  edge-triggered (the timer and fixed IPIs); TPR stays 0; every handler of a vector that sets an in-service bit (the
  timer, wake-up and running-to-idle vectors, and `unexpected_irq`) signals EOI first, before anything that may run long
  or reach the `sti; hlt` of the idle loop. An in-service vector then only orders deliveries, and the model may let any
  pending vector be delivered whenever the flag is set.
- The timer handler re-arms the timer while `timer_on`; the Off wait stops the timer; a timer build does not boot when
  any cpu lacks ARAT (HW6; each cpu checks its own with `check_arat`, cpu 0 in `switch_to_x2apic_if_requested` and
  every AP in `lapic::init`).
- The NMI handler (`handle_nmi`) serves the flush requests posted to its cpu and does nothing for any other NMI. Apart
  from the flushes, whose effects the remote-flush contracts (§3.6) state within the sender's step, it touches no
  modelled state: no kernel object, no lock, and no part of `cpu_op` (the interrupt flag and the pending vectors stay as
  the interrupted code left them; that the NMI itself ended a halt is the sender's flush step or
  `kernel_k_halt_ended`). It takes no lock, logs nothing, sends no interrupt, executes no `cli`, `sti` or EOI, and writes
  the interrupted state in one case only: a ring-0 `rip` at the `hlt` of `veriflat_enable_interrupts_and_halt` moves
  past it, so that the halt is skipped (HW2; in the model `kernel_k_sti_hlt_executed` with the cpu not halting), or,
  when an SMI handler had restarted that halt, ended early. Its counters (flushes served, halts skipped) are glue state.
- The trap layer halts only as §6.2 states.
- Every cpu sets CR4.MCE once its IDT is loaded (P3).

Platform assumptions (they cannot be programmed away):
- P1. After boot no INIT, SIPI or SMI delivery-mode IPI is sent to a cpu (the glue sends INIT and two start-up IPIs
  only in `boot_ap`, to an AP that has not started when the INIT is sent; the second start-up IPI follows the first by
  1M TSC cycles and can find that AP already running, and that a processor which is not waiting for a start-up IPI
  ignores it is assumed here, not checked against the SDM's text; `smp::start_aps` runs after `finish_init_from_boot`
  and starts the APs one at a time, waiting for each only until it marks itself started, so the APs started earlier
  already take verified steps, `cpu_online_resume` in their Off wait, while cpu 0 sends INIT and start-up IPIs to the
  later ones).
- P2. SMM leaves the state the kernel sees as it found it (registers, the memory the kernel uses, the local APIC, VT-d
  and PCI programming); an SMI at a `hlt` returns to the halt or to the instruction after it; and no SMI is delivered
  between the `sti` and the `hlt` of `veriflat_enable_interrupts_and_halt`, or RSM returns there with that STI's
  interrupt shadow still in effect (otherwise a pending interrupt could be taken before the `hlt`, the race the NMI
  handler removes for NMIs).
- P3. A machine check is fatal; no recovery is claimed. Once a cpu has set CR4.MCE, a machine check signalled to it
  enters the `machine_check` gate (IST1), whose handler logs it and calls `exit_qemu`, which ends the machine through a
  reset with `ramlog=` or, without a RAM log, through the QEMU debug-exit port; where neither ends it, that cpu alone
  stops with its interrupt flag clear (the gate cleared it; `ramlog::reset` executes `cli` as well), in the `hlt` loop
  of `ramlog::reset` or of `spin_forever`, and nothing is claimed from then on (§6.2). Before CR4.MCE is set (the loader
  and the early boot), while a machine check is in progress (the handler never clears MCG_STATUS.MCIP) or on a fault
  inside the handler, the processor shuts down instead; a handler that interrupted its own cpu's console output waits
  for ever instead of logging. Tested under KVM with the QEMU monitor's `mce` (an uncorrected error on cpu 1: logged,
  QEMU exit status 7).
- P4. The DMAR table is right: every DMA and interrupt request of a PCI function or an I/O APIC reaches the unit whose
  device scope names it (the loader checks only that the scopes name every function its bus scan finds and every I/O
  APIC, §6.5), and no PCI function appears after boot outside the scopes (a hot-plug onto a root bus). No other
  requester that the glue leaves alone (an HPET timer left with FSB delivery, an ACPI namespace device) sends interrupt
  messages that no unit remaps.
- P5. An NMI from the platform (the chipset on SERR# or IOCHK#, a BMC's diagnostic NMI, firmware or a hypervisor)
  reports nothing the kernel must act on: the glue masks LINT1, where the platform's NMIs usually arrive, so those are
  dropped, and the NMI handler does nothing for an NMI that finds no flush request posted.
- Not assumed: that cpu 0's local APIC holds no pending or in-service vector at handover. The glue clears in-service
  bits with EOIs; nothing can clear the IRR, but a stale vector is delivered once interrupts are on: 32 or 64 as the
  delivery of a vector of the initial pending set, about which the boot contract assumes nothing (§4); 65 or 0xff to its
  own handler, which acknowledges it and finds no request posted; any other from 32 up to `unexpected_irq`.

Deadlockfree item (g) and the timer form of liveness hypothesis (1) rest on HW3, HW5, HW6 and the timer and TPR duties.
In a `no-timer` build no tick ends a halt (the one interrupt of `reset_after=` resets the machine), and of the modelled
vectors only the wake-up IPI does. What that build guarantees is that a halted cpu
resumes for the work the two halting invariants cover, a thread on its own shard and its offline request bit, and for
`cpu_online` of a cpu in its Off wait; this rests also on HW1, HW2, P2 and the NMI handler's skip. What it does not
guarantee: a cpu does not resume for a thread it could pull from another shard of its container or from an orphan
shard, so such a thread can sit queued while sibling cpus are halted, until some cpu of its container schedules or
passes through its idle loop; and a cpu that runs a thread in user mode acts on an offline request only when that
thread next enters the kernel through a path that schedules (the wake-up handler only acknowledges).

## 7. Unverified components

| Component | Path | Lines | Role |
|---|---|---|---|
| Loader | `boot/aloader/` (with `crt0.asm`, `multiboot2_header.asm`, `linker.ld`) | 3,484 | multiboot loader: memory map, PCI scan and BAR report, DMAR scope check, kernel and dom0 ELF load, initial page tables |
| ELF parser | `boot/aelf/` | 607 | ELF loading for the loader |
| Kernel glue | `boot/kernel/` (with `ap_start.asm`) | 7,086 | boot, cpu bring-up, GDT/IDT/TSS, LAPIC/IOAPIC, timer, trap and syscall entry, idle loop, platform hooks, IOMMU driver, debug syscalls |
| Support crates | `boot/astd/`, `boot/vsys/`, `boot/ns16550a/`, `boot/kernel-logger/` | 619, 863, 365, 105 | library code, the syscall ABI of user programs, serial driver, logger |
| dom0 | `boot/dom0/` | 4,805 | the root process of the root container, in user mode: a hello line, one self-test per syscall, and the FP, segment-selector, zombie, kill stress and halt-wake tests |
| Boot scripts | `boot/run.sh`, `boot/run-all.sh`, `boot/tools/` | | QEMU boot of one or every boot variant, the guest-log check and the image checks of §2 |

Line counts are of every tracked file in the directory (`git ls-files <dir> | xargs cat | wc -l`), comments and
blank lines included.

On branch `bench`: the benchmark dom0 (`boot/dom0-bench/`), the device drivers (`boot/ice/`, `boot/ice-linux/`) and
`boot/bench/`, all unverified and all user-level except their boot integration.

## 8. Hypotheses of the theorems on `proofs`

The theorem crates contain no trusted item of §1 (comments aside). They rest on the kernel's trusted items, mainly
`kernel_step_boundary_raw` and the hardware model, and each states its own hypotheses as `requires` or inside the
predicates below. None of them is derived from the boot state or from a run of the exec code: a trace of U states is
a hypothesis of each theorem, and the links to K are `kernel_wf_implies_u_ownership_wf`
(`noninterference/u_facts/src/ownership.rs`), which gives `kernel_u_ownership_wf` from `KernelK::inv`, and
`kernel_wf_implies_u_kill_container_facts` (`liveness/src/kc_kernel.rs`), which gives the liveness world's container-kill
facts (G37, G38) from `KernelK::inv`.

### 8.1 noninterference

Top theorems (`noninterference/src/theorem.rs`): `trace_ni_at`, `third_domain_step_implies_isolated_preserved`,
`pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged`; the two-run theorems
`two_runs_with_equal_domain_steps_implies_equal_domain_views` (`two_run.rs`) and
`two_runs_with_equal_domain_steps_implies_equal_results` (`two_run_results.rs`).

`trace_ni_at` requires:
- `isolated(us[0], a, b)` (`isolation.rs`): the two container subtrees are disjoint, hold no 2M or 1G IOMMU entry,
  share no mapped page, no endpoint, and no IPC-transit partner;
- for every step `i`, with stepper `x` in {`a`, `b`} and `y` the other domain: `kernel_u_ownership_wf` of the state
  before and after; `steps_in_domain(u, cpus[i], x)` (the cpu belongs to a container of `x`);
  `labeled_step(labels[i], u, us[i + 1], cpus[i])` (the step is the U step of its label);
- honest peers: on `IpcEndpointFinish` without `caller_sends`, when the peer is outside `x`, no holder and no queued
  thread of the payload endpoint lies in `y`; on `Share4kLeaf` from a source process outside `x`, the shared frame is
  no 4K page-table or IOMMU leaf of `y` and lies in no 2M or 1G leaf of `y`.

The third-domain and pairwise theorems require the same per step, with `isolated` for every pair of domains. The
two-run theorems also require, for each step of `b` in the two runs: the same label and cpu, equal
`step_choice` (the parts of the post-state the spec leaves open and `b` can see: fresh pointers and frames, refund
choices, moved pages), and `peer_objects_agree` (the objects outside `b` that the step reads are equal); and equal
`domain_view` of `b` at the start. The results theorem also takes a second pair of states, `i2` and `j2`, between
the same two steps of `b` (segment `k2`): a call that write-locks its container in its first step (the quota moves,
the child hotplug requests, `new_endpoint`, `iommu_unmap_4k`) decides its later checks in the state its second section
starts from, and its results agree between (`i`, `i2`) and (`j`, `j2`) when a cpu running at `i` still runs the same
thread of the same process and container at `i2`. Outside the proof (`noninterference/src/lib.rs`): steps of a third party, such as
an ancestor killing a domain; the allocator channel (fresh pointers, excluded by the `step_choice` equality); the
fragmentation-dependent count `merge_2m` returns.

### 8.2 liveness

Top theorems (`liveness/src/`):

| Theorem | Hypotheses besides `world_behavior(b)` | Conclusion |
|---|---|---|
| `world_quiescent_behavior_implies_never_blocked` (`world.rs`) | `world_quiescent(b(0).u)`, `in_world(b(k).u, c)` | `world_next_pre(b(k).u, c)` |
| `world_quiescent_conformant_fair_implies_leaves_within_call_bound` (`world.rs`) | `world_quiescent(b(0).u)`, `world_invocation_conformant(b, c, call, e)`, `c` inside the call from `e` to `i`, `weakly_fair_witness(...)` | `c` leaves within `world_call_bound(call)` steps |
| `world_quiescent_behavior_implies_kill_never_blocked`, `..._kill_container_never_blocked`, `..._exit_never_blocked`, `..._reclaim_never_blocked`, `..._ipc_endpoint_never_blocked`, `..._ipc_pages_never_blocked` (`world.rs`) | `world_quiescent(b(0).u)`, the cpu inside that path, and its `*_wanted_free` (every object its next step locks is unlocked) | that path's next step is enabled, or its next precondition holds |
| `world_quiescent_behavior_implies_new_container_never_blocked`, `..._reply_dangling_never_blocked` (`world.rs`) | `world_quiescent(b(0).u)`, the cpu inside that path | its next precondition (for reply_dangling the conclusion is a conjunct of `in_reply_dangling`) |
| `fair_world_implies_unblocked_thread_eventually_runs` (`run_fair.rs`) | `queue_inv(b(0).u)`, `no_kill_container_marks(b(0).u)`, `unblocked(b(i).u, t)`, and the five hypotheses below | `t` eventually runs, is killed, or is gone |
| `world_zombie_killer_returned_implies_zombie_reclaimed` (`zombie_reclaim.rs`) | `world_quiescent(b(0).u)`; `t` a zombie at `i` in a non-root process write-held by `w`; `!in_kill(b(j).u, w)` (the killer has returned, assumed) | `t` is reclaimed or removed by `k` |
| per-call bounds (`bounds.rs`): thread_exit, kill_process, kill_container, the PCI BAR calls | the call's `*_syscall_trace` | the trace length bound (kill_process and kill_container relative to counts the trace states) |

- `world_behavior` (`world.rs`): every step is a U step of a world family from a state with
  `kernel_u_ownership_wf` and `kernel_u_kill_container_facts` (every container has room for a container kill's retire
  credit, and the root process of a container with processes has no parent; both per-state conditions are proved from
  `KernelK::inv`), and satisfies `world_post_allowed`, which holds the restrictions the U specs lack:
  `share_directory_room` (gap G26) and `kc_allowed` (`kc_pages_backed`, gap G36; `liveness/u_gaps.md`).
- `world_quiescent`: no cpu write-locked, no thread with syscall progress, all page tables and windows unlocked, no
  process or container marked, no cpu `InStep`.
- `world_invocation_conformant`: the cpu's steps from its entry are a prefix of a trace its exec contract allows.
- The five hypotheses of `fair_world_implies_unblocked_thread_eventually_runs` (`run_fair.rs`):
  `timer_ticks_infinitely_often(b)` (every cpu eventually takes a `Schedule` step or would not switch, and every
  orphan-pull cursor eventually pulls, or would pull nothing while its cpu carries no kill mark), `pull_ping_pong_ends(b, t)`,
  `killed_threads_leave_queues(b)`, `shard_cpu_runs_killed_finitely(b, t)`,
  `container_eventually_served_forever(b, ...)` with `shard_service_lost_finitely(b, t)`.
- Not covered: kill_process, kill_container, thread_exit, the dangling reply, IPC endpoint and IPC pages are not
  `WorldCall`s, so the call-bound theorem does not apply to them (kill_process, kill_container and thread_exit have
  the trace-length bounds of `bounds.rs`); the zombie theorem covers non-root processes only.
- For kill_container the statement with content is `kill_container_syscall_trace_table_clause_implies_len_bounded`: from
  the trace's table clause it bounds the length by 3 plus terms linear in the processes retired, the containers retired
  and the threads, with the constants `process_tables_step_bound()`, `NUM_CPUS` and `NUM_PAGES`, plus the number of
  reclaim steps in the trace. `kill_container_syscall_trace_implies_len_bounded` is not a bound despite its name: its
  `ensures` is the partition identity that the trace length equals 3 plus the numbers of its table steps, other-object
  steps, own-page steps and page-move steps.

### 8.3 usermem

Top theorems (`usermem/src/ni.rs`): `mem_step_implies_view_kept_and_isolated`,
`third_domain_mem_step_implies_views_kept_and_isolated`, `mem_trace_ni_at`,
`pairwise_isolated_domains_mem_trace_implies_isolated_and_view_unchanged`, `equal_mem_views_implies_equal_load_value`.

`mem_trace_ni_at` requires `isolated(sts[0].u, a, b)`, `store_buffers_covered(sts[0])`, the four
`iotlb_translations_outside` / `cpu_translations_outside` facts at `sts[0]` (no IOTLB or cpu translation of one
domain names a byte the other maps), and per step `mem_ni_step` (`ni.rs`): ownership well-formedness of both states,
the TLB and IOTLB agreement facts proved from `KernelK::inv` by `u_facts`, `store_buffers_covered`, `mem_step`, the
step inside the domain, and the honest-peer clauses of §8.1 plus `share_4k_frame_outside_iotlb` and
`share_4k_frame_outside_cpu_tlbs` on `Share4kLeaf`. The hardware hypotheses H1-H5 and H7 (`usermem/src/lib.rs`;
there is no H6) are built into the model: the acting cpu is drained (H1), a remote cpu is drained exactly when its
current-PCID TLB, mode or process changes (H2), store buffers are FIFO with forwarding (H3), DMA goes only through a
present writable IOTLB entry (H4), the kernel writes user memory only by zeroing mmap leaves (H5), states are well
formed and buffers start empty (H7). Not proved (`lib.rs`): the TLB and IOTLB facts of the first state, the two
honest-peer conditions above, and any connection between the crate's store buffers and the kernel's
`PendingStore` / `PendingDma` sets. `equal_mem_views_implies_equal_load_value` does not cover a load through a hidden
translation, one whose leaf U does not show: it requires the current process's table to hold a leaf at `va`
(`table_of_size(p.pt->Some_0, size).dom().contains(va)`) and a PCID other than `KERNEL_DEFAULT_PCID`.

### 8.4 deadlockfree

Top theorems (`deadlockfree/src/lock_order.rs`): `two_aligned_acquirers_with_ordered_wants_implies_no_wait_cycle`,
`aligned_acquirers_with_ordered_wants_implies_no_wait_cycle`,
`aligned_acquirers_with_holder_or_same_want_edges_implies_no_wait_cycle`; each ensures `false` from a wait cycle. For
every cpu in the cycle they require `krnl.inv()`, `typed_lock_maps_aligned(krnl, &cpus[i])`, the Acquire phase, the
next cpu holding the object this cpu waits for (or, in the third theorem, waiting for the same object with the same
id, with at least one holder edge), the wanted id at most the object's id, and `lock_id_acyclic(wants[i])`. Trusted
(`deadlockfree/src/lib.rs`, items (a)-(g)): step atomicity (`kernel_step_boundary_raw`); the lock words of §3.1
implement their contracts; the NMI handler serves every flush request without taking a lock; the target of
`ipi_remote_running_to_idle_raw` takes the IPI and acknowledges; the IOMMU completes every queued invalidation;
interrupts are delivered; the trap layer's halt (`halt_until_interrupt`, between kernel steps only) returns after the
event that ends it (§6.7, HW3).

How each hypothesis is discharged (`deadlockfree/src/lib.rs`, sections 1, 3, 4 and 5). Verified means a contract or a
lemma of this repository states it, TCB (x) is an item of the list above, and Argued means a prose argument in that file
that no tool checks:

| Hypothesis | Status |
|---|---|
| `krnl.inv()` | Verified: every locker requires it and the step boundary re-establishes it |
| `typed_lock_maps_aligned(krnl, &cpus[i])` | Verified for each cpu alone; that all cpus align with one `KernelK` at one instant is TCB (a) |
| the Acquire phase | Verified by the lockers' `requires`; the theorems do not use it (deletion test) |
| holder edge: the next cpu holds the wanted object | TCB (b): the holder of the physical lock word has the typed entry |
| same-want edge: a cpu waits behind a per-cpu reader-lock writer that has not taken every slot | TCB (b): the pending bit is not in `KernelK` |
| wanted id at most `kernel_obj_lock_id(krnl, obj)`, mapped pages | Verified: guard lemmas, with the guard each waiter holds |
| the same, containers | TCB (b): the owner depth in the dynamic lock word |
| the same, every other family, pages that are not mapped included | Argued (a): a waiter's id stays the object's id while it spins, by a case analysis of the `update_lock_id` calls that re-key an object. The file says that its list of these calls gives examples of each category and is not complete, so a new re-keying call needs the argument again |
| `lock_id_acyclic(wants[i])` | Verified at the call sites of the blocking primitives; Argued (b) that no site is missed (`l2_entry_lock` does not require it, its caller `lock_window` does) |

Argued as well: (c) the primitives that never wait (`downgrade`, locks born held, `l2_entry_lock` of an unpublished
page) add no edge; (d) from no wait cycle to no cpu waiting forever: every holder releases, because every syscall ends
after finitely many steps. The spin locks are not fair, so no theorem says that a given waiter eventually wins.

### 8.5 pagesafety

Top theorems (`pagesafety/src/page_partition.rs`, `page_holders.rs`, `tlb_safety.rs`): page ownership is unique,
free pages are in a named allocator list, staged pages in a named thread cache, mapped pages are table leaves,
allocated pages hold their named object, page holders are live, and every cached translation, IOTLB translation,
pending store, pending DMA request, cached directory entry and cached context entry names a mapped page or table page.
Each requires `k.inv()`, index validity and the clauses that select the object the claim is about. The cpu-TLB
theorems exempt the kernel PCID (`pcid != KERNEL_DEFAULT_PCID`) and an inactive PCID marked for flush. They rest on
(`pagesafety/src/lib.rs`): `kernel_step_boundary_raw`, `CpuTLB::flush_all_local_pcids`,
`IommuTLB::invalidate_domain`, `write_cr3_pcid`, `ipi_remote_running_to_idle_raw`, the fill model
(`cpu_tlb_subset_of_cacheable`, `iommu_tlb_subset_of_cacheable`), the 2M-split representation in
`src/cpu/cpu_tlb_def.rs`, and the hardware translating every access under the (cr3, pcid) in its CR3 register. They
state facts of one state between sections; they do not say that a teardown finishes.

## 9. Words other cpus read without the lock

A word that another cpu reads without holding its lock, and acts on in a way that reaches a return value or U-visible
state, keeps the steps atomic only if each change of it sits at a commit point of its section (rule in
[lock-model.md](.agents/skills/veriflat-kernel-model/references/lock-model.md), the item that begins
"Lock-free-visible words"; the kill marks, the container owner and the pending vectors are also described in
[Methodology.md](Methodology.md), "Words read without their lock"). The table lists every such word, and the pending
vectors of a cpu, which decide no return value
but are read by hardware, with the phase clause of the code that changes it; file:line are those of the commit that
carries this text. "Acquire" and "Release" are the phases of `LocalContext.lock_phase`; "ends Acquire" means the
contract requires Acquire and ensures Release.

| Word | Set by (phase clause) | Cleared by (phase clause) | Lock-free readers and what depends on the read | Status |
|---|---|---|---|---|
| Container write-owner depth: owner bits of the container's `SpinWord`, `LockControl::WriteOwner`, `ContainerU.write_owner` | `SpinWord::dynamic_wlock` CAS (`src/locks/lock_inner_t.rs:191`) under `dynamic_wlock` (`src/locks/locked_points_to.rs:270`, contract `dynamic_wlock_ensures` `src/locks/lock_cell.rs:346`): the Acquired arm ends Acquire (`lock_cell.rs:380`). Born write-held by `retype_page_perm_2m_to_rwlock` (`src/proc/thread_util_t.rs:252`) and `retype_container_page_perm_to_rwlock` (`:290-291`), phase unchanged; no cpu can request the new container before its creator releases the parent, so these are exempt | `SpinWord::dynamic_wunlock` (`lock_inner_t.rs:200`, store at `:203`) under `dynamic_wunlock` (`locked_points_to.rs:298`): requires Acquire (`:308`), and so does the verified `LockedMap::dynamic_wunlock` (`src/locks/locked_map.rs`) | the requester's load in `SpinWord::dynamic_wlock` (`lock_inner_t.rs:183-190`) gives `DepthConflict`; `wlock_container_unless_killed` (`src/kernel/implementation/locker_unlocker/locker_unlocker_container.rs:10`), called only by `wlock_own_container_and_end_step` (`src/kernel/release_and_finish_syscall.rs:110`, at `:219`), turns it into `ErrorContainerLockOrderConflict` for that function's 13 call sites | Meets the rule since c6d56db24: the acquisition is the last of its section and the release the first of a later one, so every container hold spans a step boundary (the U steps `ContainerLock`, `ContainerRelease` and `NewContainerChildRelease`, [SystemCalls.md](SystemCalls.md)), the owner is visible in U as `write_owner`, and a refusal is true of the recorded state at the refusing read. A section releases at most one container. |
| Kill bit of a process, thread, container or cpu set: `LockControl::Killed`, `being_killed`, `cpu_set_killed` | `try_wlock_and_mark_kill` (`locked_points_to.rs:199`): success ends Acquire (`:233`); `try_wlock_dynamic_and_mark_kill` (`:326`): success ends Acquire (`:364`); `mark_kill` (`:243`) on a held object: requires Release (`:252`). Runtime: `SpinWord::try_wlock_and_mark_kill` (`lock_inner_t.rs:144`), `PerCpuReaderSlots::try_wlock_and_mark_kill` (`:378`) | never: the object is retyped while held marked; `wunlock` keeps the bit (`lock_inner_t.rs:125`, `:293`) | the `*_unless_killed` loops and rounds (`lock_inner_t.rs:61`, `:71`, `:147`, `:184`, `:245`, `:323`, `:333`) give ErrorProcessKilled, ErrorThreadKilled, ErrorContainerKilled, ErrorIpcPeerKilled, a skipped queue head, or a stutter for a losing marker; readers act only on presence, and "not killed" is concluded only under the lock | Meets the rule. |
| Cpu kill mark: `being_killed` of the cpu lock, `CpuU.being_killed` | `mark_kill` (`locked_points_to.rs:243`, requires Release `:252`) via `LockedArray::mark_kill` (`src/locks/lock_array.rs:449`, `:457`), called in `kill_mark_running_victim_cpu` (`src/kernel/implementation/syscall_kill_process/syscall_kill_process_victim.rs:306`) at `:397`, after the killer write-locks the victim's cpu (`:386`) and ends the Acquire phase (`:394`); the section ends there (U step `KillProcessMarkCpu`) | `unkill` (`locked_points_to.rs:748`, requires Acquire `:755`) via `LockedArray::unkill` (`lock_array.rs:477`, requires Acquire `:483`), called at `src/cpu/cpu_def.rs:771` in `CpuLockedArray::ipi_remote_running_to_idle` (`cpu_def.rs:711`, requires Acquire `:724`), a later section that opens with the running-to-idle IPI (`:768`, requires Acquire) and ends Acquire right after the clear (`:772`) (U step `KillProcessCpuToIdle`) | the victim cpu's own entries: `wlock_unless_killed_cli` (`lock_inner_t.rs:69-73`, `:138`) in `wlock_own_cpu_enter_step` (`cpu_def.rs:426`, at `:472`) makes `wlock_cpu_if_running` (`src/kernel/release_and_finish_syscall.rs:37`) return CpuIdle (syscalls, page fault, timer schedule); the two remote `wlock_cpu` callers (`syscall_kill_process_victim.rs:386`, `syscall_kill_container_cpus.rs:661`) prove the cpu unmarked | Meets the rule since c6d56db24: the mark is the commit of one section and the clear the first release of a later one, so a recorded state shows the cpu marked, and every own-cpu entry refused on the mark lies between that state and the clear. |
| Page-table entries, all levels, cpu and IOMMU tables | `page_map_set_published` (`src/pagetable_seq/pagemap_util_t.rs:106`) and `page_map_set_published_in_map` (`:132`), `l2_entry_set_published_locked` (`src/pagetable_concurrent/l2_page_map.rs:112`) and `_unlocked` (`:156`), `iommu_page_map_set_published` (`src/iommu_table/page_map.rs:81`) and `_in_map` (`:119`): each ends Acquire | the same functions: each ends Acquire | the hardware walkers (the fill events of §5); a translation or a fault reaches U, a fault through the page-fault IPC | Meets the rule in both directions (readers act on presence and on absence). |
| Hardware cr3/pcid word of each cpu (`CPU_HW_CR3_PCID_CELLS`), not in U | `TrustedAtomicUsize::store` (`src/cpu/cpu_hw_cr3_pcid_cells_t.rs:72`, requires Release `:76`): entering a user PCID in `switch_to_thread` (`cpu_def.rs:916`) | the same `store`, entering the default PCID: `block_current` (`cpu_def.rs:693`), and the running-to-idle primitive (`src/cpu/atomic_pcid_cr3.rs:123`) from its own trusted body, in its caller's Acquire phase | `TrustedAtomicUsize::load` (`cpu_hw_cr3_pcid_cells_t.rs:46`, ends Acquire `:50`, `:55`) by a flusher that holds the `(cpu, pcid)` needflush entry; the load decides whether a remote flush is sent, and the TLB is in U | A store that enters a non-default PCID runs inside that `(cpu, pcid)` needflush entry's critical section, so the entry lock orders it against the flusher's load: a proof obligation of the verified `AtomicPcidCr3::store` (`src/cpu/atomic_pcid_cr3.rs:130`, entry held in Write mode `:137`), the only verified caller of `TrustedAtomicUsize::store`, whose own contract does not state it. The rest is an assumption (TCB comments of `load` and `store`): a store that leaves a PCID enters only the default PCID, for which no flusher loads, needs no particular phase: a flusher that loads the old word sends one extra flush, and one that loads the new word skips a flush the target no longer needs and leaves the mark (`src/cpu/atomic_pcid_cr3.rs:76-79`); both are benign provided no new acquisition sits between the store and the first release (`src/cpu/cpu_def.rs:688-695`, `:768-772`), which the flush contract allows. |
| Remote-flush and running-to-idle request slots (`FLUSH_REQUESTS`, `RUNNING_TO_IDLE_REQUESTS`, `boot/kernel/src/platform.rs:57`, `:64`), not in U | the sender, inside `flush_remote_pcid` / `flush_remote_va_range` (`src/cpu/cpu_tlb_def/cpu_tlb_flush.rs`, require Release `:31`, `:114`) and `ipi_remote_running_to_idle_raw` (`atomic_pcid_cr3.rs:82`, requires Acquire `:99`) | the target: its NMI handler for a flush, `acknowledge_running_to_idle` (`platform.rs:237`) for the IPI | the sender spins until the target clears its slot; the effects the contracts state fall in the sender's section | Rests on an assumption: the target serves every flush request in its NMI handler and takes and acknowledges the running-to-idle IPI, so the wait ends; the wait is outside the lock order (`deadlockfree/src/lib.rs` items (c) and (d) on `proofs`; Methodology.md, "Open items"). |
| Pending vectors of a cpu (its local APIC's IRR and the IPIs owed to it or on their way; `CpuInterruptState.pending`), not in U | the sender's ICR write inside `ipi_wake` (`src/cpu/cpu_ipi.rs:18`, requires Release `:24`) and `ipi_wake_for_work` (`:44`, requires Release `:47`); the cpu's own timer (event `kernel_k_timer_raised`) | the cpu's own delivery (event `kernel_k_interrupt_delivered`) | the target processor: a delivery acts on presence; `sti; hlt` may halt with a vector still on its way (`kernel_k_sti_hlt_executed`), so no model transition acts on absence; what depends on the word is whether the cpu halts, which reaches no return value and no U state, only the two halting invariants (§6.2) | Meets the rule: both sends require Release, so the ICR write follows the sender's serialization point and every delivery comes after the sender's step; the timer and the delivery are events of the target. |
| IOMMU context entries (hardware) | `IommuRootTable::publish_context_entry` (`src/iommu/root_table.rs:332`, ordered volatile stores `:344-346`): no phase clause of its own; reached under the held root-table write lock via `attach` (`:532`, no phase clause) from `iommu_root_table_attach` (`src/kernel/iommu_tlb_management/iommu_subsystem_mutation.rs:221`), which ends Acquire (`:243`, `:247`), and from `iommu_root_table_migrate_did` (`:208`), which has no phase clause | `IommuRootTable::clear_context_entry` (`:354`, stores `:366-368`): no phase clause; reached via `detach` (`:505`) from `iommu_root_table_detach_owned` (`iommu_subsystem_mutation.rs:103`), `iommu_root_table_migrate_did` (`:206`) and `iommu_root_table_detach_array` (`:290` → `detach_array`, `root_table.rs:628`) | the remapping hardware: the context-cache fill (`kernel_k_iommu_context_cache_filled`, U step the identity, `kernel_env_step_spec.rs:601`) and DMA translation (`kernel_k_dma_issued`/`_completed`, U unchanged, `kernel_step_wrappers/env_steps.rs:191`,`:227`); device state and DMA effects are not in U. The IOTLB fill also reads the entry's DID, but its U gate (`iommu_tlb_subset_of_cacheable_u`, `kernel_env_step_spec.rs:305`) reads the U projection, which changes only at locked step boundaries | Rests on an assumption: the entry's only lock-free readers are the remapping hardware, and no U-visible state depends on the store's commit-point order — the context-cache fill and DMA are U-identity, and the IOTLB fill's U gate reads the locked-boundary U projection while its K-level cacheability (`iommu_tlb_subset_of_cacheable`, `kernel_env_step_spec.rs:31`) is the fill event's gate and a trusted postcondition of the invalidation primitives (`invalidate_domain`, `invalidate_iotlb_domain`, `src/iommu/iotlb.rs:82`, `:115`; the invariant conjunct is `iommu_tlb_wf`, `src/kernel/iommu_tlb_management/iotlb_wf_spec.rs:19`), kept by the invalidation discipline: every clear/migration invalidates the DID under the root-table lock, and `iommu_root_table_migrate_did`'s final invalidate (`iommu_subsystem_mutation.rs:213`) drops whatever hardware cached mid-section. All callers hold the root-table write lock; `syscall_pci_attach_dma` (`syscall_pci_attach_dma.rs:137`, whose attach ends Acquire by contract) and the kill/exit reclaim (`kill_reclaim_unown_functions` in `syscall_kill_process_reclaim.rs`, `syscall_thread_exit_reclaim_unown.rs:164`) acquire nothing after the store and release nothing before the clear; the IPC handoff (`syscall_ipc_pci_helpers.rs:516`) sets and clears in one section (`migrate_did`) and then write-locks the peer scheduler shard (`:666`); harmless under the assumption because the early clear only withdraws hardware capability (DMA and fill are may-events, not must-events), the republished entries keep their root (`process_iommu_root_table_wf` names the owner table's cr3, `src/kernel/memory_management/iommu_root_table_spec.rs:28`) and change only the DID label, and any mid-section refill for the new DID is covered by the post-step fill event (`did_bdf` carries `new_did` at the boundary). The invalidate primitives' cacheability postcondition is stronger than hardware guarantees mid-migration (the domain may refill while other functions still carry the old DID); no current proof relies on the mid-section emptiness, and the contract hardening is tracked for the next round. |

Checked and not listed: the own cpu's `state` and current objects, offline request flags, needflush flags, PCID
counters and allocator, quotas, caches, pools and scheduler shards are read only under their locks; reader slots, write
bits and the L2 window-lock bit are read lock-free only by spinning waiters (the hardware ignores the window-lock
bit); `KillerInfo` is ghost; of `cpu_op`, the running states and store buffers are ghost, the pending vectors are the
row above, and each cpu's interrupt flag, halt state and halt decision are its own; the trap layer's flag `timer_on`
does not reach the model, and `PRESENT_CPUS` and the started flags reach it only as `cpu_present`, which does not
change once `smp::start_aps` has returned.
