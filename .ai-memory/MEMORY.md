# VeriFlat AI memory

This directory contains only durable project context that is not already
captured by the repository instructions or obvious from one implementation.

## Authority

1. `AGENTS.md` is the repository-wide source of truth.
2. Live code and contracts are the semantic authority.
3. The matching skill under `.agents/skills/` owns detailed workflow and current
   model rules.
4. These notes are orientation aids, not specifications. Re-check them against
   live code and the matching skill before making a design decision.

## Current notes

- [Memory model](project_memory_model_core_concepts.md) — page metadata,
  addresses, indices, tracked physical-memory permissions, and IO (PCI BAR)
  pages: the BAR table, IO leaves, and BAR mapping.
- [Runtime protocols](project_runtime_protocols.md) — user-view syscall
  contracts, `KernelSteps`, staged allocation, and unlock cleanliness.
- [IOMMU model](project_iommu_identity_and_static_root_table.md) — anchor-DID
  identity, the static VT-d root table, PCI function ownership (per-process
  arrays, claim, transfer, release at death), and IOTLB state.
- [NUMA plan](project_numa_plan.md) — single-kernel NUMA design: node tags,
  per-node arrays/pools, per-node RwLock reader counts, lazy page-table replicas.

## Open tasks

- TODO: Consolidate related invariants by object and responsibility into the
  appropriate existing `*_wf` definitions, avoiding proliferation of separate
  `*_wf` equations while preserving semantics and object boundaries.
- Rename existing lemmas whose names do not state what implies what
  (`kernel_walk_state_preserved_for_held_objects_unchanged`-style names are fine)
  to the `<premise>_implies_<conclusion>` form, repo-wide, as a separate
  rlimit-neutral rename round (user request 2026-10-29). The former example
  `lemma_l4_index_path_le_successor` was already renamed (impl-2/3 rename batch).
- The process-retire steps of `kill_process` and of `kill_container`'s root
  state only that the 4K quota grows (3 or 5 pages in K). Making them exact
  needs the IOMMU-table bit in `ProcessU`, a change of the K-to-U projection
  that touches the noninterference and liveness crates; design it and get
  approval first.

## Deliberately omitted

Historical verification counters, timing snapshots, completed migration
handoffs, old proof scaffolding, and superseded lock-map designs belong in Git
history. In particular, do not recover `LocalContext::wf()`, `lock_seq`,
`user_view_locking_state`, or former scalar/object-parallel ledgers from old
commits. The current `LocalContext` uses typed held-lock maps only (the former exact
`lock_id_set` ledger was removed); see the kernel-model skill and live code.

When a durable design changes, update the relevant note in place instead of
adding another dated milestone file.
