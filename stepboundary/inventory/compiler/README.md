# Compiler and lexical leaf audit

Use the pinned VeriFlat toolchain and put NASM on `PATH`. Supply a clean proof source checkout and an output directory. An optional clean main checkout lets the audit compare freshly generated lexical leaf identities.

```sh
systemd-run --user --scope -p MemoryMax=30G \
  stepboundary/inventory/compiler/audit-review.sh PROOF_WORKTREE REPORT_DIR MAIN_WORKTREE
```

The runner generates lexical evidence from the same proof checkout as the monolith and boot THIR. It records the commit and input hashes in `metadata.json`. The optional comparison uses family, definition file and operation name with multiplicities. The primary evidence joins current source spans to typed calls and assignments. It does not relocate sites from another revision.

Boot root selection starts with the loader and AP entries, IDT registration targets and the syscall assembly targets present in the checked source. The audit follows resolved direct THIR edges, records additional untraced boot crossings and separates compiler bodies with no indexed callee body. This is syntactic reachability. Erased proof operations, indirect calls and instance-specific dynamic feasibility need additional evidence. A near source location or an unbound generic call is not proof of the receiver's field family.

| File | Evidence |
| --- | --- |
| `roots.tsv`, `boot-entries.tsv` | Selected boot/runtime entry paths and typed monolith crossings |
| `production-contracts.tsv`, `production-contract-calls.tsv` | Direct production postconditions and resolved calls. Whole-K clauses bind to the declared tracked actor and the correct old/final state or named saved endpoint. |
| `leaf-obligations.tsv`, `leaf-obligation-sites.tsv` | One row per lexical producer/family pair and its individual site obligations. Exact definition binding and weaker candidate evidence stay in separate columns. |
| `family-summary.tsv` | Whole, carried, guarded, pre-environment, field, adapter and unresolved counts for each family. Each column has a separate rooted count. |
| `outer-contract-subcalls.tsv` | Rooted calls inside a producer with a whole-K contract where the callee lacks independent whole-K evidence. A generic DefPath without a family binding is marked explicitly. |
| `conditional-evidence.tsv`, `proof-bindings.tsv` | Negative regression conditions and proof-source bindings. The observer-cell adapters preserve a selected peer cell and its lock ID. Guard-refusal proofs do not execute the membership call. |
| `remaining-producers.tsv`, `priority-producers.tsv` | Unresolved definitions ranked by distinct rooted, family-bound direct calls. The priority table includes a sample source span and caller. Raw actorless helpers need an owning caller with a tracked permission. |

The checked source contracts and fixture bodies are the input evidence. Run Verus separately on that source revision to establish their proof status. A proof on a whole enclosing transition covers that boundary. Its internal calls require their own proofs to count as independent leaves.

### Named lock theorem evidence

`named-theorem-bindings.py` joins successful Verus function results to rustc THIR calls with a mutable `KernelK` field receiver. It uses the same raw DefPath and field to find corresponding monolith production calls. The join normalizes the crate name and requires the same resolved implementation and method path with a unique source declaration. Generic retype-to-insert routes are joined over two resolved calls and have their own column. Standalone whole-K fixtures, constituent calls in a multi-operation proof, conditional negative evidence, and erased tracked carry are labeled separately. This table does not confer a production postcondition. The family counts give distinct (field, raw DefPath) theorem bindings alongside the independent lexical (field, declaration, method) population.

Run from a private proof worktree with the pinned toolchain and Verus available. Set `OUT` to a private output directory and `STEPBOUNDARY_AUDIT_TARGET` to a private cargo target.

```sh
mkdir -p "$OUT"
stepboundary/verify-stepboundary.sh --verify-module named_lock_primitives \
  --verify-module nested_named_locks --verify-module locked_map_membership \
  --verify-module named_payload_carry --time-expanded --output-json > "$OUT/proof.json"
python3 stepboundary/inventory/audit-lexical.py . "$OUT/lexical"
```

Use the same checkout for the erased Rust compiler scans. The theorem crate guards its ghost-only imports. No source edits are required between verification and THIR extraction.

```sh
set -o pipefail
RUSTC_BOOTSTRAP=1 cargo rustc --manifest-path stepboundary/Cargo.toml --locked --lib \
  --target-dir "$STEPBOUNDARY_AUDIT_TARGET" -- -Zunpretty=thir-tree \
  | python3 stepboundary/inventory/compiler/thir-calls.py stepboundary --mutable \
    --caller 'named_lock_primitives|nested_named_locks|locked_map_membership|named_payload_carry' > "$OUT/fixture.tsv"
stepboundary/inventory/compiler/emit-thir.sh . VeriFlat \
  | python3 stepboundary/inventory/compiler/thir-calls.py . --body-spans \
    --caller '::locks::(locked_map|lock_array|lock_array_2d|token_lock)::|::(page_allocator_map|cpu_offline_flags_map)::|locker_unlocker|process_subsystem_mutation|pagetable_util_t|pagetable_concurrent_util_t|thread_util_t|process_util_t|endpoint_util_t|syscall_kill_container_retire_objects|allocate_free_[124]|move_cache_page_to_pool|move_pool_page_to_cache|subsystem_mutation_iommu_table' \
    > "$OUT/production.tsv"
```

In the proof worktree, generate the tables and their input digests.

```sh
python3 stepboundary/inventory/compiler/named-theorem-bindings.py . "$OUT/proof.json" \
  "$OUT/fixture.tsv" "$OUT/production.tsv" "$OUT/lexical/leaves.tsv" "$OUT"
```

### Reconcile with the lexical mutation pairs

Run the normal compiler audit on the same frozen proof revision. Keep the complete monolith THIR table with body spans. The theorem report can consume it directly, and resolves both the raw declarations and the real production calls from that table. Include the `unlocked_map_membership_carry` and `unlocked_cpu_carry` modules in both the Verus filter and the fixture THIR caller filter above.

```sh
stepboundary/inventory/compiler/emit-thir.sh . VeriFlat \
  | python3 stepboundary/inventory/compiler/thir-calls.py . --body-spans > "$OUT/monolith.tsv"
stepboundary/inventory/compiler/emit-boot-thir.sh . \
  | python3 stepboundary/inventory/compiler/thir-calls.py boot --body-spans > "$OUT/boot.tsv"
python3 stepboundary/inventory/compiler/report-calls.py . "$OUT/monolith.tsv" "$OUT/boot.tsv" \
  "$OUT/production-report" --lexical-dir "$OUT/lexical"
python3 stepboundary/inventory/compiler/named-theorem-bindings.py . "$OUT/proof.json" \
  "$OUT/fixture.tsv" "$OUT/monolith.tsv" "$OUT/lexical/leaves.tsv" "$OUT/named-report"
python3 stepboundary/inventory/compiler/reconcile-named-bindings.py "$OUT/production-report" \
  "$OUT/named-report" "$OUT/reconciled" --monolith-thir "$OUT/monolith.tsv"
```

The reconciliation retains `boot_roots` as exact indexed call-site evidence.
`definition_body_roots` follows local DefId edges through the same frozen THIR
from compiled boot entry crossings. `root_index_union` combines these indexes.
Definition-body reachability alone does not resolve which field instantiates a
generic call or establish a producer's holdings guarantee.
`typed_projected_family_roots` and `typed_projected_family_sites` record
the subset with a rooted resolved call and an explicit mutable family
projection of the corresponding compiled representation. Other rooted
definition bodies retain the weaker evidence above.


The reconciliation requires an exact family, declaration, method and bound compiler DefPath, and rejects mixed source revisions. Each lexical pair appears once, with all matching theorem evidence and fixture prerequisites retained. Conditions and negatives are orthogonal to the exclusive coverage columns. Sequence components remain evidence for their whole sequence. The outside-pairs table includes erased tracked operations and any fixture with no unique lexical match.

### Actor-owned payload writebacks

The payload table checks the verified fixture's typed `KernelK` borrow and its single resolved mutation of the borrowed value. It records the concrete member for generic `take`, `put`, and `set`, and separates in-body owner evidence from exact one-level producer bindings. A typed production call with a longer or unproven owner route remains in the unresolved call column. These fixtures carry the section-entry relation under the raw preconditions. The table does not count whole-K posts on the enclosing quota owners as payload coverage.

Verify the four `*_writebacks` modules with `--time-expanded --output-json`, then generate the fixture THIR table using the erased Rust command above with the caller filter `thread_(state|quota|nested)_writebacks|page_payload_writebacks`. Use the full monolith THIR table with body spans.

```sh
python3 stepboundary/inventory/compiler/actor-payload-bindings.py . "$OUT/proof.json" \
  "$OUT/fixtures.tsv" "$OUT/monolith.tsv" "$OUT/payload-report"
```

The CPU and queue batch additionally uses `cpu_transition_writebacks` and `queue_writebacks` in the proof and fixture THIR filters. Pass the payload report to reconciliation with `--payload-report "$OUT/payload-report"`. The payload report traces up to three additional resolved calls. Each forwarded map edge must pass a bare formal parameter at its compiler-resolved mutable argument position or start from the concrete `KernelK` field. The report retains multiple concrete nested members together when they share a single lexical family and generic DefPath.

Private CPU descendants have separate sequence evidence.

```sh
python3 stepboundary/inventory/compiler/cpu-inner-calls.py \
  "$OUT/named-report/named-theorem-bindings.tsv" "$OUT/monolith.tsv" "$OUT/private-cpu-sequences.tsv"
```

Include `rooted_payload_writebacks`, `rooted_nested_calls`, `rooted_cpuset_writebacks`, `rooted_page_transitions`, and `pcid_allocator_writebacks` in the proof filter and in the erased fixture THIR caller filter for the rooted leaf batch. Use the same frozen proof checkout as the `checkout` argument to both evidence extractors. The payload extractor also records page-array producer forwarding when a fixture calls the producer with `&mut krnl.pg_arr` directly. A direct producer in this route has an empty fixture borrow column. Its production evidence identifies the original argument and every verified forwarding level.

### Modeled writes and erased intermediate cuts

Generate this source-bound table from the same proof checkout and a successful full-crate Verus report.

```sh
stepboundary/verify-stepboundary.sh --time-expanded --output-json > "$OUT/proof.json"
python3 stepboundary/inventory/compiler/modeled-write-bindings.py . "$OUT/proof.json" "$OUT/modeled-report"
```

The table identifies the producer and exact source call, whether it survives erasure, and the scope verified by each fixture. An owner sequence applies only at its specified boundary. The historical tracked window lower-half take falsifies framing while the entry is absent and proves exact restoration after reinsertion. The live window acquire, release, and stale-set writers borrow the lower half and keep its map entry. Retirement has a separate raw cut after the root is unpublished. The holdings relation at the intermediate cut remains unclassified. Keep the source-bound table separate from runtime root attribution and whole-K production counts.

### Page-table writebacks and private owner sequences

Generate the page-table report with the proof checkout used for verification.

```sh
python3 stepboundary/inventory/compiler/pagetable-writeback-bindings.py . "$OUT/pagetable-report" "$OUT/proof.json"
```

The report binds each verified fixture to its producer and the source tokens of its call. It labels checked raw cuts, full writebacks, and nested owner sequences separately. A nested producer inherits evidence for the reported sequence boundary. The same-source compiler evidence can establish an exact child writeback when the owner only obtains the typed root and lower permissions and calls that child. The scanner checks the resolved callee, the forwarded lower permission and actor, and that there is no other executable or modeled write. It identifies a following actor lower-backup update as a separate modeled effect. For a verified exclusive-root caller whose child takes the higher half by shared reference, the child preserves the root slot and its lock ID and holders. Its verified context postconditions keep the actor and typed permission map stable. The checked in-place lower borrow keeps the key present. These facts discharge the premises of the existing backup-reflection fixture, so the section-entry carry can be reflected across the isolated backup assignment. The reflected carry has its own scope and does not establish the invariant at that intermediate cut. When the child changes the higher half, the verified completed owner's final typed guard permits a proof fixture to restore only the old backup. Its exact postcondition reconstructs the model state at the raw child writeback. The scan's L1 and L2 branches use this method at their nested calls and retain the trusted table-page permission conversion, which has no further kernel-state mutation. On the L3 retirement-scan branch, two checked production clauses show that the child leaves the lower half and the wrapper leaves its backup unchanged. This binds the verified directory writeback to the nested `remove_l4_entry` call for that branch. Per-function evidence requires a genuine selected verifier result. Verus can emit successful zero-time entries for unselected functions in a filtered profile, and the extractors omit those entries.

The source-only tables can be attached to the reconciled ledger by exact family, method, and current declaration location. The appendix preserves verified fixture scope, unmatched declarations and the typed ledger's existing status. Root IDs in this appendix describe the original ledger pair and supply no new claim about the source-only site.

```sh
python3 stepboundary/inventory/compiler/join-source-bindings.py \
  "$OUT/reconciled" "$OUT/modeled-report" "$OUT/pagetable-report" "$OUT/source-pairs"
```

The gated `kill_container_retire_fill_pools` contract has two conclusions with the same old state and actor. One establishes reflexivity at the detached state and the other establishes the adjacent fill writeback. The audit classifies this pair as guarded. `kill_container_retire_commit` discharges the guard at the real call from the detach postconditions and the actual page list.

Pass `--kernel-profile SOURCE_SHA KERNEL_JSON` to the modeled extractor to include the checked inline writes and pre-environment cuts. This requires a successful whole-kernel profile with nonzero timing records on the same declared revision. The timings describe the complete production owner that contains the cut.

### Replay retirement and window section cuts

Use the retained compiler audit, THIR and whole-kernel expanded Verus JSON
from the same frozen source. The kernel run's source SHA is an explicit
attestation because Verus JSON does not record it.

```sh
python3 stepboundary/inventory/compiler/section-bindings.py \
    "$checkout" "$evidence/production-report" "$evidence/monolith.tsv" \
    "$evidence/kernel.json" "$output/sections" --kernel-source "$source_sha"
```

Pass `--section-evidence "$output/sections"` to `report-family-proofs.py` to
include this appendix. It distinguishes direct scoped R, external induction
using T over the checked unlock edges, and an exact child of a checked owner.
The write-root window path also refreshes the ghost backup. Its enclosing
owner time covers both operations. Section rows do not change typed counts.
The source join accepts an additional same-revision modeled appendix with
`--additional-modeled REPORT_DIR REPORT_STEM`. Its metadata and bindings use the
same format as the ordinary modeled appendix.
For the nonroot retirement pre-unlock cut, pass the same-source standalone
profile with `--theorem` and `--theorem-source`. The adjacent producer
contracts are guarded. The retirement commit verifies both guards from its
original inputs and the actual fill's old physical page-write guarantee.
T composes the checked edges up to the pre-unlock state.

For a bounded inventory of the retirement and map environment calls, replay the
source cuts with the section appendix produced above.

```sh
python3 stepboundary/inventory/compiler/environment-cuts.py \
    "$checkout" "$evidence/production-report" "$evidence/monolith.tsv" \
    "$output/sections" "$output/environment"
```

This lists direct calls in the kill-process, kill-container, thread-exit and
map-4k implementation trees, plus the allocator drain called during retirement.
An unclassified row still needs a path-specific interpretation. Typed mutable
events lexically later in the owner help locate candidate continuation edges.
Their presence does not establish a control-flow path or a missing proof.

To cross-check the page and PCID payload evidence, regenerate
`modeled-write-bindings.py` with the frozen kernel profile, then regenerate
`join-source-bindings.py`. Join those source bindings back to the exact
typed calls.

```sh
python3 stepboundary/inventory/compiler/payload-cut-edges.py \
    "$evidence/production-report" "$evidence/reconciled" "$output/source-pairs" \
    "$evidence/monolith.tsv" "$output/payload-cuts"
```

The appendix distinguishes the three actual page writeback assertions and
the two PCID allocator fixture carries from nested owner-only evidence.
The outer allocator writeback includes both its reference counter update
and ghost process membership edit before the typed borrow ends.
The same join records CR3 payload calls with both typed mutable arguments and
lists the erased CPU permission transfers as source-only owner evidence.

### Raw cuts with a failing invariant

The PCID allocator's executable counter write preserves peer holdings and temporarily disagrees
with the old ghost process set. The IOMMU root-table ownership bit likewise disagrees with the
old ghost owner after a change, as checked at the live `set_owner` call to `Array::set`.
An independent same-token fixture proves peer holdings at the raw ownership-bit write.
A window acquire or release on an exclusively held root changes the lower half before the
owner refreshes its backup, leaving the backup invariant false at the raw cut. These findings
identify the operations and their checked intermediate states. The ordinary complete writeback
includes the following ghost mutation. In the shared-root window branches the owner performs
no backup refresh, and the section appendix records the same-state child boundary.

The family reporter writes `level1-terminal.tsv` and `level1-terminal-summary.tsv` for the
entire lexical population. Pass `--monolith-thir "$OUT/monolith.tsv"` to enable the checked
boot and uncalled-definition dispositions. The process instantiation of the private
region retype has a boot-only concrete map argument. Its generic DefPath also has runtime
roots through the thread instantiation. The CPU page-table `remove_l2_entry` definition has
no resolved direct caller, while its IOMMU namesake does. The ledger keeps indexed direct
call sites, broader definition roots, checked cuts, guards, and remaining sites without
a fixture route distinct. Its raw-invariant-failure column is independent of peer-holdings
coverage. A checked path with an open path or guard keeps the remaining obligation visible.
