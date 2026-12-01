# KernelK lexical mutation inventory

Run these tools against a checked-out VeriFlat source revision. The scanner reads the tracked Rust files in `src/`, `crates/` and `boot/` and includes modeled permission writes in proof code.

```sh
python3 stepboundary/inventory/audit-lexical.py /path/to/source /path/to/output
```

The command can run from another working directory. It writes `inventory.tsv`, `leaves.tsv` and `metadata.json` to the output directory. Metadata records the source commit, whether the scanned source tree has tracked changes, the hash of those changes and the actual scan counts. It checks that the resolver accounts for every input occurrence and emits unique family and leaf-definition pairs.

- `inventory.tsv` records lexical occurrence locations, mutable receiver and permission candidates, and operation roles. A mutable borrow is evidence of mutable access. Its later consumer supplies evidence of a write.
- `leaves.tsv` records the containing producer, selected or candidate definition, actor expression and reason for each classification. Leaf rows group concrete writes and selected mutators. Primitive rows separately identify lower-level permission and hardware operations, including some operations also listed as leaves.
- `metadata.json` summarizes counts by field family and site classification.

The resolver uses source-level types, aliases and receiver projections. Compiler overload resolution, macro expansion, transitive reachability and proof coverage require separate evidence. The selected source definition is a reviewable lexical match. An actor expression is the one exposed by that source; a missing actor expression is retained as such.

A CloudLab A smoke run against clean main `27db0c7e` scanned 1,123 files and 7,541 definitions. It produced 4,654 occurrence and site pairs, 388 lexical leaf pairs across 23 fields, and 87 primitive pairs. The generated reports live outside the source tree.

## Proof status and SMT costs by family

Run the compiler audit and named reconciliation first. Pass their output directories and the clean source checkout they scanned. The report can also use the separate source-only appendix and raw Verus profiles. Output belongs in a private directory outside the checkout.

```sh
SHA=$(git -C "$CHECKOUT" rev-parse HEAD)
python3 stepboundary/inventory/compiler/report-family-proofs.py \
  "$CHECKOUT" "$OUT/lexical" "$OUT/production-report" "$OUT/reconciled" "$OUT/families" \
  --source-pairs "$OUT/source-pairs" --named-evidence "$OUT/named-report" \
  --modeled-evidence "$OUT/modeled-report" --pagetable-evidence "$OUT/pagetable-report" \
  --profile theorem "$SHA" "$OUT/proof.json"
```

Add `--profile kernel "$SHA" "$OUT/kernel.json"` if the frozen checkout also has raw kernel `--time-expanded --output-json` results. The bench runner's `raw.json` is suitable input for the theorem profile. Each profile takes a declared SHA because raw Verus JSON has no source revision. A theorem profile with a hash in the supplied binding metadata is labeled accordingly. Kernel profiles and other unmatched profiles retain their declared provenance. Failed runs, different declared commits, and zero-time records do not supply timings.

`family-summary.tsv` counts lexical pairs by contract form and checked scope. `family-rooted-summary.tsv` restricts those counts to pairs with compiler root evidence. `per-leaf.tsv` records each pair's original producer, guard or saved endpoint, and available original call sites. A candidate old/final `ensures` is a proof obligation at a real mutable `KernelK` producer with a tracked actor and still requires review of the environment cut. Field and actorless operations retain their owning transition and permissions. `leaf-timings.tsv` separates exact kernel function measurements from complete fixture equations. No outer function time is assigned to an inner leaf. `production-owners.tsv` includes owning contracts outside the lexical pairs. `source-only.tsv` and `model-boundaries.tsv` separately retain source-bound cuts, caller sequences, historical negatives, and model boundaries without changing rooted counts.

`source-only-pair-view.tsv` and its family summary keep the same lexical denominator as the typed report. They identify only exact source bindings with checked direct scopes as additional model evidence. A measured full old/final contract on that exact producer is reported as old/final R. Direct source fixtures with a carried endpoint remain carry. Nested owner sequences, private subcalls and historical negatives stay in the appendix. This view does not change typed reachability or coverage.
