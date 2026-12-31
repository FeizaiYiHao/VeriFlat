# Verification and handoff

- In Windows-hosted sessions run builds in WSL at
  `/home/xiangdc/VeriFlat`.
- During development, use the split Cargo-Verus workspace. Start with
  `./verify-workspace.sh --package <package>` and narrow further with
  `--verify-only-module`/`--verify-function` when appropriate. Do not use the
  monolithic build for routine proof iteration; reserve it for final
  cross-crate closure and same-scope performance measurements.
- Changing only Verus CLI selection or profiling arguments may reuse a Cargo
  artifact produced with earlier arguments. If a real cold rerun is required,
  invalidate only the affected package under that run's
  `target/verus-focus/<package>/verus-partial`; never treat a cached no-op as
  fresh verification.
- A focused run that reports 0 verified has verified nothing, even with 0
  errors. Check the module name first: a module file can exist and hold no
  function.
- Each `--package` run uses its own target directory and lock,
  `target/verus-focus/<package>/verus-partial` (whole workspace:
  `target/verus-focus/_workspace/verus-partial`). `--package` runs of different
  packages may run concurrently; runs of the same package serialize. As in
  `AGENTS.md`, only module- or function-level runs count as focused (light); a
  whole-package run is heavy and counts toward the two-job limit. The first run
  of a package cold-builds its dependencies (vstd included) into its own
  directory; each package directory takes about 0.8 GB of disk. A `--package`
  run passes `-Zthreads=8 -V parallel-hir-lowering` to Verus by default, before
  the arguments given after `--`; a whole-workspace run does not.
- Focused/workspace: `./verify-workspace.sh --package <package>` and
  `./verify-workspace.sh`. Monolith:
  `./verify.sh --num-threads 32 --time`. On branch `proofs` only, the five
  theorem crates, each its own Cargo workspace outside the split workspace:
  `noninterference/verify-ni.sh` (also `noninterference/u_facts`),
  `liveness/verify-liveness.sh`, `usermem/verify-usermem.sh`,
  `deadlockfree/verify-deadlockfree.sh`, and `pagesafety/verify-pagesafety.sh`.
  They build vstd and the kernel crates for their exported specifications and
  do not reverify the kernel. `./verify-theorems.sh` runs all five and prints
  one summary (status, verified count, errors, rlimit, and run number per
  crate); `--jobs 1|2|3` sets the parallel lanes (default 3 on a machine with
  48 threads and 56 GB available, else 1), `--fresh` re-verifies crates whose
  inputs are unchanged, and arguments after `--` go to every script. The
  scripts share the target directory `target/theorems` (lane k > 0 of the
  driver uses `target/theorems-lane<k>`), so vstd and the kernel crates are
  built once per directory, not once per script; this needs the five
  `Cargo.lock` files to pin the same registry versions, which the driver
  checks. Cargo's fingerprints (source content checksums, each crate's Verus
  arguments, and the `.vir` files it imports) rebuild a kernel crate and every
  theorem crate above it when kernel sources change. Runs in the same
  directory serialize on Cargo's lock. A whole run of each script, and of the
  driver, counts as a heavy run. Report each run number; a crate shown as
  cached (no verification results) is not a counted result.
- Reproduce a monolith-only failure on one module with
  `./verify.sh --no-erasure-check --verify-only-module <monolith module path> --expand-errors`.
- Pipeline measurement:
  `./verify-pipeline.sh`, which runs
  `verus/source/target-verus/release/cargo-verus verify --pipelined-erasure --workspace --exclude VeriFlat -- --num-threads 32 --time`.
  Use Cargo's default concurrency. Label vstd and every VeriFlat artifact
  independently hot/cold; a fully cached no-op is not a benchmark. For cold
  vstd run `cargo clean -p vstd` in ordinary `target`; for hot vstd warm it
  with one pipeline run, never through vstd's standalone manifest, then
  `./verify-pipeline.sh --cold-veriflat`.
- Batch edits between runs. During implementation, finish a coherent batch
  (contract edits plus every caller update they force) before launching
  verification, and fix all reported errors together in the next batch.
  Repeated runs belong only to the final cleanup/optimization stage; even there,
  batch deletion candidates across independent functions into one run.
- During development, never rerun a green verification for timing. Use the
  rlimit already reported by that run to judge cost and move on. Wall-time
  measurement and interleaved A/B runs happen only once, for the final report.
- Typecheck first, then verify the smallest function/module/package. Completed
  cross-crate work on `main` requires the full monolith (`./verify.sh`) and the
  default KVM boot `boot/run.sh`, both green at the handed-off commit. The
  monolith is the required whole-tree check: a handoff or integration runs only
  the full monolith, not the whole split kernel workspace
  (`./verify-workspace.sh` without `--package`) as well. Per-crate `--package`,
  module, and function runs remain a development tool. After `main` is merged
  into `proofs`, the kernel monolith and the theorem crates there
  (noninterference, liveness, usermem, deadlockfree, pagesafety; run them with
  `./verify-theorems.sh --fresh` after the monolith) must be green;
  after it is merged into `bench`, the benchmark dom0 must boot under KVM.
- Use `--time-expanded` to inspect equation-level cost. A structurally large
  equation may justify a higher `--rlimit` or `#[verifier::rlimit]`; high rlimit
  alone does not determine proof quality or speed. Measure the uncapped cost,
  report the old and new ceilings, and use the smallest practical ceiling.
- Any single verification equation exceeding 10 seconds of SMT time is
  abnormal. Diagnose accumulated context, producer/trigger shape, quantifier
  expansion, and proof boundaries; simplify, isolate, or split the equation
  before handoff. Do not use a higher rlimit to excuse a >10-second equation.
  Performance reports include Rust, VIR, verification, SMT, wall, and rlimit
  under identical cache/thread scope.
- For comparisons, freeze the source versions and keep the binary, arguments,
  threads, source path, and artifact reuse equivalent; disclose unavoidable
  differences. Interleave baseline/candidate runs, include every sample in the
  comparison, and avoid concurrent heavy verification. Report observed variation
  and repeat as needed before treating a slowdown or speedup as reproducible.
- Shuffle-order fragility screening and merge acceptance must use BOTH families
  (`global` = all declarations hoisted to the front, sorts and datatypes in
  their original order, then the function and constant declarations shuffled,
  then all assertions shuffled into one order; `all` = declaration positions
  kept, only assertion segments shuffled) AND BOTH modes (single-query = a fresh
  z3 per definition, which runs that definition's own queries; whole-module =
  the module's queries run consecutively in one z3). A speedup counts only if
  both families' medians drop >10%. A new order-sensitive function = any
  family/mode where the baseline has 0 failures but the candidate has a failure.
  The `global` family's declaration hoisting is a screening artifact: a
  natural-order outlier comparison alone is not evidence of an optimization. In
  the two merge pilots measured, whole-module replay in the `all` family came
  close to the monolith's measured cost, while single-query replay in that
  family missed most of the merge cost in one of them.
- Never let self-made tooling stall a session: wrap temporary scripts and
  multi-file rewrites in `timeout`, dry-run them on the largest target file
  first, prefer line-based edits over multi-line backtracking regexes, launch
  verification in the background and follow it through the runtime's completion
  notification or short bounded log polls, and remove stray processes and
  temporary scripts before moving on.
- Report results in the conversation. Do not retain verification reports,
  handoff records, run logs, profiles, or benchmark source snapshots. Use
  temporary files while measuring and remove them before handoff. Keep only
  the shared run counter, not a persistent history of commands or results.
- Deliver the full report by writing it to the designated report file outside
  the repo tree (the orchestration record directory), not only in the final
  message: a print-mode runtime captures just the last message, so a report
  left only in stdout is truncated or lost. The final message is a summary;
  still report every run number in the conversation. This delivery file lives
  outside the repo and does not conflict with the no-retained-reports rule
  above. A dispatched subagent works directly and does not spawn its own Task
  subagents in a print-mode runtime (the parent can exit at a background-wait
  ceiling before the child finishes, orphaning the work).
- Every commit message records an approval line
  `Approval: panel=<panel>, owner=<owner>`; AGENTS.md (Approvals) defines the
  values and which commits need the three seats. For a commit that needs them,
  write `panel=pending` until all three seats have audited the change, and the
  panel spelling that matches the seats once they have. `pending`, `none`, and
  `知会` do not count as approved, and a commit without a recorded approval is
  unapproved.
  Handoff reports list the approval tier and the panel/owner record for each
  change.
- Label function-body SMT, independently verified callees, package wall, and
  whole-workspace/monolith wall separately. A call-chain cost must include its
  constituent obligations, with shared callees counted once. Sum all independent
  entries for a function when aggregating profiles. Parallel SMT times are not
  wall time, and a local rlimit reduction is not evidence of whole-build speedup.
- There is no automatic wall-time regression allowance. First adapt the proof
  and repeat the comparison. If a slowdown persists beyond observed variation,
  present the concrete simplification and measurements for a user decision.
  When measurements remain noisy, report that uncertainty rather than claiming
  the regression is resolved. Historical per-batch tolerances are not defaults.
- Preserve the permanent build architecture and do not hand off new warnings.
- Before handoff run `git diff --check` and a style audit only on files changed
  in this session. Check bare/empty asserts, `assert forall`, loose reveals,
  assumes, dead ghosts, duplicate reveals, new wrappers, and the readability of
  changed top-level specs (AGENTS.md, Audited code). Exclude pre-existing dirty
  files. Use the hand-edited `syscall_alloc_quota/` directory as a style
  reference, not as an immutable or excluded path.
- The shared style gate (`.codex/hooks/style_gate.py`, wired via `.codex/hooks.json`
  and `.claude/settings.json`) enforces a session-level two-pass reminder/gate for
  changed Rust files on hook-capable agents; agents without hooks run its `check`
  mode manually. It does not certify proof correctness.
