# VeriFlat repository rules

This is the repository-level source of truth for coding agents, including
Codex, Claude, and Qoder. Live code wins over older notes. Preserve the user's
dirty worktree and unrelated edits.

Detailed workflow and model rules live in `.agents/skills/`. Durable design
orientation lives in `.ai-memory/` and is never a specification. Tool-specific
files such as `CLAUDE.md`, `.claude/`, and `.qoder/` are compatibility adapters;
they must point to these canonical sources instead of redefining their rules.
The `.codex/skills`, `.claude/skills`, and `.qoder/skills` directories are
symlinks to the canonical `.agents/skills/`.

## Terms used in these rules

- K and U: K is the concrete kernel state (`KernelK`) that exec code and its
  contracts describe; U is the user-visible model state (`KernelU`) that K
  projects to through `kernel_k_to_kernel_u`. "K-only" means no U state, U spec,
  or K-to-U projection appears.
- Framing spec, framing lemma: a named spec function or proof function whose
  content is that certain objects or fields are unchanged, or related old to
  new, across a transition. A `requires`/`ensures` clause inside a function's
  own contract is not a framing spec, even when it states what is preserved.
- EOF, EOL, S: EOF is the end-of-function proof structure in which one
  operation-state summary S (`<op>_eof_transition_framing`) records the
  operation's transition and separate closure functions derive the final
  invariants from S. EOL is the same structure for one loop body.
- Focused run: `./verify-workspace.sh --package <pkg> -- --verify-only-module
  <mod>` or `./verify-workspace.sh --package <pkg> -- --verify-function <fn>`.
  Heavy run: a whole-package run, a whole-workspace run, or the monolith
  (`./verify.sh`).

## Scope and semantics

- Read this file before editing.
- Roles. The main agent only plans, talks with the user, and audits. It
  delegates every code, proof, documentation, and verification task to
  subagents, reviews their diffs and run results itself, and keeps only
  read-only inspection for planning and auditing in its own thread. Whatever a
  subagent reports or asks reaches the user only after the main agent has
  checked it itself against the code, the diffs, and the run records: results,
  numbers, texts put up for approval, and questions for the user alike. The
  main agent does not relay a subagent's report or question unchecked, and it
  tells the user what it checked and what it did not. The independent review
  panel (see Audited code) is a set of separate top-level agents, possibly on
  other platforms, which the main agent coordinates; they are not its subagents.
- Approvals. Where this file asks for the user's approval, the main agent
  gives that approval itself when it has checked the item (the complete text,
  its use sites, and the measurements) and is certain that it is correct and
  conforms to this file. It asks the user only when it is not certain. A
  subagent does not approve its own work. The main agent lists what it
  approved, with the reason, in its report to the user. Every commit message
  records an approval line `Approval: panel=<panel>, owner=<owner>`. `<panel>`
  is `fable+qwen4max+deepseek` or `fable+qwen38max+deepseek` once all three
  seats have audited the change, and `pending` until then, except for
  `lead-docs` (below); seats are never filled in ahead of their audit. When a
  substitute fills a seat, because the seat's model is out of quota,
  unavailable, or the author of the change, that seat is written
  `<substitute>(for-<seat>)` in its usual place, as in
  `kimi(for-fable)+qwen38max+deepseek`. `<seat>` is `fable`, `qwen4max`,
  `qwen38max`, or `deepseek`. `<substitute>` is `kimi`, except that the `fable`
  seat takes `opus55` first and `kimi` only if `opus55` cannot serve; the
  substitute's company is neither the author's nor that of another seat. The
  report states why the seat was substituted and, for `kimi(for-fable)`, why
  `opus55` could not serve.
  `pending`, `none`, and `知会` (notified only) do not count as approved: after
  the audit, and before the commit merges into `main`, the
  line is changed to the spelling that matches the seats. A commit that
  changes only documentation, including `AGENTS.md`, files under
  `.agents/skills/`, and `TrustedBase.md`, needs only one seat, in a quick
  audit, and its approval line reads `panel=quick-<seat>`; a commit that
  changes `src/` or `boot/` still needs the three seats. A commit that changes
  only other documentation files, such as `README.md`, does not need even the
  one seat: the main agent approves it and writes
  `panel=lead-docs`, a value that is valid for such a commit only and is never
  combined with seats. An earlier panel spelling is valid only for commits made
  while it was the rule.
  `<owner>` is `yes` when the user approved the change, and `na` when neither
  this file nor the user asks for the user's approval. When that approval is
  needed and missing, `<owner>` is `pending` while the user has not been asked
  or has not answered, and `no` once the user has answered without approving;
  neither counts as approved. A note on the owner follows the value after a
  space, in parentheses: `owner=yes (<note>)`.
  A commit without a recorded approval is unapproved. Approval is tiered,
  and these tiers override the general self-approval above. A new framing spec
  or framing lemma, and a new proof lemma outside the four exempt kinds, are
  approved by the review panel before introduction (see Audited code); the
  main agent then decides and does not ask the user. A new invariant, a
  reusable cross-operation abstraction, or a change of model semantics is
  first reviewed by the panel and then still put to the user for final
  approval before introduction. A change to an established trusted or
  `external_body` contract, a new trusted construction path (`assume_new`, an
  axiom, or a permission), or a new trusted item always goes to the user
  personally; the main agent never proxy-approves it (see style-and-discipline.md
  and TrustedBase.md). Weakening one of the following is reviewed by the panel
  (see Audited code) and then goes to the user personally, and the main agent
  never proxy-approves it either: the contract of a system call or of any other
  verified function that unverified code calls (TrustedBase.md §6.1), by a
  stronger `requires` or a weaker `ensures`; a global invariant; or a top-level
  theorem, by a stronger hypothesis or a weaker conclusion. This holds whether
  the edit is in the clause itself or in a spec function that the clause names,
  directly or through other spec functions. An edit is a weakening unless the
  old `requires` or hypothesis implies the new one and, where the old one holds,
  the new `ensures`, global invariant, or conclusion implies the old one. No
  proof of this is needed for a rename, a change of layout, a clause added to an
  `ensures`, a global invariant, or a conclusion, or a clause deleted from a
  `requires` or a hypothesis. For every other edit, including one to a spec
  function that a clause names, the implication is proved with Verus; without
  that proof the edit counts as a weakening. The proof is temporary: its proof
  functions, and the copies of old definitions that they use, are not committed
  and need no approval of their own. It uses no `assume` or `admit` and adds no
  axiom or trusted item. The report gives the complete text of all of them and
  the number of the verification run, which is made on the final text of the
  edit. A stronger global invariant is not a weakening of the contracts that
  require it: it is a new invariant, under the tier above. Re-verification does
  not catch a weakening: it can pass after the guarantee is gone, and nothing
  checks the `requires` of a call from unverified code. An edit to a `requires`
  or `ensures` in the verified layer that falls in none of the tiers above is an
  ordinary one, here and in every other rule on ordinary contract edits, and
  remains main-agent self-approve: re-verification checks it against its
  verified callers.
  Push, persistent orchestration, additions to
  the spinoff_prover list, a persistent wall-time regression, and a termination
  model question always go to the user.
- Audited code. Audited code is what a person must read to trust the system,
  as the paper counts it: all spec code reachable from the system call
  specifications and from the global invariants, and the contracts and bodies
  of the trusted functions (trusted contracts, trusted code, the machine
  model); the statements and hypotheses of the top-level theorems count too.
  Changes to audited code are reviewed independently before the main agent
  decides on them. The panel runs in two modes: pre-introduction approval of a
  new framing spec or framing lemma or a new non-exempt proof lemma (and
  pre-review, still followed by user approval, of a new invariant, reusable
  abstraction, or model-semantics change), and a batch, integration, or handoff
  review of the accumulated audited-code changes. The review panel is three
  independent top-level agents, not subagents of the main agent, mapped to the
  user's designated audit seats (currently Fable 5.2 medium; Qwen4-Max, or
  Qwen3.8-Max when dispatched from 06:00 to 16:00 PT; and
  `deepseek-v4-pro-0813`), preferably spanning multiple companies. No reviewer
  may be the author of the change;
  if the author would occupy a seat, fill that seat with a same-tier model from
  another company. The main agent dispatches the panel across platforms, hands
  each reviewer the change and its code context, and checks all reports itself
  against the code before anything reaches the user. Each reviewer reads the
  change against the code, reports what is wrong, and proposes concrete
  modifications. Each reviewer also rates the readability of every top-level
  spec that the change adds or edits, and gives each problem a severity (see
  Audit trial), or states that the change touches none. Top-level specs are the
  `requires` and `ensures` of the system calls and of the kernel's top-level
  interfaces, the global kernel invariants, and the spec functions these name
  directly. The question is whether a person can tell what they guarantee
  without reading a proof: clear names, layers, and comments, no needless
  nesting or repetition, agreement with TrustedBase.md. A problem that the
  change causes is a finding on the change and counts toward its verdict, even
  when it shows in code outside the diff. Only a real defect that was there
  before the change and is unrelated to it is out of scope: the reviewer lists
  it separately, with its severity and marked out of scope, the main agent gives
  it its own ledger entry, and it does not affect the verdict on the change; if
  it is a soundness problem, the report also says so prominently in its first
  paragraph. Any other real defect is a finding on the change. Where code
  outside the change has no defect, reviewers only suggest improvements, of
  readability or of anything else. The main agent then decides under the
  Approvals rule, and records in its report which proposals it took and which it
  declined, with the reason.
- Audit trial (approved by the user on 2026-12-29, evaluated on 2027-01-13).
  The main agent keeps one findings ledger outside the repository and records
  every audit finding there: the seat that found it, its severity, the decision,
  the fix commit, and who re-checked the fix. BLOCK affects soundness or a
  trusted item; MAJOR breaks the text of a rule or needs the user's decision;
  MINOR does not hold up a merge. Before the audited change merges into `main`,
  every BLOCK and MAJOR finding is fixed and the fix is re-checked by someone
  other than its author, preferably the seat that found it, or the user approves
  an exception for that finding.
- Delegation. Delegate routine work within the authorized task automatically,
  without repeated permission. Run work on disjoint files or independent
  diagnoses concurrently within the runtime's available agent slots. Each
  subagent must obey this file and the routed skills: the machine-wide limit
  of two heavy verification jobs, no edits to files under verification, and
  the same approval, style, and reporting rules. Give each explicit, disjoint
  file ownership and require changed files plus verification run numbers in
  its final report. Task-local delegation and run coordination are already
  authorized. Anything that outlives the task needs explicit user permission:
  scheduled or recurring agents, hooks, settings, workflow scripts, and other
  persistent orchestration.
- Model policy. Select models by capability tier, mapped to what each platform
  can actually run. Use the strongest reasoning model for genuinely difficult
  proof, invariant, trigger, or semantic problems and for model design; a strong
  model for routine implementation; and a lighter model only for straightforward,
  bounded auxiliary tasks, never primary kernel proof or model design. Start at
  the model's default reasoning effort and raise it as needed. Per-platform
  mapping follows the user's latest routing instruction and actual model
  availability: Codex CLI currently exposes `gpt-6-luna` and `gpt-5.6-luna`
  (`gpt-6-astra` and `gpt-6.1-sol` are unavailable); Claude code subagents use
  Opus 5.6 xhigh and review seats use the user's designated audit panel
  (currently Fable 5.2 medium + Qwen4-Max, or Qwen3.8-Max from 06:00 to 16:00
  PT, + `deepseek-v4-pro-0813`), unless the user requests otherwise; Qoder
  and Bailian use the best model available (Bailian only its strongest). Never
  hardcode a model name the platform cannot run; the user's selection and runtime
  limits take precedence.
- Review model policy. The three audited-code review seats use the user's
  designated audit panel (currently Fable 5.2 medium; Qwen4-Max, or Qwen3.8-Max
  from 06:00 to 16:00 PT; and `deepseek-v4-pro-0813`), spanning multiple
  companies, mapped to whatever each
  platform can actually run. The author's
  model never fills a review seat; a seat the author would occupy is filled by
  a same-tier model from another company. This policy selects reviewers only,
  not the running main agent.
- On every platform, actual model availability, the user's selection, and
  runtime limits take precedence: never silently substitute an unavailable
  model or claim one was used. These policies select subagents and reviewers,
  not the model of the running main agent.
- Quota. Before dispatching a batch, read the current usage of every account the
  platform offers. The cutoffs hold for the accounts that the dispatch template
  designates for them: such an account at or above 80% of its five-hour window
  or 90% of a weekly limit gets no new dispatch. Of the designated accounts
  below both cutoffs, use the one with the lower five-hour use; when these
  differ by at most five percentage points, the one with the lower seven-day
  use, and when that is equal too, either one. A platform that the user's
  routing says to use until its quota runs out has no cutoff: use it until it
  reports that the quota is exhausted. When no designated account has room, or
  such a platform has run out, follow the reroute or the seat fallback order
  that the user's routing sets for that case and say so in the report; where it
  sets none, wait for the reset or ask the user. Never switch to another model
  or platform silently. Prepaid and metered platforms run only the seats that
  the user's routing assigns to them. Account names, plans, and prices stay in
  the dispatch template outside the repository.
- Coordination. Brief subagents once with complete scope and file paths instead
  of pasted code. Subagents resolve routine issues themselves and report only
  necessary issues and final delivery: changed files, concise results, and
  verification run numbers. Each subagent owns its verification runs and uses
  the runtime's native asynchronous waits or completion notifications, or waits
  on its own background jobs with bounded waits that preserve runtime
  responsiveness. While a subagent is running, the main agent does not duplicate
  its investigation or reasoning, incrementally inspect its task files, diffs,
  logs, or transcript, or poll for routine status. It intervenes only for
  substantive blockers, semantic or authorization questions, or necessary
  cross-task coordination. After delivery the main agent performs one
  consolidated audit of the diffs, verification results, and soundness together;
  targeted rereads follow actual findings or new changes. Avoid repeated full
  diff or log reads and user updates with no new information; satisfy
  platform-required status updates briefly from already known status.
- Run scopes. A subagent verifies only its own scope with focused runs, each
  under `systemd-run --user --scope -p MemoryMax=30G`. Focused runs are light.
  Focused runs on different packages run concurrently within available agent
  slots; focused runs on the same package serialize through the script's
  per-package lock, so two subagents given the same package wait on each other.
  Heavy runs count toward the machine-wide limit of two heavy verification jobs
  at a time. The main agent assigns them to one integration subagent, which
  runs them once per integration or handoff after every focused run is green.
  The whole-tree check of an integration or handoff is the full monolith
  (`./verify.sh`) only, not the whole split workspace as well; on `proofs` the
  theorem crates run too (`./verify-theorems.sh --fresh`). Whole-package runs
  remain a development tool.
- Git. The repository has three integration branches (`main`, `proofs`, `bench`)
  plus many short-lived task and experimental branches. `main` holds the kernel
  (`src/`, `crates/`), what it needs to boot (`boot/` loader, kernel glue,
  serial driver, `vsys`), and the small `boot/dom0` (hello world plus one short
  self-test per syscall). `proofs` is `main` plus `noninterference/`,
  `liveness/`, and `deadlockfree/`, and the step-bound clauses in `src/`: the
  count and bound specs of `kill_process`, `thread_exit`, and `kill_container`,
  the upper bounds on trace length in the syscall trace specs, the matching
  clauses of exec contracts and loop invariants, and their fold lemmas. These
  clauses are ghost-only: `main` carries none of them, both branches have the
  same exec code, and `compare-kernel-exec.sh` on `proofs` checks that by
  comparing the kernel's executable sections. `bench` is `main` plus the
  benchmark dom0 (`boot/dom0-bench`), the device drivers (`boot/ice`,
  `boot/ice-linux`), and `boot/bench/`. Kernel work happens on `main`. After an
  integration or handoff on `main`, merge `main` into `proofs` and `bench`,
  never the reverse, and run each branch's own checks there. On `proofs` those
  checks include its own kernel verification and the binary comparison, and a
  step-bound proof that a merge breaks is repaired on `proofs`. Work that
  touches only a branch's own
  directories is committed on that branch. Do not open other long-lived
  integration branches; short-lived task branches are normal. Commit locally
  and report; the user decides when to push. Commit messages carry no AI
  attribution lines (no `Co-Authored-By` or `Generated with` trailers).
- Worktrees. Each agent works in its own dedicated worktree and never edits
  another agent's worktree; the main agent coordinates cross-worktree work and
  freezes shared signatures before parallel launches. Give new worktrees a
  consistent, agent- or task-named location; existing worktrees stay where they
  are. A worktree's dirty edits belong to its agent and are preserved.
- Completion. When a task is complete, notify the user through the platform's
  notification or question mechanism so they get a phone notification (Claude:
  end the turn with a short `AskUserQuestion` "done, anything next?"; other
  platforms: their equivalent).
- Do not reset, overwrite, restage, or clean unrelated changes. Before launching
  subagents in parallel, freeze the signatures and contracts of every item they
  share; a subagent does not change an item that another running subagent
  depends on.
- A question gets a read-only diagnosis and a report, not a fix. Implementation
  starts only when the user asks for it. If a proof exposes an unclear
  invariant or a mismatch between the model and the code, report it before
  changing the model. Do not invent preconditions, runtime checks,
  representations, or framing bridges to make a proof pass.
- A contract may state directly, as an `ensures` clause, a narrow guarantee the
  operation already provides. A `requires` stays limited to what safety, the
  modeled semantics, or a direct callee's precondition needs.
- Do not introduce `exists` or `choose` in kernel specs, contracts, or proofs
  (the code under `src/` and `boot/`). Pass concrete arguments and results,
  and repair producer contracts or triggers instead of selecting hidden
  witnesses or counterexamples. The theorem crates may use `exists` and
  `choose` in any form; every other approval requirement still applies to
  them (owner decision, 2027-01-01 03:25 PT).
- State ownership and reference invariants in both directions. For every
  relation between a user (an object, a page table, a CPU or IOMMU cache, an
  allocator) and a resource it uses (a page, a DID, a PCID), state both
  "x uses y ==> y records that x uses it" and "y records that x uses it ==>
  x uses y", so that memory safety reads as "x uses y <==> y is used by x"
  rather than "x uses y ==> no one else uses y". Write either one `<==>` or a
  pair of specs named for their direction, such as
  `process_pages_process2page_wf` and `process_pages_page2process_wf`; when one
  direction lives in a shared spec (as `page_object_owner_wf` does for the
  `pages_*_spec` objects), the other spec's comment names it.
- Do not write invariants keyed on a thread's `SyscallProgress`: no
  `KernelK::inv`, U-level invariant, or `*_wf` clause of the form
  `thread.syscall_progress is X ==> <facts about other objects>`. State of a
  multi-step syscall that must survive a step boundary belongs in the affected
  object's own (ghost) state, such as a container ghost kill flag, with the
  invariant stated on that object. `SyscallProgress` may still appear in step
  specs, trace lemmas, and exec contracts.
  Temporary exception: `thread_ipc_transit_wf`
  (`src/kernel/process_management/thread_map_wf.rs`) still states facts about
  the partner thread's `syscall_progress` for a thread in `IPC_TRANSIT`. It is
  a known violation of this rule, kept for now and to be fixed later (owner
  decision, 2027-01-01 03:32 PT). No other invariant may cite it as precedent.
- Runtime performance comes first: a syscall's exec code is designed for
  speed and is never reordered or extended for the sake of the U model. Given
  that exec code, choose U step boundaries as coarse as possible: lock,
  unlock, and ghost-only changes fold into the adjacent recorded step; a
  `u_eq`/`rebase_snapshot_k_if_unchanged` point that stops holding is deleted
  so its stretch merges into the next recorded step, not turned into a new
  step; add a step only when a recorded boundary sits in between and cannot
  move without changing exec code.
- After changing a contract, simplify its callers' old proofs and verify which
  facts are still necessary. Use the typed lock maps directly for lock
  membership and scope; keep the approved predicates and relations listed in
  the kernel-model skill's `lock-model.md`.
- Style. All Verus spec, proof, contract, and exec edits use the dense
  canonical style of the proof skill, repository-wide, with the hand-edited
  `src/kernel/implementation/syscall_alloc_quota/` as the reference. Minimize
  vertical space and keep one logical contract clause per line. A short scoped
  proof with no local `let` binding stays on one line. A block with local `let`
  bindings is never compressed to one line: its opening brace, each `let`
  statement, each `&&&`/`|||` clause, and its closing brace go on separate
  lines. Pack function parameters, call arguments, tuple elements, and
  collection-literal elements into compact readable groups instead of one item
  per line, and wrap long groups across a few balanced lines rather than one
  enormous line. Do not staircase one accessor chain, comparison, implication,
  or other logical expression across lines; wrap only at real semantic
  boundaries. Remove diagnostic or commented-out proof blocks before handoff. A
  green proof is not style-complete until this cleanup and the changed-file
  style audit are done.
- Style gate. Codex and Claude enforce the changed-file style pass through the
  shared `.codex/hooks/style_gate.py` SessionStart/Stop hooks. An agent without
  those hooks (Qoder, Bailian) runs `python3 .codex/hooks/style_gate.py check`
  before finishing to list its session-changed `src/**/*.rs` files, then does
  the same final style pass over them and finishes without further edits once
  clean.
- When an invariant does not close automatically, inspect producer triggers and
  quantified fact shape before adding assertions or reveals.
- Trigger tuning is judged on the whole chain, never on one site. A trigger
  change at one quantifier moves work to the quantifiers that feed it and that
  consume it, so one changed site often shows no gain, or a loss, by itself. Do
  not revert a trigger change because its first site shows no gain: carry it
  through every member of the chain (the invariant or spec quantifier, its
  twins of the same family, its `*_wf_at` point lemmas, and the quantified
  `requires`, `ensures`, and loop invariants of its producers and consumers),
  repair the consumers, and only then measure the finished chain against the
  base. Keep or revert the chain as a whole, and report its members with the
  numbers before and after. A result from a partly tuned chain is not evidence
  that a trigger change "does not help" and is not recorded as such. This rule
  says how a trial is carried out and measured; which trigger changes may be
  committed, and which need the user's approval, is unchanged.
- When deletion-tested closure of one `*_wf` requires other `*_wf` predicates,
  record those confirmed proof dependencies in a concise comment immediately
  before the dependent predicate's definition. Do not document guesses,
  temporary diagnostic reveals, or generic lemmas as invariant dependencies.
- Survey several independent invariant leaves per focused run instead of running
  a per-leaf naked/reveal cycle. A normal survey uses at most two runs
  regardless of the number of candidates: first batch every candidate as a
  separate naked assertion; if that batch is not fully green, rerun the same
  candidates together with each proof body containing only
  `reveal(the_target_predicate)`. Do not run one naked check and one self-reveal
  check per leaf. Candidates with known child-invariant, lemma, or `recommends`
  dependencies do not belong in these batches. A `closed` predicate cannot be
  revealed and stays as a naked assertion if the naked batch proves it. If the
  self-reveal batch fails, reaches rlimit, or shows abnormal SMT time, bisect
  immediately and resume one-leaf trigger/recommendation diagnosis; do not add
  dependency reveals to make a mixed batch pass.
- Before introducing a new framing spec or framing lemma, obtain review-panel
  approval for that specific abstraction (the panel pre-approves; the user is
  not asked). Show its proposed name, complete
  definition or lemma statement, objects and fields preserved, intended use
  sites, and why direct proof or existing relations are insufficient. Reuse,
  performance, and ordinary proof isolation do not waive approval. Names must
  identify what is preserved. Permission to retain an existing spec or lemma
  does not authorize a new one. The only exception is the EOF/EOL structure
  described below.
- Ordinary edits to a function's `requires` and `ensures` do not require
  separate approval, including clauses that state which fields or lock-map
  entries are preserved. Do not classify a normal contract edit as a new
  framing spec merely because it relates old and new states. This does not
  authorize introducing a new framing helper or abstraction.
- Full EOF. One complete operation-state summary S records every mutation and
  preservation fact needed after the operation. The main exec equation
  establishes S but closes no final post-state invariant, invariant group, or
  `*_wf` leaf; intermediate facts needed to execute a later mutation and the
  final lock-map alignment stay in the exec equation. Independently verified EOF
  closure functions outside the exec equation derive all final invariant closure
  from the entry invariants, S, and only the narrow representation facts that
  executed callees already guarantee. Moving or merging inline invariant
  assertions, or summarizing only the fields one invariant needs, is not EOF.
  Introducing this boundary for a long equation, adding its closure functions,
  and reshaping S (adding, removing, strengthening, weakening, or reorganizing
  clauses) need no user approval, as long as S stays a complete
  transition/framing summary, holds no final invariant or `*_wf` closure and no
  operation precondition (those stay in the exec `requires`), and changes no
  model semantics. Container representation facts that an executed callee's
  `ensures` already guarantees (such as an array's storage well-formedness and
  length, or `perms_wf`) and the changed object's own lock invariant are not
  final invariants in this sense: the ban means that the exec equation does not
  close the operation's final invariants or `*_wf` leaves, which the independent
  closures close. This exception never covers a reusable or cross-operation
  framing abstraction. EOL applies the same structure and rules to a loop whose
  equation exceeds 5 seconds of SMT time under `--time-expanded`; the proof
  skill's `slow-equation.md` has the details. A loop below that threshold may
  also be split into EOL closures when the split repairs a proof that fails in
  shuffled orders. Names: S is `<op>_eof_transition_framing`; EOF-only helper
  framing is `<op>_eof_<what>`. A small closure that requires only S and states
  one flat "field unchanged" fact, used only inside EOF closures, counts as an
  EOF closure. S lives in the operation's `*_eof*.rs` or `*_spec.rs`, never in
  the exec file.
  Non-EOF framing names state what is preserved (`held_*_unchanged`,
  `kernel_*_nonlock_fields_unchanged`); rename names that do not
  (`*_framed_fields_equal`, `*_kernel_state_framing`).
- Every new proof lemma requires review-panel approval before introduction
  (the panel pre-approves; the user is not asked) except these four kinds:
  an EOF/EOL closure function; a `*_wf_at` point lemma, which may instantiate
  several predicates at one index; a fold-related lemma; and a K-to-U lemma in
  one of two layers, either a generic K-to-U fact in the step-wrapper layer
  (`src/kernel/kernel_step_wrappers.rs`, `src/kernel/kernel_step_wrappers/`) or
  an operation-local bridging lemma in the operation's `*_trace.rs`
  (`<op>_<step>_pre_from_k`, `<op>_<step>_pre_from_u`, `<op>_<step>_from_u`, `<op>_result_from_k`, trace
  composition) whose requires are K facts or wrapper ensures verbatim, whose
  ensures are existing U specs of that operation, and which introduces no new
  spec; such a `*_trace.rs` lemma may call `*_wf_at` invariant point lemmas.
  Only the wrapper layer reveals the K-to-U projection or a generic U
  relation (`kernel_u_*`); an operation's `*_trace.rs` reveals only that
  operation's own step, step_pre, trace, and result specs and otherwise
  composes wrapper conclusions. Any other proof function needs approval,
  including one placed in the wrapper layer and one with an empty body. List
  every added lemma in the report. New framing specs or framing lemmas are
  approved by the panel before introduction. Reusable cross-operation
  abstractions, new invariants, and any change of model semantics are first
  reviewed by the panel and then require the user's final approval before
  introduction. Every new lemma name states what
  implies what, `<premise>_implies_<conclusion>` (or
  `<producer>_implies_<fact>` for point/frame facts); names like `lemma_*`,
  `*_helper`, or `*_successor` without the conclusion are not accepted.
- Exec equations, including the `locker_unlocker/` primitives, and their own
  contracts are K-only transition proofs: they hold K facts, establish S and
  lock-map alignment, prove callee preconditions, and call the step-boundary
  wrappers, the wrapper layer's K-to-U step lemmas, and the operation's trace
  lemmas. They never `reveal` a `*_wf`/`*_inv` and never reason about U. A
  point fact comes from a `*_wf_at` lemma (the body instantiated at one index
  only, never a map-level or quantified fact) or from a callee's ensures. Only
  the wrapper layer reveals the K-to-U projection or a generic U relation
  (`kernel_u_*`); a `*_trace.rs` reveals only its operation's own step,
  step_pre, trace, and result specs and otherwise composes wrapper conclusions.
  The full rule is in the proof skill's `style-and-discipline.md`.
- Delete dead private helpers after checking callers. Not dead: public
  syscalls, intended public primitives, and proof functions that are theorems
  by nature (environment-event K-to-U lemmas, noninterference lemmas), which
  have no in-tree callers.
- Speed matters. Outside the final cleanup/optimization stage (deletion tests,
  style pass, performance A/B), do not run verification repeatedly: accumulate
  a large batch of related edits before each run, fix every reported error
  together before the next run, and verify the smallest package set covering
  the batch. Never rerun a green verification to measure time: continue and
  judge cost from the rlimit that run already reported. Wall-time measurement
  and interleaved A/B comparisons happen once, for the final report.
- No wall-time regression is accepted by default, and no fixed tolerance
  exists. Follow the build skill's measurement rules and bring a slowdown that
  persists beyond observed variation to the user with the concrete
  simplification and measurements.
- `#[verifier::spinoff_prover]` is allowed only for scheduling, only on a
  function that is alone in its module and ends a full run, and only on the
  functions listed here by name: `syscall_merge_2m`, `syscall_kill_container`,
  `syscall_iommu_unmap_4k`, `syscall_split_2m`. Any addition to the list needs
  the owner. It is never used to isolate a proof, and never to paper over a
  flaky or unstable proof (one that fails although every sub-assertion passes,
  or that flips between the split workspace and the monolith): find the cause
  — trigger shape, quantified context, missing direct fact — and fix the proof
  itself. Older uses elsewhere in the tree predate this list and are no
  precedent.
- Every exec loop and every recursive exec function must carry a
  `decreases` clause. `#[verifier::exec_allows_no_decreases_clause]` and
  loops without `decreases` are forbidden outside code explicitly marked as
  TCB. Exec recursion is allowed only when its depth has a physical upper
  bound (container tree depth, page-table levels); a measure that is an
  unbounded ghost quantity (a ghost `nat` such as a call-chain depth) must
  drive a loop, never recursion, to protect the kernel stack. A loop whose
  termination depends on another agent's progress is a model question:
  report it to the user instead of adding the attribute.
- A structurally large verification equation may use a higher rlimit; high
  rlimit alone is not a proof defect. Measure the uncapped equation and use the
  smallest practical ceiling. Any single equation exceeding 10 seconds of SMT
  time under `--time-expanded` is abnormal and must be simplified, context-
  isolated, or split before handoff; raising rlimit does not waive this rule.
- Ad-hoc tooling must never block the session. Run every temporary script and
  bulk text rewrite under `timeout`, test it on the largest target file before a
  batch run, avoid backtracking-prone regexes over whole files, start long
  verification runs in the background and follow them through the runtime's
  completion notification or short bounded log polls, and kill and delete any
  temporary script or stray process before continuing.
- Report verification and proof-performance results in the conversation. Do
  not retain verification reports, handoff records, run logs, profiles, or
  benchmark source snapshots. Temporary measurement files must be removed
  before handoff; the shared verification run counter may remain.

## Required repository skills

The detailed rules live in repository-owned skills so unrelated turns do not
load them. Use every matching skill before acting, and read only the references
that its `SKILL.md` routes to for the current task.

- Use `$veriflat-kernel-model` for locks, `LocalContext`, kernel transitions,
  `mmap_4k` and the other memory syscalls, IPC, and the current syscall model.
- Use `$veriflat-proof` for Verus spec/proof/exec edits or reviews, proof
  debugging, invariant closure, trigger work, or proof-performance changes.
- Use `$veriflat-build` for crate/module/API boundaries, Cargo-Verus workspace
  changes, verification runs, measurements, and final handoff.

The canonical skill sources are under `.agents/skills/` (the `.codex/skills`,
`.claude/skills`, and `.qoder/skills` directories symlink to it). If an agent
has not discovered a skill yet, open its `SKILL.md` there directly and follow
the same routing.

## Durable project memory

Read `.ai-memory/MEMORY.md` only when the task touches one of its routed design
topics. Re-check every note against live code and the matching repository skill.
Do not put proof workflow, verification procedure, session state, measurements,
or completed handoff history in project memory.
