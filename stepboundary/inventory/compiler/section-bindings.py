#!/usr/bin/env python3
"""Replay the live retirement and window section cuts against a frozen audit."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from pathlib import Path

from verified_functions import verified_functions


def table(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def digest(path):
    with path.open("rb") as stream:
        return hashlib.sha256(stream.read()).hexdigest()


def key(defpath):
    return defpath.partition("::")[2]


def number(row):
    return int(re.search(r"\.rs:(\d+):", row["call_span"])[1])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("checkout", "compiler", "thir", "kernel", "output"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--kernel-source", required=True, help="source SHA declared by the kernel run")
    cli.add_argument("--theorem", type=Path, help="same-source standalone theorem profile")
    cli.add_argument("--theorem-source", help="source SHA declared by the theorem run")
    args = cli.parse_args()

    def check(condition, message):
        if not condition:
            cli.error(message)

    meta = json.loads((args.compiler / "metadata.json").read_text())
    revision = meta["feature_commit"]
    thir_hash = digest(args.thir)
    check(args.kernel_source == revision, "kernel and compiler SHA differ")
    check(thir_hash == meta["input_sha256"]["monolith_thir"], "THIR is not the compiler audit input")
    profile = json.loads(args.kernel.read_text())
    result = profile["verification-results"]
    check(result["is-verifying-entire-crate"] and not result["encountered-error"], "expected green whole-kernel profile")
    timings = {key(row["function"]): row["time-micros"] for row in verified_functions(profile)}
    contracts = {key(row["compiler_callee"]): row["declaration"]
                 for row in table(args.compiler / "production-contracts.tsv")
                 if (row["contract_scope"], row["named_postcondition"]) == ("full-K", "other_threads_holdings_kept")}
    typed = table(args.thir)

    def timing_key(callee):
        if callee.startswith(("kernel::implementation::locker_unlocker::", "pagetable_seq::pagetable_util_t::", "proc::process_util_t::")) and "::{impl#0}::" in callee:
            return "kernel::kernel_k_define_spec::KernelK::" + callee.rsplit("::", 1)[-1]
        return callee

    def body(name):
        records = [r for r in typed if r["caller_def_path"].endswith("::" + name)]
        spans = [r for r in records if r["event"] == "body"]
        check(len(spans) == 1, f"expected one typed body for {name}")
        span = spans[0]
        owner = key(span["caller_def_path"])
        check(timing_key(owner) in timings, f"missing nonzero verification result for {owner}")
        file, first, last = re.match(r"(.+\.rs):(\d+):\d+: (\d+):\d+", span["call_span"]).groups()
        src = subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{file}"], text=True)
        lines = [(i, s) for i, s in enumerate(src.splitlines(), 1) if int(first) <= i <= int(last)]
        return owner, file, lines, [r for r in records if r is not span]

    def site(lines, snippet):
        matches = [i for i, s in lines if snippet in s]
        check(len(matches) == 1, f"expected one occurrence of {snippet}")
        return matches[0]

    def direct(callee):
        check(callee in contracts and timing_key(callee) in timings, f"missing verified direct R for {callee}")
        return contracts[callee]

    rows = []
    for name in ("kill_reclaim_unlock_table", "kill_reclaim_zombify", "thread_exit_reclaim_release_tables",
                 "kill_container_pages_retire_and_unlock"):
        owner, file, lines, events = body(name)
        container = name.startswith("kill_container")
        boundary = site(lines, "krnl.kernel_step_boundary_thread_syscall_progress_changed(")
        checkpoint = site(lines, "assert(crate::kernel::other_threads_holdings_kept(")
        cuts = [i for i, src in lines if "krnl.kernel_step_boundary_" in src]
        check(checkpoint < boundary and len(cuts) == (2 if container else 1) and cuts[0] == boundary,
              f"unexpected boundaries in {name}")
        check(not any(number(r) >= cuts[-1] for r in events), f"typed action after final boundary in {name}")
        family = "container retirement" if container else "process/thread retirement"
        rows.append((family, owner, "drained to first boundary" if container else "entry to boundary",
                     f"{file}:{checkpoint}", f"{file}:{boundary}", "direct scoped R in verified actor body",
                     "original F across environment; " + ("resumes at retired" if container else "no subsequent K writes"),
                     "", "", timings[timing_key(owner)]))
        if not container:
            continue

        retired = site(lines, "let ghost retired = *krnl;")
        second = site(lines, "krnl.kernel_step_boundary_nonlock_fields_unchanged(")
        middle = [r for r in events if boundary < number(r) < second and "KernelK" in r["mutable_type"]]
        check(len(middle) == 1 and retired < number(middle[0])
              and middle[0]["callee_def_path_or_call_type"].endswith("::kill_container_pages_unlock"),
              "unexpected second-section K edge")
        unlock, unlock_file, unlock_lines, events = body("kill_container_pages_unlock")
        edges = [r for r in events if "KernelK" in r["mutable_type"]]
        callees = [key(r["callee_def_path_or_call_type"]) for r in edges]
        order = ("quota_1g quota_1g global_pool_1g global_pool_1g quota_2m quota_2m quota_4k quota_4k "
                 "global_pool_2m global_pool_2m global_pool_4k global_pool_4k cache_4k cache_2m").split()
        check([s.rsplit("::", 1)[-1] for s in callees] == ["wunlock_allocator_" + s for s in order],
              "unexpected allocator edge sequence")
        loop = site(unlock_lines, "while c < NUM_CPUS")
        decrease = site(unlock_lines, "decreases NUM_CPUS - c")
        actor = site(unlock_lines, "lctx.thread_id() == old(lctx).thread_id()")
        check(number(edges[11]) < loop < actor < decrease < number(edges[12]), "unexpected allocator loop structure")
        check(sum(".tracked_remove(" in s for _, s in unlock_lines) == 14
              and all("tracked mut" in s or ".tracked_remove(" in s for _, s in unlock_lines if "tracked" in s)
              and not any("kernel_step_boundary_" in s for _, s in unlock_lines)
              and all(r["mutable_type"] == "usize" for r in events if r["event"] == "assignment"),
              "unexpected mutation or environment in allocator release")
        rows.append((family, owner, "retired to second boundary", f"{file}:{retired}", f"{file}:{second}",
                     "external T induction over 12 + 2*NUM_CPUS checked edges",
                     f"same actor invariant {unlock_file}:{actor}; decreases {unlock_file}:{decrease}; "
                     "tracked permit consumption; original F across environment; no subsequent K writes",
                     " | ".join(f"{unlock_file}:{number(r)} {c}" for r, c in zip(edges, callees)),
                     " | ".join(sorted({direct(c) for c in callees})), ""))

    def reviewed(name, expected):
        owner, file, source, records = body(name)
        edges = [r for r in records if "mut " in r["mutable_type"] and "KernelK" in r["mutable_type"]]
        callees = [key(r["callee_def_path_or_call_type"]) for r in edges]
        check([c.rsplit("::", 1)[-1] for c in callees] == expected, f"unexpected mutable edges in {name}")
        return owner, file, source, edges, callees

    def add_cut(owner, file, description, start, end, edges, callees, detail, family="process retirement"):
        required = callees
        missing = sorted({c for c in required if c not in contracts or timing_key(c) not in timings})
        rows.append((family, owner, description, f"{file}:{start}", f"{file}:{end}",
                     "unclassified cut dependency" if missing else "external T induction over checked direct R edges",
                     "original environment F; " + detail
                     + ("; missing direct R: " + " | ".join(missing) if missing else ""),
                     " | ".join(f"{r['call_span'].split(':', 2)[0]}:{number(r)} {c}" for r, c in zip(edges, callees)),
                     " | ".join(sorted({contracts[c] for c in required if c in contracts and c not in missing})), ""))

    def check_external_t():
        check(args.theorem and args.theorem_source == revision, "expected same-source external T profile")
        theorem_result = json.loads(args.theorem.read_text())
        whole = theorem_result["verification-results"]
        check(whole["is-verifying-entire-crate"] and not whole["encountered-error"], "expected green theorem profile")
        t = "consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept"
        check(any(row["function"].endswith("::" + t) for row in verified_functions(theorem_result)),
              "missing nonzero verification of external T")

    owner, file, source, edges, callees = reviewed("kill_reclaim_flush", [
        "kill_reclaim_flush_cpu_tlb", "set_thread_syscall_progress",
    ])
    begin = site(source, "let ghost iter_k = *krnl;")
    cuts = ("krnl.kernel_step_boundary_nonlock_fields_unchanged(",
            "krnl.kernel_step_boundary_user_view_changed(")
    if callees[0] in contracts:
        for cut in cuts:
            add_cut(owner, file, "one CPU flush iteration", begin, site(source, cut), edges[:1], callees[:1],
                    "branch after the same direct flush producer; next iteration starts after environment")
    else:
        check_external_t()
        helper = "kill_reclaim_flush_cpu_tlb"
        _, inner_file, inner_source, inner_edges, inner_callees = reviewed(helper, [
            "wlock_pcid_needflush", "mark_pcid_needflush_and_load", "flush_local_pcid_and_clear",
            "flush_remote_pcid_and_clear", "wunlock_pcid_needflush", "replace_table_stale_cpus",
        ])
        _, _, _, inner_records = body(helper)
        check(not any("kernel_step_boundary_" in line or "tracked_remove(" in line or "tracked_insert(" in line
                      for _, line in inner_source), "unexpected modeled write or environment in flush helper")
        check(not any(row["event"] == "assignment" for row in inner_records),
              "unexpected direct assignment in flush helper")
        guards = [site(inner_source, text) for text in ("if flushed {", "if c == cpu_id {", "} else {")]
        check(number(inner_edges[1]) < guards[0] < guards[1] < number(inner_edges[2])
              < guards[2] < number(inner_edges[3]) < number(inner_edges[4]), "unexpected flush branches")
        def frozen_source(path):
            return subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{path}"], text=True)

        def normalized(text):
            return re.sub(r"\s+", "", text)

        lock_model = frozen_source("src/locks/local_context.rs")
        lock_posts = ("lock_ensures", None, None, None, "unlock_ensures", None)
        mutable_actor = {0, 1, 4}
        lines = dict(inner_source)
        for i, (edge, callee) in enumerate(zip(inner_edges, inner_callees)):
            declaration = direct(callee)
            path, _, start = declaration.rpartition(":")
            decl = frozen_source(path).splitlines()[int(start) - 1:]
            body_start = next((j for j, line in enumerate(decl) if line.strip() == "{"), 0)
            signature = normalized(" ".join(decl[:body_start]))
            needs_mut = i in mutable_actor
            actor_arg = "Tracked(&mut*lctx)" if needs_mut else "Tracked(&*lctx)"
            actor_param = "Tracked(lctx):Tracked<&mutLocalContext>" if needs_mut else "Tracked(lctx):Tracked<&LocalContext>"
            actor_r = "old(lctx).thread_id()" if needs_mut else "lctx.thread_id()"
            check(actor_arg in normalized(lines[number(edge)]) and actor_param in signature,
                  f"flush edge no longer uses the shared actor: {callee}")
            check(f",{actor_r})" in signature.split("ensures", 1)[-1],
                  f"flush edge contract no longer uses the original actor: {callee}")
            if fact := lock_posts[i]:
                start = lock_model.index(f"pub open spec fn {fact}(")
                end = lock_model.index("\n}", start)
                check(f"{fact}(old(lctx),final(lctx)," in signature
                      and "new.thread_id()==old.thread_id()" in normalized(lock_model[start:end]),
                      f"flush lock transition no longer preserves the actor: {callee}")
            elif needs_mut:
                check("final(lctx).thread_id()==old(lctx).thread_id()" in signature,
                      f"mark/load no longer preserves the actor: {callee}")
        mut_sites = {number(inner_edges[i]) for i in mutable_actor}
        check({n for n, line in inner_source if "&mut*lctx" in normalized(line)} == mut_sites
              and not any(re.search(r"\blctx\s*\.\s*\w+\s*\(", line) for _, line in inner_source),
              "unexpected context mutation in flush helper")
        check("Tracked(&mut*lctx)" in normalized(dict(source)[number(edges[0])]),
              "outer flush iteration no longer passes its own actor")
        selector = "if tlb_k.cpu_tlb.view() == iter_k.cpu_tlb.view()"
        ordinary = site(source, cuts[0])
        changed = site(source, cuts[1])
        check(ordinary == site(source, selector) and ordinary < changed
              and "else {" in dict(source)[changed], "unexpected flush environment selector")
        helper_source = frozen_source(inner_file)
        helper_start = helper_source.index(f"fn {helper}(")
        helper_body = helper_source.index(chr(10) + "{", helper_start)
        no_flush_post = "final(krnl).cpu_tlb.view()==ifflushed{old(krnl).cpu_tlb.view().insert((c,pcid),final(krnl).cpu_tlb.spec_index((c,pcid)))}else{old(krnl).cpu_tlb.view()}"
        check(no_flush_post in normalized(helper_source[helper_start:helper_body]),
              "flush helper no longer proves TLB equality when no flush occurs")
        for at, endpoint_guard in ((ordinary, "equal CPU TLB views"), (changed, "different CPU TLB views")):
            for branch, path in (("no flush", (0, 1, 4, 5)), ("local flush", (0, 1, 2, 4, 5)),
                                 ("remote flush", (0, 1, 3, 4, 5))):
                desc = f"one CPU flush iteration, {branch}"
                if branch == "no flush" and at == changed:
                    rows.append(("process retirement", owner, desc, f"{file}:{begin}", f"{file}:{at}",
                                 "excluded by checked helper postcondition",
                                 f"{endpoint_guard}; the no-flush helper post ensures equal CPU TLB views",
                                 "", f"{inner_file}:{helper_source.count(chr(10), 0, helper_start) + 1}", ""))
                    continue
                add_cut(owner, file, desc, begin, at,
                        [inner_edges[i] for i in path], [inner_callees[i] for i in path],
                        f"{endpoint_guard}; same actor through {inner_file}; next iteration starts after environment")
    add_cut(owner, file, "final progress", site(source, "let ghost flushed_k = *krnl;"),
            site(source, "krnl.kernel_step_boundary_thread_syscall_progress_changed("), edges[1:], callees[1:],
            "one progress setter after last iteration; no subsequent K writes")

    owner, file, source, edges, callees = reviewed("kill_retire_table_page_and_unlock", [
        "kill_retire_table_page_to_cache", "wunlock_allocator_cache_4k", "wunlock_page",
    ])
    add_cut(owner, file, "retire table page and release", source[0][0],
            site(source, "krnl.kernel_step_boundary_nonlock_fields_unchanged("), edges, callees,
            "to-cache producer covers ordinary L1, non-L1 and IOMMU endpoints; no subsequent K writes")

    owner, file, source, edges, callees = reviewed("drain_4k_cache_batch", [
        "wlock_page", "move_cache_page_to_pool", "wunlock_page",
    ])
    limit = site(source, "decreases ALLOCATOR_BATCH - moved")
    add_cut(owner, file, "one cache drain iteration", limit, site(source, "krnl.kernel_step_boundary_nonlock_fields_unchanged("),
            edges, callees, f"decreases at {file}:{limit}; only increments local moved after environment")

    owner, file, source, edges, callees = reviewed("kill_retire_lock_cache", [
        "wlock_allocator_cache_4k", "wlock_allocator_global_pool_4k", "drain_4k_cache_batch",
        "wunlock_allocator_global_pool_4k",
    ])
    pool_release = [i for i, s in source if "krnl.kernel_step_boundary_nonlock_fields_unchanged(" in s]
    check(len(pool_release) == 2 and number(edges[3]) < pool_release[0] < pool_release[1],
          "unexpected cache lock boundaries")
    site(source, "if old(steps).snapshot_k() == *old(krnl)")
    for callee in callees[:2]:
        direct(callee)
    add_cut(owner, file, "release pool after last drain boundary", number(edges[2]), pool_release[0],
            edges[3:], callees[3:], "cache and pool acquisitions compose into first nested drain cut; "
            "drain owns remaining per-iteration cuts; no subsequent K writes on this branch")
    add_cut(owner, file, "cache lock with no drain", source[0][0], pool_release[1], edges[:1], callees[:1],
            "environment only when entry matches snapshot; otherwise cache-lock R carries to caller")

    owner, file, source, edges, callees = reviewed("kill_retire_lock_table_page", ["wlock_page", "kill_retire_lock_cache"])
    add_cut(owner, file, "acquire page before nested cache lock", source[0][0],
            site(source, "krnl.kernel_step_boundary_nonlock_fields_unchanged("), edges[:1], callees[:1],
            "later K actions belong to the nested cache-lock branch and drain cuts")

    for caller in (False, True):
        for by_va in (False, True):
            prefix = "flush_caller_" if caller else "flush_"
            owner_name = prefix + "pagetable_tlb_" + ("va_range_" if by_va else "") + "on_cpu"
            kind = "va_range" if by_va else "pcid"
            middle = prefix + kind + "_and_drop_stale_cpu"
            lock = prefix + kind + "_on_cpu_with_needflush_lock"
            stale = "drop_stale_cpu_after_va_flush" if by_va else "drop_stale_cpu"
            owner, file, source, _, _ = reviewed(owner_name, [middle])
            _, _, mid_source, _, _ = reviewed(middle, [lock, stale])
            flush_name = "flush_local_va_range_and_clear" if by_va else "flush_local_pcid_and_clear"
            remote = "flush_remote_va_range_and_restore_needflush" if by_va else "flush_remote_pcid_and_clear"
            _, _, lock_source, lock_edges, lock_callees = reviewed(lock, [
                "wlock_pcid_needflush", "mark_pcid_needflush_and_load", flush_name, remote, "wunlock_pcid_needflush",
            ])
            stale_expected = ([] if by_va else ["replace_table_stale_cpus"]) + ["replace_window_stale_cpus"] * 2
            _, _, stale_source, stale_edges, stale_callees = reviewed(stale, stale_expected)
            check(not any("kernel_step_boundary_" in s or "tracked_remove(" in s or "tracked_insert(" in s
                          for nested in (mid_source, lock_source, stale_source) for _, s in nested),
                  f"unexpected nested environment or tracked map edit in {owner_name}")
            boundary = "kernel_step_boundary_cpu_tlb_va_flushed_cpu_set_rlocked" if by_va else (
                "kernel_step_boundary_cpu_tlb_updated_cpu_set_rlocked")
            add_cut(owner, file, "one CPU map TLB flush", source[0][0], site(source, f"krnl.{boundary}("),
                    lock_edges + stale_edges, lock_callees + stale_callees,
                    "nested needflush lock, selected local/remote branch and applicable stale-record writes; "
                    "same actor; no subsequent K writes", "CPU TLB")

    # The caller proves physical ownership from fresh page acquisitions. The
    # intermediate wrappers perform no typed KernelK write before detach.
    detach_name = "kill_container_retire_detach"
    guarded = [row for row in table(args.compiler / "production-contracts.tsv")
               if row["producer"] == detach_name and row["contract_scope"] == "full-K-guarded"
               and row["named_postcondition"] == "other_threads_holdings_kept"]
    check(len(guarded) == 1, "expected one guarded actual container detach")
    owner, file, _, _ = body(detach_name)
    check(key(guarded[0]["compiler_callee"]) == owner, "guarded declaration and typed body differ")
    check("owned_cpus" in guarded[0]["guard"] and "wlocked_by_thread" in guarded[0]["guard"],
          "container detach guard lost actual CPU and writer constraints")

    call_edges = []
    for caller, callee in (
        ("kill_container_retire", "kill_container_retire_commit_and_record"),
        ("kill_container_retire_commit_and_record", "kill_container_retire_commit"),
        ("kill_container_retire_commit", detach_name),
    ):
        _, caller_file, source, events = body(caller)
        cut = site(source, f"{callee}(krnl,")
        matching = [row for row in events if row["event"] == "call" and number(row) == cut
                    and key(row["callee_def_path_or_call_type"]).endswith("::" + callee)]
        check(len(matching) >= 1, f"missing typed edge to {callee}")
        earlier = source[0][0]
        if caller == "kill_container_retire":
            earlier = site(source, "assert(forall|p: PageIndex| #![trigger page_perms.dom().contains(p)]")
            checkpoint = f"{caller_file}:{earlier}"
            producer = site(source, "let Tracked(page_perms) = kill_container_retire_lock_object_pages(")
            check(producer < earlier < cut, "caller writer guard does not follow the actual locks")
            body("kill_container_retire_lock_object_pages")
            body("wlock_kill_retire_pages")
        check(not any(earlier <= number(row) < cut and ("mut " in row["mutable_type"] and "KernelK" in row["mutable_type"]
                      or row["event"] == "assignment" and row["argument_source"].startswith("krnl"))
                      for row in events), f"unexpected KernelK change between the guard and {callee}")
        call_edges.append(f"{caller_file}:{cut}")
    rows.append(("container retirement", owner, "before pool fill", checkpoint, call_edges[-1],
                 "guarded direct R with checked live caller writer premises",
                 "no owned CPUs; exact seven actor write locks from the actual lock instructions; "
                 "never extended to an unconditional intermediate state",
                 "; ".join(call_edges), guarded[0]["declaration"], timings[timing_key(owner)]))

    check_external_t()
    fill = "kill_container_retire_fill_pools"
    unlock = "kill_container_retire_unlock"
    commit, commit_file, commit_lines, commit_edges, commit_callees = reviewed(
        "kill_container_retire_commit", [detach_name, fill, unlock])
    edge = site(commit_lines, "assert(crate::kernel::other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id()))")
    guard = site(commit_lines, "reveal(kill_container_retire_held_locks);")
    check(number(commit_edges[0]) < edge < guard < number(commit_edges[1]) < number(commit_edges[2]),
          "detach guard is no longer discharged before the verified fill")
    check(not any("kernel_step_boundary_" in line for _, line in commit_lines),
          "unexpected environment cut inside retirement commit")
    fill_site = direct(commit_callees[1])
    rows.append(("container retirement", commit, "entry to pre-unlock", f"{commit_file}:{edge}",
                 f"{commit_file}:{number(commit_edges[2])}", "external T over adjacent verified producer edges",
                 "the seven physical page writers flow from the permit producer through detach; same actor; pre-unlock only",
                 " | ".join(f"{commit_file}:{number(row)} {callee}"
                            for row, callee in zip(commit_edges[:2], commit_callees[:2])),
                 " | ".join((guarded[0]["declaration"], fill_site)), timings[timing_key(commit)]))

    backup_reflection = False
    if args.theorem:
        theorem = json.loads(args.theorem.read_text())
        result = theorem["verification-results"]
        check(args.theorem_source == revision and result["is-verifying-entire-crate"] and not result["encountered-error"],
              "expected same-source whole theorem profile for window resize cuts")
        reflect_name = "veriflat_stepboundary::pagetable_backup_writeback::refresh_actor_pagetable_lower_backup_reflects_holdings"
        backup_reflection = any(row["function"] == reflect_name for row in verified_functions(theorem))

    for verb in ("lock", "unlock"):
        owner, file, lines, events = body(verb + "_pagetable_window")
        owner_site = direct(owner)
        borrow = site(lines, "self.pt_lower.borrow_mut().tracked_borrow_mut(root)")
        child = site(lines, f"higher.higher.{verb}_window(Tracked(lower)")
        backup = site(lines, "higher.lower_backup = Ghost(")
        call = [r for r in events if r["callee_def_path_or_call_type"].endswith(f"::{verb}_window")]
        writes = [r for r in events if r["event"] == "assignment"]
        check(len(call) == 1 and number(call[0]) == child and borrow < child < backup
              and len(writes) == 1 and number(writes[0]) == backup
              and any(child < i < backup and "if WRITE {" in s for i, s in lines), f"unexpected {verb} window edges")
        callee = key(call[0]["callee_def_path_or_call_type"])
        rows.append(("page-table window", owner, "shared read root", f"{file}:{borrow}", f"{file}:{child}",
                     "exact immediate child with R at verified owner",
                     "in-place lower borrow; no backup refresh; owner timing", callee, owner_site, timings[timing_key(owner)]))
        rows.append(("page-table window", owner, "exclusive write root", f"{file}:{borrow}", f"{file}:{backup}",
                     "composite direct R at verified owner",
                     "child followed by ghost lower_backup refresh; owner timing", callee, owner_site, timings[timing_key(owner)]))

        if backup_reflection:
            write_borrow = site(lines, "self.pt_mp.borrow_mut_typed(root, Ghost(lctx.pagetable_lock_map())")
            if_write = site([(number, line) for number, line in lines if child < number < backup], "if WRITE {")
            changed = [row for row in events if row["mutable_argument"] or row["event"] == "assignment"]
            mutable_calls = [row for row in changed if row["event"] == "call"]
            check(child < if_write < write_borrow < backup and len(changed) == 2 and len(mutable_calls) == 1
                  and number(mutable_calls[0]) == write_borrow
                  and mutable_calls[0]["callee_def_path_or_call_type"].endswith("::borrow_mut_typed"),
                  f"unexpected mutable edge between {verb} and the isolated write-root backup")
            check(sum(line.count("&mut *lctx") for _, line in lines) == 1,
                  f"unexpected actor context change outside the {verb} child")
            rows.append(("page-table window", owner, "exclusive write root raw child", f"{file}:{borrow}", f"{file}:{child}",
                         "raw R reflected over sole actor backup write",
                         f"typed borrow discharges permit; lower key remains present; {reflect_name}; raw invariant is separate",
                         callee, owner_site, timings[timing_key(owner)]))

    def bind_guarded_raw_remove(family, helper, proof_check, callers, following, guard_producer=None):
        owner, file, lines, events = body(helper)
        raw = [r for r in events if r["event"] == "call" and r["argument_source"].endswith("." + family)
               and r["callee_def_path_or_call_type"].endswith("::remove_with_perm")]
        check(len(raw) == 1, f"expected exact typed {family} removal in {helper}")
        raw = raw[0]
        end = site(lines, following)
        mutable = [r for r in events if r["mutable_type"] or r["event"] == "assignment"]
        if proof_check:
            checkpoint = site(lines, proof_check)
            check(number(raw) < checkpoint < end, f"expected proof at raw cut in {helper}")
            check([r for r in mutable if number(r) < end] == [raw], f"unexpected earlier mutation in {helper}")
        else:
            checkpoint = number(raw)
            check(mutable == [raw] and checkpoint < end, "unexpected K changes outside raw process remove")
        declaration = subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{file}"], text=True)
        declaration = declaration.split(f"fn {helper}(", 1)[1].split("\n{", 1)[0] if family == "ctn_mp" else (
            declaration.split(f"fn {helper}(", 1)[1].split("\n    {", 1)[0])
        check("==> crate::kernel::other_threads_holdings_kept(*old(krnl)," in declaration
              and "KernelK { ctn_mp: final(krnl).ctn_mp, ..*old(krnl) }" in declaration
              if family == "ctn_mp" else
              "==> other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id())" in declaration,
              f"{helper} lost the raw cut postcondition")
        callee = key(raw["callee_def_path_or_call_type"])
        actual_users = [r for r in typed if r["event"] == "call" and key(r["callee_def_path_or_call_type"]) == owner]
        check(sorted(r["caller_def_path"].rsplit("::", 1)[-1] for r in actual_users)
              == sorted(callers), f"unexpected typed callers of {helper}")
        for caller, (guard, owner_guard) in callers.items():
            _, caller_file, caller_lines, caller_events = body(caller)
            sites = [r for r in caller_events if r in actual_users]
            check(len(sites) == 1, f"expected one {helper} edge in {caller}")
            guard_file, guard_lines = caller_file, caller_lines
            if guard_producer:
                producer, guard_file, guard_lines, producer_events = body(guard_producer)
                producer_calls = [r for r in caller_events if r["event"] == "call"
                                  and key(r["callee_def_path_or_call_type"]) == producer]
                check(len(producer_calls) == 1 and number(producer_calls[0]) < number(sites[0]),
                      "guard producer must precede the raw retirement helper")
                check(not any(number(producer_calls[0]) < number(r) < number(sites[0])
                              and (r["mutable_type"] or r["event"] == "assignment") for r in caller_events),
                      "unexpected mutation between verified guard producer and raw removal")
                guard_declaration = subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{guard_file}"], text=True)
                guard_declaration = guard_declaration.split(f"fn {guard_producer}(", 1)[1].split("\n{", 1)[0]
                check("kill_container_raw_remove_guard(*final(krnl), ctn_ptr, lctx.thread_id())" in guard_declaration,
                      "missing exact raw removal guard on the live predecessor's final state")
                physical = [r for r in producer_events if r["event"] == "call" and r["argument_source"].removeprefix("&mut ") == "krnl.ctn_mp"
                            and r["mutable_type"]]
                check([key(r["callee_def_path_or_call_type"]).rsplit("::", 1)[-1] for r in physical]
                      == ["container_map_unlink_child", "borrow_mut_typed"]
                      and number(physical[-1]) <= site(guard_lines, "owner.owned_pages = Ghost("),
                      "live raw guard producer must perform the parent unlink and owner page transfer")
            guard_site = site(guard_lines, guard)
            owner_guard_site = site(guard_lines, owner_guard)
            if not guard_producer:
                check(guard_site < number(sites[0]) and owner_guard_site < number(sites[0]),
                      f"guard must precede actual call in {caller}")
            rows.append((family, owner, "guarded raw retirement map removal",
                         f"{file}:{checkpoint}", f"{file}:{number(raw)}",
                         "exact raw removal R with verified production guards",
                         f"verified source caller {caller_file}:{number(sites[0])}; dependency guard {guard_file}:{guard_site}; "
                         f"owner guard {guard_file}:{owner_guard_site}",
                         callee, "", timings[timing_key(owner)]))

    bind_guarded_raw_remove(
        "ctn_mp", "kill_container_retire_container_object",
        "assert(crate::kernel::other_threads_holdings_kept(pre, *krnl, actor)) by {",
        {"kill_container_retire_detach": (
            "prc_mp.spec_index(p).view_rodata().view().owning_container != ctn_ptr",
            "==> krnl.pg_arr.spec_index(p).view().wlocked_by_thread(actor)) by {",
        )},
        "let Tracked(flags_perm) = krnl.cpu_offline_mp.remove_with_perm(",
        guard_producer="kill_container_retire_unlink_and_transfer_pages",
    )

    bind_guarded_raw_remove(
        "prc_mp", "remove_process_and_reclaim_4k_page_perm", None,
        {caller: (
            "==> krnl.thrd_mp.spec_index(t).view().owning_proc != target)) by {",
            "assert(krnl.pt_mp.spec_index(table).wlocked_by_thread(actor)",
        ) for caller in ("kill_container_retire_root_unlink", "kill_retire_unlink_process")},
        "let ret = retype_process_rwlock_to_4k_page_perm(",
    )

    # Project the actual backing array from the checked publisher. The
    # existing single-page owner proves both R and inv on the exact same raw
    # cut, so each next raw page release again has an invariant K entry.
    check_external_t()
    fixture = "named_lock_primitives::release_page_cell_keeps_holdings"
    theorem_profile = json.loads(args.theorem.read_text())
    check(any(key(row["function"]) == fixture for row in verified_functions(theorem_profile)),
          "missing the actual raw page release fixture")
    single_owner, single_file, _, single_events = body("wunlock_page")
    single_raw = [r for r in single_events if r["mutable_type"] or r["event"] == "assignment"]
    check(len(single_raw) == 1 and single_raw[0]["argument_source"] == "self.pg_arr"
          and single_raw[0]["callee_def_path_or_call_type"].endswith("::wunlock"),
          "single-page owner must have exactly the matching raw mutation")
    single_site = direct(single_owner)
    single_source = subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{single_file}"], text=True)
    single_decl = single_source.split("fn wunlock_page(", 1)[1].split("\n    {", 1)[0]
    check("final(self).inv()" in single_decl and "typed_lock_maps_aligned(final(self), final(lctx))" in single_decl
          and "*final(self) == (KernelK { pg_arr: final(self).pg_arr, ..*old(self) })" in single_decl,
          "single-page owner must restore the invariant and align the same page-only projection")

    release, release_file, release_lines, release_events = body("release_backing_page_lock_group")
    raw_calls = [r for r in release_events if r["mutable_type"] or r["event"] == "assignment"]
    check(len(raw_calls) == 5 and all(r["event"] == "call" and r["argument_source"] == "pages"
          and r["callee_def_id"] == single_raw[0]["callee_def_id"] for r in raw_calls),
          "each of the five backing slots must call the same raw page release")
    release_source = subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{release_file}"], text=True)
    release_decl = release_source.split("fn release_backing_page_lock_group(", 1)[1].split("\n{", 1)[0]
    check("old(pages).typed_lock_map_aligned(old(lctx).page_lock_map(), old(lctx).thread_id())" in release_decl
          and "seq![indices.0, indices.1, indices.2, indices.3, indices.4].no_duplicates()" in release_decl,
          "ordered raw releases must retain each later slot's own typed page permit")

    group, group_file, group_lines, group_events = body("release_container_backing_page_locks")
    group_calls = [r for r in group_events if r["mutable_type"] or r["event"] == "assignment"]
    check(len(group_calls) == 2 and all(r["argument_source"] == "pages"
          and key(r["callee_def_path_or_call_type"]) == release for r in group_calls),
          "expected both checked release groups on the same backing array")
    for edge, indices in zip(group_calls, ("first", "second")):
        check(number(edge) == site(group_lines, f"release_backing_page_lock_group(pages, Tracked(&mut *lctx), {indices},"),
              f"expected the {indices} actual ordered group")
    check(sum(r["event"] == "call" and key(r["callee_def_path_or_call_type"]) == release for r in typed) == 2,
          "unexpected production caller of page release group")
    _, publish_file, publish_lines, publish_events = body("finish_staged_container_publish")
    publish_call = [r for r in publish_events if r["event"] == "call" and key(r["callee_def_path_or_call_type"]) == group]
    check(len(publish_call) == 1 and publish_call[0]["argument_source"] == "&mut krnl.pg_arr"
          and not any(number(r) < number(publish_call[0]) and (r["mutable_type"] or r["event"] == "assignment")
                      for r in publish_events)
          and sum(r["event"] == "call" and key(r["callee_def_path_or_call_type"]) == group for r in typed) == 1,
          "the only group route must begin at the invariant publisher input and borrow its backing pages")
    publish_source = subprocess.check_output(["git", "-C", args.checkout, "show", f"{revision}:{publish_file}"], text=True)
    publish_decl = publish_source.split("fn finish_staged_container_publish(", 1)[1].split("\n{", 1)[0]
    check("old(krnl).inv()" in publish_decl and "typed_lock_maps_aligned(old(krnl), old(lctx))" in publish_decl
          and "old(lctx).kernel_view_locking_state() is Release" in publish_decl,
          "staged publication must supply the invariant K and aligned release actor")
    check(not any("kernel_step_boundary_" in line for scoped in (release_lines, group_lines, publish_lines) for _, line in scoped),
          "unexpected environment cut during the backing page releases")

    for i, edge in enumerate(raw_calls):
        idx = f"indices.{i}"
        raw_line = site(release_lines, f"pages.wunlock({idx}, Tracked(&mut *lctx), Tracked(perm{i}), Ghost(KernelObjId::Page({idx})))")
        check(number(edge) == raw_line and f"index_valid(NUM_PAGES, {idx})" in release_decl
              and f"typed_lock_map_contains_mode(old(lctx).page_lock_map(), {idx}, TypedLockMode::Write)" in release_decl
              and f"perm{i}.state() is WriteLock" in release_decl
              and f"perm{i}.thread_id() == old(lctx).thread_id()" in release_decl
              and f"perm{i}.lock_id() == old(pages).spec_index({idx}).view().locking_thread()->Write_lock_id" in release_decl,
              f"backing page slot {i} no longer uses its actual matching actor token")
        checkpoint = site(release_lines, f"pages.spec_index({idx}).view().wlocked_by(&*lctx)")
        check(checkpoint < raw_line, f"physical ownership check must precede raw slot {i}")
        rows.append(("pg_arr", release, f"raw backing page release slot {i}",
                     f"{release_file}:{checkpoint}", f"{release_file}:{raw_line}",
                     "exact raw page release R via verified exclusive slot contract",
                     f"raw fixture {fixture}; sole projected K change; both checked group calls "
                     + ", ".join(f"{group_file}:{number(r)}" for r in group_calls)
                     + f"; invariant entry {publish_file}:{number(publish_call[0])}; R and K.inv established at each raw endpoint",
                     key(edge["callee_def_path_or_call_type"]), single_site, timings[timing_key(release)]))

    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "section-boundaries.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("family", "owner", "section", "checkpoint", "section_end", "evidence", "detail",
                         "typed_edges", "direct_contract_sites", "whole_owner_smt_us"))
        writer.writerows(rows)
    (args.output / "section-boundaries-metadata.json").write_text(json.dumps({
        "source_commit": revision, "rows": len(rows), "kernel_profile_sha256": digest(args.kernel),
        "kernel_source_attestation": "caller supplied", "monolith_thir_sha256": thir_hash,
        "changes_typed_coverage": False,
        "external_theorem_profile_sha256": digest(args.theorem) if args.theorem else None,
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
