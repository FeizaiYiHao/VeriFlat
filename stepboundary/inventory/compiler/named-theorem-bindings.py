#!/usr/bin/env python3
"""Join verified theorem fixtures to rustc-resolved raw calls and production contracts."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from verified_functions import verified_functions

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import Source


def rows(path):
    with path.open(newline="", encoding="utf-8") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def defpath(value):
    key = re.sub(r"^([A-Za-z_]+)\[[0-9a-f]+\]", r"\1", value)
    return key.replace("veriflat_monolith::", "veriflat_kernel_core::", 1) if key.startswith("veriflat_monolith::") else key


def span(value, root):
    file, line, col = value.split(": ", 1)[0].rsplit(":", 2)
    path = Path(file)
    if not path.is_absolute():
        path = root / path
    return path.resolve(), int(line), int(col)


def mode(operation):
    if operation in {"rlock", "rlock_unless_killed", "runlock"}:
        return "read"
    if operation == "downgrade":
        return "write-to-read"
    if operation == "set_ghost":
        return "write-held ghost"
    if operation == "borrow_mut_typed":
        return "write-held mutable borrow"
    if operation in {"insert_with_perm", "remove_with_perm"}:
        return "actor-owned map membership"
    if operation in {"retype_4k_and_insert", "retype_2m_and_insert",
                     "retype_thread_region_and_insert", "retype_page_to_process_and_insert"}:
        return "actor-owned retype publication"
    if operation in {"push_cache_page_typed", "pop_cache_page_typed", "push_global_pool_page_typed", "pop_global_pool_page_typed"}:
        return "write-held allocator list payload"
    if operation in {"block_current", "switch_to_thread", "switch_to_thread_same_process",
                     "ipi_remote_running_to_idle"}:
        return "typed CPU transition"
    if operation in {"wlock_own_cpu_enter_step", "exit_step_wunlock_own_cpu"}:
        return "actor CPU step and write lock"
    if operation == "store":
        return "actor CR3/PCID store"
    if operation.startswith("flush_") or operation.startswith("invalidate_"):
        return "TLB invalidation"
    if operation in {"merge_2m_sort_source", "merge_2m_remove_source"}:
        return "write-held allocator merge source"
    if operation == "container_map_remove_owned_pages":
        return "actor-owned container creation writeback"
    if operation == "thread_map_consume_new_container_staging":
        return "actor-owned thread staging writeback"
    if operation == "set_flag":
        return "write-held CPU offline flag update"
    if operation.startswith(("page_array_move_free_4k_", "page_array_retype_owned_")):
        return "write-held page transition"
    if operation == "take":
        return "write-held take"
    if operation == "drop":
        return "drop"
    if operation == "mark_kill" or "mark_kill" in operation:
        return "kill-mark"
    if operation == "unkill":
        return "write-held CPU kill mark clear"
    if "wlock" in operation or "wunlock" in operation:
        return "write"
    return ""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("verified_json", type=Path)
    parser.add_argument("fixture_thir_tsv", type=Path)
    parser.add_argument("production_thir_tsv", type=Path)
    parser.add_argument("lexical_leaves_tsv", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    repo = args.checkout.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    verification = json.loads(args.verified_json.read_text())
    if verification["verification-results"]["errors"]:
        parser.error("proof verification contains errors")
    verified = {item["function"] for item in verified_functions(verification)}
    source_cache = {}

    def source(path):
        if path not in source_cache:
            source_cache[path] = Source(path)
        return source_cache[path]

    raw = defaultdict(list)
    production_sites = defaultdict(set)
    generic_callers = defaultdict(set)
    generic_raw_calls = defaultdict(set)
    for row in rows(args.production_thir_tsv):
        caller = defpath(row["caller_def_path"])
        site, line, _ = span(row["call_span"], repo)
        if not site.is_relative_to(repo) or not site.is_file():
            continue
        if row["event"] == "body" and caller.startswith("veriflat_kernel_core::"):
            op = caller.rsplit("::", 1)[-1]
            for fn in source(site).functions:
                lower = int(fn.location().rsplit(":", 1)[1])
                upper = int(fn.file.location(fn.end).rsplit(":", 1)[1])
                if fn.name == op and lower <= line <= upper:
                    raw[caller].append(fn)
        elif row["event"] == "call" and row["mutable_argument"] == "0":
            receiver = re.fullmatch(r"(?:self|krnl)\.(\w+)(?:\[[^]]+\])?", row["argument_source"].removeprefix("&mut "))
            family = receiver[1] if receiver else None
            bare_receivers = {
                ("process_subsystem_mutation_container.rs", "ctn_mp"): "ctn_mp",
                ("pagetable_concurrent_util_t.rs", "pt_mp"): "pt_mp",
                ("subsystem_mutation_iommu_table.rs", "iommu_table_map"): "it_mp",
                ("thread_util_t.rs", "thrd_mp"): "thrd_mp",
                ("thread_util_t.rs", "prc_mp"): "prc_mp",
                ("process_subsystem_mutation.rs", "cpu_set_mp"): "cpu_set_mp",
                ("process_subsystem_mutation.rs", "pcid_allc_mp"): "pcid_allc_mp",
                ("process_subsystem_mutation.rs", "ep_mp"): "ep_mp",
                ("process_subsystem_mutation.rs", "sched_mp"): "sched_mp",
                ("cpu_def.rs", "hw_cr3_pcid[cpu_id]"): "cpu_hw_cr3_pcid",
                **{("init.rs", family): family for family in (
                    "sched_mp", "allc_4k_mp", "allc_2m_mp", "allc_1g_mp", "cpu_offline_mp",
                )},
            }
            if family is None:
                family = bare_receivers.get((site.name, row["argument_source"]))
            if family is None and site.name == "publish_objects.rs" and row["argument_source"] in {"&mut containers", "containers"} and row["callee_def_path_or_call_type"].endswith("::container_map_remove_owned_pages"):
                family = "ctn_mp"
            callee = defpath(row["callee_def_path_or_call_type"])
            if family is None and callee.endswith("::retype_page_to_process_and_insert"):
                if row["argument_source"].removeprefix("&mut ") in {"*krnl", "krnl", "*self", "self"}:
                    family = "prc_mp"
            where = f"{site.relative_to(repo)}:{line}"
            if family:
                production_sites[family, callee].add(where)
                if callee.rsplit("::", 1)[-1] in {
                    "retype_4k_and_insert", "retype_2m_and_insert", "retype_region_and_insert",
                    "retype_page_to_scheduler_and_insert", "retype_page_to_allocator_and_insert",
                    "retype_container_page_tail_and_insert",
                }:
                    generic_callers[callee].add((family, where))
            if (row["argument_source"] == "self"
                    and site.name in {"thread_util_t.rs", "scheduler_map.rs", "page_allocator_map.rs", "cpu_offline_flags_map.rs"}
                    and callee.endswith("::insert_with_perm")):
                generic_raw_calls[caller].add((callee, where))

    production_routes = defaultdict(set)
    for wrapper, raw_calls in generic_raw_calls.items():
        for callee, inner_site in raw_calls:
            for family, outer_site in generic_callers[wrapper]:
                production_routes[family, callee].add(f"{outer_site} -> {inner_site}")

    fixture_edges = defaultdict(list)
    for row in rows(args.fixture_thir_tsv):
        caller = defpath(row["caller_def_path"])
        receiver = re.fullmatch(r"krnl\.(\w+)(?:\[[^]]+\])?", row["argument_source"].removeprefix("&mut "))
        callee = defpath(row["callee_def_path_or_call_type"])
        family = receiver[1] if receiver else None
        if (caller == "veriflat_stepboundary::retype_writebacks::prc_mp_retype_and_insert_carries_holdings"
                and callee.endswith("::retype_page_to_process_and_insert")
                and row["argument_source"].removeprefix("&mut ") in {"*krnl", "krnl"}):
            family = "prc_mp"
        if (row["event"] == "call" and row["mutable_argument"] == "0" and family
                and callee.startswith("veriflat_kernel_core::") and caller in verified):
            fixture_edges[caller].append((family, callee, row))

    counts = defaultdict(Counter)
    binding_rows = set()
    for caller, edges in sorted(fixture_edges.items()):
        name = caller.rsplit("::", 1)[-1]
        for family, callee, edge in edges:
            operation = callee.rsplit("::", 1)[-1]
            if not mode(operation):
                continue
            if "::rooted_page_transitions::page_array_" in caller:
                continue
            if operation == "borrow_mut_typed" and caller.split("::")[1] in {
                "thread_state_writebacks", "thread_quota_writebacks", "page_payload_writebacks",
                "thread_nested_writebacks", "cpu_transition_writebacks", "queue_writebacks",
                "rooted_payload_writebacks", "rooted_cpuset_writebacks", "rooted_page_transitions", "actor_writebacks",
                "pcid_allocator_writebacks", "pci_bar_writeback",
            }:
                continue
            call_file, line, col = span(edge["call_span"], repo / "stepboundary")
            fixture = [f for f in source(call_file).functions if f.name == name]
            if len(fixture) != 1 or len(raw[callee]) != 1:
                parser.error(f"expected unique source definitions for {caller} and {callee}")
            fn, producer = fixture[0], raw[callee][0]
            if not fn.ensures or "==>" in fn.ensures[0]:
                continue
            ensure = " ".join(" ".join(x) for x in fn.ensures)
            if not re.match(r"!? ?other_threads_holdings_kept \( (?:\* old|section_start)", ensure):
                continue
            signature = fn.file.t[fn.index:fn.body]
            entry = "old ( krnl ) . inv ( )".split()
            requires = signature[signature.index("requires"):signature.index("ensures")]
            entry_inv = any(requires[i:i + len(entry)] == entry for i in range(len(requires)))
            negative = ensure.startswith("!")
            carried = ensure.startswith("other_threads_holdings_kept ( section_start")
            carry_head = "other_threads_holdings_kept ( section_start , * old ( krnl )".split()
            if carried and not any(requires[i:i + len(carry_head)] == carry_head for i in range(1, len(requires))):
                parser.error(f"missing actual entry carry in {caller}")
            retirement_head = "other_threads_holdings_kept ( * old ( krnl ) , * old ( krnl )".split()
            guarded_retirement = (
                caller == "veriflat_stepboundary::process_retire::retired_container_remove_with_perm_implies_other_threads_holdings_kept"
                and family == "ctn_mp" and operation == "remove_with_perm"
                and any(requires[i:i + len(retirement_head)] == retirement_head for i in range(1, len(requires)))
            )
            if not entry_inv and not negative and not carried and not guarded_retirement:
                parser.error(f"missing invariant entry predicate in {caller}")
            related = production_sites[family, callee]
            sequence = len(edges) > 1 or operation == "borrow_mut_typed"
            scope = ("conditional negative" if negative else
                     "whole-K guarded direct fixture" if guarded_retirement and not sequence else
                     "whole-K carried sequence component" if carried and sequence else
                     "whole-K carried direct fixture" if carried else
                     "whole-K sequence component" if sequence else "whole-K direct fixture")
            loc = producer.location().removeprefix(str(repo) + "/")
            binding_rows.add((family, callee, operation, mode(operation), producer.kind(),
                              loc, scope, caller, f"{call_file.relative_to(repo)}:{line}:{col}",
                              ";".join(sorted(related)), ";".join(sorted(production_routes[family, callee])),
                              " ".join(requires[1:])))

    # The CpuTrapFrameTable transition is tracked and erased before rustc emits THIR.
    for module, method, arguments in (
        ("nested_named_locks", "take", "lctx"),
        ("unlocked_cpu_carry", "put", "lctx , frame"),
    ):
        tracked_caller = f"veriflat_stepboundary::{module}::actor_trap_frame_{method}_carries_holdings"
        if tracked_caller not in verified:
            continue
        take_source = repo / f"stepboundary/src/{module}.rs"
        take_decl = repo / "src/cpu/cpu_trap_frame.rs"
        fixture = [fn for fn in source(take_source).functions
                   if fn.mode == "proof" and fn.name == tracked_caller.rsplit("::", 1)[-1]]
        declaration = [fn for fn in source(take_decl).functions if fn.name == method and fn.mode == "proof"]
        if len(fixture) != 1 or len(declaration) != 1:
            parser.error("cannot locate unique tracked trap-frame take proof")
        fn, producer = fixture[0], declaration[0]
        tokens = fn.file.t[fn.body:fn.end]
        call = f"krnl . cpu_trap_frame . borrow_mut ( ) . {method} ( {arguments} )".split()
        sites = [fn.file.site(fn.body + i) for i in range(len(tokens)) if tokens[i:i + len(call)] == call]
        contract = " ".join(" ".join(part) for part in fn.ensures)
        if len(sites) != 1 or not contract.startswith("other_threads_holdings_kept ( section_start"):
            parser.error("tracked fixture call or section carry did not match")
        sig = fn.file.t[fn.index:fn.body]
        req = " ".join(sig[sig.index("requires") + 1:sig.index("ensures")])
        binding_rows.add(("cpu_trap_frame", f"veriflat_kernel_core::cpu::cpu_trap_frame::CpuTrapFrameTable::{method}",
                          method, f"tracked frame {method}", producer.kind(),
                          producer.location().removeprefix(str(repo) + "/"),
                          "whole-K carried fixture; source only, erased",
                          tracked_caller, sites[0].removeprefix(str(repo) + "/"), "", "", req))

    for family, callee, _, _, kind, _, scope, *_ in binding_rows:
        if scope != "conditional negative":
            counts[family, "theorem-bound paths"][callee] = kind.split(":", 1)[0]

    lexical = defaultdict(Counter)
    with args.lexical_leaves_tsv.open(newline="", encoding="utf-8") as stream:
        for row in csv.reader(stream, delimiter="\t"):
            if row and row[0] == "leaf":
                lexical[row[1]][row[4].split(":", 1)[0]] += 1
    with (args.output / "named-theorem-bindings.tsv").open("w", newline="") as stream:
        output = csv.writer(stream, delimiter="\t", lineterminator="\n")
        output.writerow(("family", "raw_defpath", "method", "mode", "raw_contract_form",
                         "raw_declaration", "theorem_scope", "verified_fixture", "fixture_call",
                         "typed_production_calls", "typed_production_two_hop", "fixture_requires"))
        output.writerows(sorted(binding_rows))
    with (args.output / "named-theorem-family-counts.tsv").open("w", newline="") as stream:
        output = csv.writer(stream, delimiter="\t", lineterminator="\n")
        output.writerow(("family", "population", "named", "inline", "mixed", "other"))
        for family in sorted(lexical.keys() | {family for family, _ in counts}):
            for population, compiled in (("lexical pairs", lexical[family]),
                                         ("theorem-bound paths", Counter(counts[family, "theorem-bound paths"].values()))):
                output.writerow((family, population, *(compiled[n] for n in ("named", "inline", "mixed")),
                                 sum(v for k, v in compiled.items() if k not in {"named", "inline", "mixed"})))

    evidence = {
        "source_commit": subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip(),
        "verification": verification["verification-results"],
        "scope_counts": dict(Counter(row[6] for row in binding_rows)),
        "extractor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "verification_sha256": hashlib.sha256(args.verified_json.read_bytes()).hexdigest(),
        "input_sha256": {
            item.name: hashlib.sha256(item.read_bytes()).hexdigest()
            for item in (args.verified_json, args.fixture_thir_tsv, args.production_thir_tsv, args.lexical_leaves_tsv)
        },
    }
    (args.output / "named-theorem-metadata.json").write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
