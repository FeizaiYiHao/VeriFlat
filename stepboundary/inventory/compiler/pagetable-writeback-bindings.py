#!/usr/bin/env python3
"""Bind verified page-table fixtures to exact source calls and ledger identities."""
import argparse
import csv
import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path
from verified_functions import verified_functions
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import ASSIGN, Source, TRACKED_OPERATIONS

FIXTURE_DIR = "stepboundary/src"
UTILITY = "src/pagetable_seq/pagetable_util_t.rs"
CREATE = "src/pagetable_concurrent/pagetable_concurrent_util_t.rs"
PAGETABLE_MAP = "src/kernel/memory_management/subsystem_mutation_pagetable_map.rs"
PAGETABLE_MAP_L3 = "src/kernel/memory_management/subsystem_mutation_pagetable_map_l3.rs"
LOCK_MAP = "src/locks/locked_map.rs"
STD_MAP = "verus/source/vstd/map.rs"
ROW_NAMES = (
    "family", "definition_file", "method", "definition_site", "producer", "producer_site", "call_site",
    "fixture", "fixture_call_site", "root_mode", "evidence_scope", "proof_log", "const_arguments",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("proof_json", type=Path, nargs="+")
    parser.add_argument("--compiler-evidence", nargs=2, metavar=("AUDIT_DIR", "MONOLITH_THIR"))
    parser.add_argument("--kernel-profile", nargs=2, metavar=("SOURCE_SHA", "JSON"))
    args = parser.parse_args()
    repo = args.checkout.resolve()
    revision = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    typed_sites = defaultdict(list)
    monolith_hash = None
    if args.compiler_evidence:
        audit, thir = map(Path, args.compiler_evidence)
        metadata = json.loads((audit / "metadata.json").read_text())
        monolith_hash = hashlib.sha256(thir.read_bytes()).hexdigest()
        if metadata["feature_commit"] != revision or metadata["input_sha256"]["monolith_thir"] != monolith_hash:
            parser.error("compiler evidence must be from the same source revision and audit")
        with thir.open(newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if row["event"] in {"call", "assignment"} and any(owner in row["caller_def_path"] for owner in (
                    "subsystem_mutation_pagetable_map", "pagetable_concurrent_structure_scan"
                )):
                    typed_sites[row["caller_def_path"].rsplit("::", 1)[-1]].append(row)
    kernel_verified = set()
    kernel_hash = None
    if args.kernel_profile:
        declared, path = args.kernel_profile
        payload = Path(path).read_bytes()
        profile = json.loads(payload)
        status = profile["verification-results"]
        if declared != revision or status["errors"] or not status["verified"] or status.get("encountered-error"):
            parser.error("page-table child endpoint facts require a successful same-revision kernel profile")
        kernel_hash = hashlib.sha256(payload).hexdigest()
        kernel_verified = {row["function"].partition("::")[2] for row in verified_functions(profile)}
    proof_files = {}
    verified = {}
    for path in args.proof_json:
        payload = path.read_bytes()
        proof_files[path.name] = hashlib.sha256(payload).hexdigest()
        data = json.loads(payload)
        if data["verification-results"]["errors"] or not data["verification-results"]["verified"]:
            parser.error(f"expected a nonempty successful verification log: {path}")
        for function in verified_functions(data):
            verified[function["function"]] = path.name

    sources = {}

    def source(path):
        if path not in sources:
            sources[path] = Source(repo / path)
        return sources[path]

    def declaration(path, name, owner=None):
        functions = [f for f in source(path).functions
                     if f.name == name and (owner is None or owner in f.owner)]
        if len(functions) != 1:
            parser.error(f"expected one declaration: {path} {owner}::{name}")
        return functions[0]

    def key(path, name, owner=None):
        return path, name, declaration(path, name, owner)

    def clean(site):
        return site.removeprefix(str(repo) + "/")

    def call_sites(function, expr):
        tokens = function.file.t
        n = len(expr)
        return [clean(function.file.site(i)) for i in range(function.body + 1, function.end)
                if tokens[i:i + n] == expr]

    def one_call(function, expr):
        sites = call_sites(function, expr.split())
        if len(sites) != 1:
            parser.error(f"expected one call to {expr} at {function.location()}, got {sites}")
        return sites[0]

    rows = []
    fixture_count = set()

    def record(family, leaf, producer, call, scope, mode, const_arguments=""):
        leaf_path, name, fn = leaf
        rows.append((family, leaf_path, name, clean(fn.location()), producer.name, clean(producer.location()), call,
                     fixture_name, fixture_call, mode, scope, log, const_arguments))
        fixture_count.add(fixture_name)

    def higher_leaf(name):
        matches = []
        for path in (repo / "src/pagetable_concurrent").glob("*.rs"):
            relative = path.relative_to(repo).as_posix()
            matches.extend((relative, name, term) for term in source(relative).functions
                           if term.name == name and "PageTableHigher" in term.owner)
        if len(matches) != 1:
            parser.error(f"expected exactly one PageTableHigher::{name} definition, got {len(matches)}")
        return matches[0]

    def lower_backup_reflection_applies(producer, child, filename):
        function = "refresh_actor_pagetable_lower_backup_reflects_holdings"
        proof_file = f"{FIXTURE_DIR}/pagetable_backup_writeback.rs"
        if "veriflat_stepboundary::pagetable_backup_writeback::" + function not in verified:
            return False
        module = filename.removeprefix("src/").removesuffix(".rs").replace("/", "::")
        if f"{module}::{producer.name}" not in kernel_verified:
            return False
        posts = {tuple(clause) for clause in child.ensures}
        if not {
            tuple("final ( lctx ) . thread_id ( ) == old ( lctx ) . thread_id ( )".split()),
            tuple("typed_lock_maps_unchanged ( old ( lctx ) , final ( lctx ) )".split()),
        } <= posts:
            return False
        fixture = declaration(proof_file, function)
        one_call(fixture, "krnl . pt_lower . borrow ( ) . tracked_borrow ( root )")
        one_call(fixture, "krnl . pt_mp . borrow_mut_typed ( root , Ghost ( lctx . pagetable_lock_map ( ) ) , Tracked ( lctx ) , lock_perm )")
        one_call(fixture, "pagetable . lower_backup = Ghost ( * lower )")
        predicate = ("other_threads_holdings_kept ( section_start , * final ( krnl ) , lctx . thread_id ( ) ) "
                     "==> other_threads_holdings_kept ( section_start , * old ( krnl ) , lctx . thread_id ( ) )")
        if fixture.ensures != [predicate.split()]:
            parser.error("unexpected backup reflection guarantee")

        # The verified producer's own borrows discharge the map, domain, initialization
        # and token guards. The lower borrow assigns at an existing key. A child taking
        # &self leaves the root map exactly as borrowed, including lock IDs and holders.
        owner_borrow = ("let pagetable = pagetable_map . borrow_mut_typed ( pagetable_ptr , "
                        "Ghost ( lctx . pagetable_lock_map ( ) ) , Tracked ( & * lctx ) , Tracked ( pagetable_lock_perm ) )")
        one_call(producer, owner_borrow)
        lower_borrow = declaration(STD_MAP, "tracked_borrow_mut", "Map")
        map_writeback = "* final ( self ) == old ( self ) . insert ( key , * final ( v ) )".split()
        if map_writeback not in lower_borrow.ensures:
            parser.error("tracked lower borrow no longer writes its updated value at the original key")
        return True

    def restore_previous_backup_applies(producer, filename):
        function = "restore_actor_pagetable_lower_backup_carries_holdings"
        if "veriflat_stepboundary::pagetable_backup_writeback::" + function not in verified:
            return False
        module = filename.removeprefix("src/").removesuffix(".rs").replace("/", "::")
        if f"{module}::{producer.name}" not in kernel_verified:
            return False
        guards = (
            "typed_lock_map_contains_mode ( old ( lctx ) . pagetable_lock_map ( ) , pagetable_ptr , TypedLockMode :: Write )",
            "pagetable_lock_perm . state ( ) is WriteLock",
            "pagetable_lock_perm . thread_id ( ) == old ( lctx ) . thread_id ( )",
            "pagetable_lock_perm . lock_id ( ) == old ( pagetable_map ) . spec_index ( pagetable_ptr ) . locking_thread ( ) -> Write_lock_id",
        )
        signature = " ".join(producer.file.t[producer.index:producer.body])
        header = signature.split(" ensures ", 1)[0]
        if any(guard not in header for guard in guards):
            return False
        posts = {tuple(clause) for clause in producer.ensures}
        required_posts = (
            "pagetable_perms_wf ( * final ( pagetable_map ) )",
            "final ( pagetable_map ) . typed_lock_map_aligned ( final ( lctx ) . pagetable_lock_map ( ) , final ( lctx ) . thread_id ( ) )",
            "final ( pagetable_map ) . unchanged_except ( old ( pagetable_map ) , pagetable_ptr )",
            "final ( pagetable_map ) . spec_index ( pagetable_ptr ) . locking_thread ( ) == old ( pagetable_map ) . spec_index ( pagetable_ptr ) . locking_thread ( )",
            "final ( lctx ) . thread_id ( ) == old ( lctx ) . thread_id ( )",
        )
        if not {tuple(clause.split()) for clause in required_posts} <= posts:
            return False
        ledgers = ("typed_lock_maps_unchanged", "nonwindow_typed_lock_maps_unchanged")
        if not any(tuple(f"{name} ( old ( lctx ) , final ( lctx ) )".split()) in posts for name in ledgers):
            return False
        ids = "final ( pagetable_map ) . lock_id_by_key ( root ) == old ( pagetable_map ) . lock_id_by_key ( root )"
        if not any(ids in " ".join(clause) for clause in posts):
            return False
        ledger_spec = declaration("src/locks/local_context.rs", "nonwindow_typed_lock_maps_unchanged")
        one_call(ledger_spec, "new . pagetable_lock_map ( ) == old . pagetable_lock_map ( )")
        fixture = declaration(f"{FIXTURE_DIR}/pagetable_backup_writeback.rs", function)
        one_call(fixture, "krnl . pt_mp . borrow_mut_typed ( root , Ghost ( lctx . pagetable_lock_map ( ) ) , Tracked ( lctx ) , lock_perm )")
        one_call(fixture, "pagetable . lower_backup = Ghost ( previous )")
        one_call(producer, "let pagetable = pagetable_map . borrow_mut_typed ( pagetable_ptr , Ghost ( lctx . pagetable_lock_map ( ) ) , Tracked ( & * lctx ) , Tracked ( pagetable_lock_perm ) )")
        return True

    def child_cut_scope(producer, leaf, site, shared):
        if not monolith_hash:
            return "one-level owner sequence"
        body = producer.file.t[producer.body + 1:producer.end]
        child = leaf[2]
        filename, raw_line, _ = site.rsplit(":", 2)
        source_borrow = "let pagetable = pagetable_map . " + ("borrow_typed" if shared else "borrow_mut_typed") + " ( pagetable_ptr ,"
        if len(call_sites(producer, source_borrow.split())) != 1:
            return "one-level owner sequence"
        raw = [r for r in typed_sites[producer.name] if r["event"] == "call" and r["callee_def_id"]
               and r["callee_def_path_or_call_type"].partition("::")[2].startswith("pagetable_concurrent::")
               and r["callee_def_path_or_call_type"].rsplit("::", 1)[-1] == child.name
               and r["call_span"].startswith(f"{filename}:{raw_line}:")]
        if len(raw) != 1:
            return "one-level owner sequence"
        mutates_higher = any("mut" in param and "self" in param for param in child.params)
        mutates_lower = any("lower" in param and "mut" in param for param in child.params)
        if not (mutates_higher or mutates_lower) or shared and mutates_higher:
            return "one-level owner sequence"
        call_start = f"pagetable . higher . {child.name}".split()
        prefixes = [i for i in range(len(body)) if body[i:i + len(call_start)] == call_start]
        if len(prefixes) != 1:
            return "one-level owner sequence"
        first_arg = body.index("(", prefixes[0] + len(call_start)) + 1
        if body[first_arg:first_arg + 5] != "Tracked ( lower ) ,".split():
            return "one-level owner sequence"
        lower_borrow = "tracked_borrow_mut" if mutates_lower else "tracked_borrow"
        if len(call_sites(producer, f"let tracked lower = pt_lower . {lower_borrow} ( pagetable_ptr )".split())) != 1:
            return "one-level owner sequence"
        if body.count("tracked_borrow_mut") != int(mutates_lower) or any(token in TRACKED_OPERATIONS for token in body):
            return "one-level owner sequence"
        mutable = [r for r in typed_sites[producer.name] if r["mutable_argument"] or r["event"] == "assignment"]
        borrows = [r for r in mutable if r["event"] == "call" and r["argument_source"] == "pagetable_map"
                   and r["callee_def_path_or_call_type"].endswith("::borrow_mut_typed")]
        if len(borrows) != int(not shared) or any(r not in borrows and r not in raw for r in mutable):
            return "one-level owner sequence"
        if len(call_sites(producer, "& mut * lctx".split())) != 1:
            return "one-level owner sequence"
        # Every assignment outside a local binding must be the exact ghost backup update.
        prior = 0
        assignments = []
        for j, token in enumerate(body):
            if token in {"{", "}", ";"}:
                prior = j + 1
            elif token in ASSIGN and "let" not in body[prior:j]:
                assignments.append(j)
        if assignments:
            backup = "pagetable . lower_backup = Ghost ( * lower ) ;".split()
            if len(assignments) == 1 and assignments[0] > prefixes[0] and body[assignments[0] - 3:assignments[0] + 7] == backup:
                if not mutates_higher and lower_backup_reflection_applies(producer, child, filename):
                    return "section-entry carry reflected over sole actor backup write"
                if mutates_higher and restore_previous_backup_applies(producer, filename):
                    return "section-entry carry after replaying the raw backup value"
                return "sole typed child then actor lower-backup refresh"
            return "one-level owner sequence"
        return "single concrete writeback"

    def bind_exclusive_partial_fixture(func, method):
        arguments = {
            "hide_l1_page": "indices . 0 , indices . 1 , indices . 2 , target_l2_ptr , target_l1_ptr , Tracked ( window_perm )",
            "hide_l4_entry": "l4i",
            "unlink_hidden_l1_page": "indices . 0 , indices . 1 , indices . 2 , target_l2_ptr , target_l1_ptr , Tracked ( window_perm )",
            "unlink_unresolvable_l1_page": "l4i , l3i , l2i , l2_p , l1_p",
            "clear_nonempty_4k_leaf": "indices . 0 , indices . 1 , indices . 2 , indices . 3",
            "clear_nonempty_2m_leaf": "indices . 0 , indices . 1 , indices . 2",
        }
        if method not in arguments:
            parser.error(f"unclassified exclusive raw page-table fixture {func.name}")
        owner = declaration(PAGETABLE_MAP, f"pagetable_map_{method}")
        call = f"pagetable . higher . {method} ( Tracked ( lower ) , {arguments[method]} , Tracked ( & mut * lctx ) )"
        fixture_call = one_call(func, call)
        production_call = one_call(owner, call)
        one_call(func, "let pagetable = krnl . pt_mp . borrow_mut_typed ( pagetable_ptr ,")
        one_call(func, "let tracked lower = krnl . pt_lower . borrow_mut ( ) . tracked_borrow_mut ( pagetable_ptr )")
        backup = one_call(owner, "pagetable . lower_backup = Ghost ( * lower )")
        if call_sites(func, "pagetable . lower_backup =".split()) or int(production_call.rsplit(":", 2)[1]) >= int(backup.rsplit(":", 2)[1]):
            parser.error(f"exclusive raw fixture does not stop before the real backup write: {func.name}")
        if method == "unlink_hidden_l1_page":
            proof = "hidden_l1_page_without_window_stale_record_implies_unreferenced_by_structure_caches ("
            one_call(func, proof)
            one_call(owner, proof)
        leaf = higher_leaf(method)
        families = ["pt_lower"]
        if any("mut" in param and "self" in param for param in leaf[2].params):
            families.append("pt_mp")
        for family in families:
            record(family, leaf, owner, production_call, "independent raw fixture under its listed entry premises",
                   "exclusive root, before backup refresh")

    def exact_scan_removals(producer):
        scan_file = "src/pagetable_concurrent/pagetable_concurrent_structure_scan.rs"
        scan = declaration(scan_file, "remove_structure_page", "PageTableHigher")
        required = {
            "kernel::memory_management::subsystem_mutation_pagetable_map::pagetable_map_remove_table_page",
            "pagetable_concurrent::pagetable_concurrent_spec::PageTableHigher::remove_structure_page",
        }
        if not monolith_hash or not required <= kernel_verified:
            return
        compound_site = one_call(producer, "pagetable . higher . remove_structure_page ( Tracked ( lower ) , scan")
        compound = higher_leaf("remove_structure_page")
        scope = child_cut_scope(producer, compound, compound_site, False)
        if scope not in {"sole typed child then actor lower-backup refresh",
                         "section-entry carry after replaying the raw backup value"}:
            parser.error("scan owner has a mutable edge besides the chosen child and the checked backup write")

        def bind_scan_child(method, branch, families, evidence, mode):
            one_call(scan, branch)
            child_site = one_call(scan, f"self . {method} (")
            where, line, _ = child_site.rsplit(":", 2)
            edges = [row for row in typed_sites[scan.name] if row["event"] == "call" and row["callee_def_id"]
                     and row["call_span"].startswith(f"{where}:{line}:")
                     and row["callee_def_path_or_call_type"].endswith("::" + method)]
            if len(edges) != 1:
                parser.error(f"scan branch has no unique compiled call to {method}")
            leaf = higher_leaf(method)
            for family in families:
                record(family, leaf, scan, child_site, evidence, mode)

        if scope == "section-entry carry after replaying the raw backup value":
            l1 = ("StructureScan :: L1 { l4i , l3i , l2i , l2_p , l1_p } = > { "
                  "let page_map_perm = self . unlink_unresolvable_l1_page ( Tracked ( & mut * lower ) , "
                  "l4i , l3i , l2i , l2_p , l1_p , Tracked ( & mut * lctx ) ) ; "
                  "page_map_to_page_perm ( l1_p , page_map_perm , cpu_tlb , cpu_arr , needflush ) }")
            l2 = ("StructureScan :: L2 { l4i , l3i , l3_p , l2_p } = > { "
                  "self . remove_l3_entry ( Tracked ( & mut * lower ) , l4i , l3i , l3_p , l2_p , "
                  "cpu_tlb , cpu_arr , needflush , Tracked ( & mut * lctx ) ) . 1 }")
            bind_scan_child("unlink_unresolvable_l1_page", l1, ("pt_lower",), scope, "exclusive root, L1 branch only")
            bind_scan_child("remove_l3_entry", l2, ("pt_lower", "pt_mp"), scope, "exclusive root, L2 branch only")

        clauses = {tuple(clause) for clause in producer.ensures}
        unchanged = "scan is L3 ==> * final ( pt_lower ) == * old ( pt_lower )".split()
        backup = ("scan is L3 ==> final ( pagetable_map ) . spec_index ( pagetable_ptr ) . view ( ) . lower_backup "
                  "== old ( pagetable_map ) . spec_index ( pagetable_ptr ) . view ( ) . lower_backup").split()
        lower = "scan is L3 ==> * final ( lower ) == * old ( lower )".split()
        if tuple(unchanged) not in clauses or tuple(backup) not in clauses or lower not in scan.ensures:
            return
        l3 = ("StructureScan :: L3 { l4i , l3_p } = > { "
              "let ( pg_ptr , page_map_perm ) = self . remove_l4_entry ( Tracked ( & * lower ) , "
              "l4i , l3_p , Tracked ( & mut * lctx ) ) ; "
              "page_map_to_page_perm ( pg_ptr , page_map_perm , cpu_tlb , cpu_arr , needflush ) }")
        bind_scan_child("remove_l4_entry", l3, ("pt_mp",), "single concrete writeback", "exclusive root, L3 branch only")

    for path in sorted((repo / FIXTURE_DIR).glob("raw_pagetable*_writeback*.rs")) + sorted(
        (repo / FIXTURE_DIR).glob("raw_pagetable_*_cut.rs")
    ):
        file = path.relative_to(repo).as_posix()
        for func in source(file).functions:
            fixture_name = func.name
            if func.mode == "proof" and fixture_name.endswith(("_eof", "_eof_implies_other_threads_holdings_kept")):
                continue
            log = verified.get(f"veriflat_stepboundary::{path.stem}::{fixture_name}")
            if log is None:
                continue
            name = fixture_name.removesuffix("_carries_holdings")
            if name.startswith("pagetable_map_"):
                candidates = [p for p in (PAGETABLE_MAP, PAGETABLE_MAP_L3)
                              if any(f.name == name for f in source(p).functions)]
                if len(candidates) != 1:
                    parser.error(f"expected one page-table wrapper for {name}")
                owner = key(candidates[0], name)
                producer = owner[2]
                projection = ["&", "mut", "krnl", ".", "pt_mp"]
                shared = bool(call_sites(func, [name, "(", "&", "krnl", ".", "pt_mp"]))
                if shared:
                    projection.remove("mut")
                fixture_call = one_call(func, " ".join([name, "("] + projection))
                mode = "shared root with actor window" if shared else "exclusive root"
                families = [] if shared else ["pt_mp"]
                if call_sites(func, [name, "("] + projection + [",", "Tracked", "(", "krnl", ".", "pt_lower", ".",
                                                                "borrow_mut", "(", ")"]):
                    families.append("pt_lower")
                for family in families:
                    record(family, owner, producer, fixture_call, "complete call-bound carry", mode)
                tokens = producer.file.t
                for i in range(producer.body + 1, producer.end):
                    if tokens[i:i + 4] != ["pagetable", ".", "higher", "."]:
                        continue
                    name = tokens[i + 4]
                    if tokens[i + 5] == "(":
                        const_arguments = ""
                    elif tokens[i + 5:i + 7] == ["::", "<"] and tokens[i + 8:i + 10] == [">", "("]:
                        const_arguments = tokens[i + 7]
                        if name not in {"unmap_4k_page_user_view", "unmap_2m_page_user_view"} or const_arguments not in {"true", "false"}:
                            parser.error(f"unclassified const instantiation at {producer.file.site(i)}")
                    else:
                        continue
                    leaf = higher_leaf(name)
                    site = clean(producer.file.site(i))
                    scope = child_cut_scope(producer, leaf, site, shared)
                    for family in families:
                        raw_family = (family != "pt_mp" or any("mut" in p and "self" in p for p in leaf[2].params))
                        actual_scope = scope if raw_family else "read-only higher half; outer owner refreshes backup"
                        record(family, leaf, producer, site, actual_scope, mode, const_arguments)
                if producer.name == "pagetable_map_remove_table_page":
                    exact_scan_removals(producer)
                continue

            if path.stem == "raw_pagetable_exclusive_partial_writebacks" and name.startswith("raw_pagetable_"):
                bind_exclusive_partial_fixture(func, name.removeprefix("raw_pagetable_"))
                continue

            if name == "cpu_raw_remove_l2_entry_implies_other_threads_holdings_kept":
                leaf = higher_leaf("remove_l2_entry")
                fixture_call = one_call(func, "table . higher . remove_l2_entry ( Tracked ( lower ) , indices . 0 , indices . 1 , indices . 2 , l2 , l1 , Tracked ( window_perm ) , Tracked ( & mut * lctx ) )")
                one_call(func, "krnl . pt_lower . borrow_mut ( ) . tracked_borrow_mut (")
                record("pt_lower", leaf, leaf[2], fixture_call,
                       "standalone public API raw proof; no direct caller", "shared or exclusive root with actor window")
                continue

            if name == "raw_hide_l3_entry":
                leaf = higher_leaf("hide_l3_entry")
                producer = declaration(PAGETABLE_MAP, "pagetable_map_hide_l3_entry")
                fixture_call = one_call(func, "pagetable . higher . hide_l3_entry (")
                one_call(func, "krnl . pt_mp . borrow_mut_typed (")
                one_call(func, "krnl . pt_lower . borrow_mut ( ) . tracked_borrow_mut (")
                if call_sites(func, "pagetable . lower_backup =".split()):
                    parser.error("isolated raw L3 fixture unexpectedly refreshes lower backup")
                production_call = one_call(producer, "pagetable . higher . hide_l3_entry (")
                backup = one_call(producer, "pagetable . lower_backup =")
                if int(production_call.rsplit(":", 2)[1]) >= int(backup.rsplit(":", 2)[1]):
                    parser.error("production L3 hide must precede its backup refresh")
                for family in ("pt_mp", "pt_lower"):
                    record(family, leaf, producer, production_call,
                           "independent modeled raw fixture; production borrow stays open",
                           "exclusive root with exact returned borrows in fixture")
                continue

            operations = {
                "retype_page_to_pagetable_and_insert": ("exclusive fresh root", "retype_page_to_pagetable_and_insert ("),
                "remove_pagetable_and_reclaim_4k_page_perms": ("exclusive root", "remove_pagetable_and_reclaim_4k_page_perms ("),
                "replace_window_stale_cpus": ("shared or exclusive root", "replace_window_stale_cpus :: < WRITE > ("),
                "retired_root_remove_with_perm": ("exclusive root", "krnl . pt_mp . remove_with_perm ("),
                "retired_table_lower_remove": ("unpublished root", "krnl . pt_lower . borrow_mut ( ) . tracked_remove ("),
            }
            if name not in operations:
                parser.error(f"unclassified verified page-table fixture {fixture_name}")
            mode, expr = operations[name]
            fixture_call = one_call(func, expr)
            if name.startswith("retired_"):
                producer = declaration(UTILITY, "remove_pagetable_and_reclaim_4k_page_perms", "KernelK")
                if name == "retired_root_remove_with_perm":
                    leaf = key(LOCK_MAP, "remove_with_perm", "LockedMap")
                    family, expr = "pt_mp", "self . pt_mp . remove_with_perm ("
                else:
                    leaf = key(STD_MAP, "tracked_remove", "Map")
                    family, expr = "pt_lower", "self . pt_lower . borrow_mut ( ) . tracked_remove ("
                record(family, leaf, producer, one_call(producer, expr), "complete raw cut carry", mode)
                continue

            owner = key(UTILITY, name, "KernelK")
            producer = owner[2]
            for family in ("pt_mp", "pt_lower"):
                record(family, owner, producer, fixture_call, "complete call-bound carry", mode)
            if name == "retype_page_to_pagetable_and_insert":
                producer = declaration(CREATE, "retype_page_to_whole_pagetable_and_insert")
                record("pt_mp", key(LOCK_MAP, "insert_with_perm", "LockedMap"), producer,
                       one_call(producer, "pt_mp . insert_with_perm ("), "two-level owner sequence", mode)
                record("pt_lower", key(STD_MAP, "tracked_insert", "Map"), producer,
                       one_call(producer, "pt_lower . tracked_insert ("), "two-level owner sequence", mode)
            else:
                if name == "replace_window_stale_cpus":
                    prefix = "self . pt_lower . borrow_mut ( ) . "
                    borrow = call_sites(producer, (prefix + "tracked_borrow_mut (").split())
                    removes = call_sites(producer, (prefix + "tracked_remove (").split())
                    inserts = call_sites(producer, (prefix + "tracked_insert (").split())
                    if len(borrow) == 1 and not removes and not inserts:
                        one_call(producer, "lower . window_stale_cpus = new_map")
                        ops = ("tracked_borrow_mut",)
                        scope = "one-level owner sequence; borrowed root stays in the map domain"
                    elif not borrow and len(removes) == len(inserts) == 1:
                        ops = ("tracked_remove", "tracked_insert")
                        scope = "legacy one-level owner sequence; intermediate map cut unproved"
                    else:
                        parser.error(f"expected one lower borrow or one remove/insert pair at {producer.location()}")
                else:
                    ops = ("tracked_remove",)
                    scope = "one-level owner sequence"
                for op in ops:
                    record("pt_lower", key(STD_MAP, op, "Map"), producer,
                           one_call(producer, f"self . pt_lower . borrow_mut ( ) . {op} ("), scope, mode)
                if name == "remove_pagetable_and_reclaim_4k_page_perms":
                    record("pt_mp", key(LOCK_MAP, "remove_with_perm", "LockedMap"), producer,
                           one_call(producer, "self . pt_mp . remove_with_perm ("), "one-level owner sequence", mode)

    if not rows:
        parser.error("no verified modeled page-table fixtures found in checkout")
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "pagetable-writeback-bindings.tsv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(ROW_NAMES)
        writer.writerows(sorted(set(rows)))
    metadata = {
        "source_commit": revision,
        "monolith_thir_sha256": monolith_hash,
        "kernel_profile_sha256": kernel_hash,
        "extractor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_logs_sha256": proof_files,
        "rows": len(set(rows)),
        "fixtures": len(fixture_count),
        "runtime_root_attribution": False,
    }
    (args.out / "pagetable-writeback-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
