#!/usr/bin/env python3
"""Check identity, evidence separation and internally consistent fresh report totals."""
from collections import Counter
import csv
import importlib.util
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from verified_functions import verified_functions


def rows(report, name):
    with (report / name).open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def verify(report):
    profile = {"times-ms": {"smt": {"smt-run-module-times": [{"function-breakdown": [
        {"function": "proved", "success": True, "time-micros": 1},
        {"function": "unselected", "success": True, "time-micros": 0},
        {"function": "failed", "success": False, "time-micros": 100},
        {"function": "missing-time", "success": True},
    ]}]}}}
    assert [f["function"] for f in verified_functions(profile)] == ["proved"]
    metadata = json.loads((report / "metadata.json").read_text())
    assert metadata["feature_commit"] == metadata["lexical_source_commit"]
    assert len(metadata["feature_commit"]) == 40
    assert sum(metadata["alignment_counts"].values()) == metadata["lexical_occurrences"]
    roots = {r["root_id"] for r in rows(report, "roots.tsv")}
    assert roots and len(roots) == metadata["boot_crossing_entries_count"]
    assert metadata["monolith_thir"]["assignment_events"] > 0
    assert metadata["boot_thir"]["assignment_events"] > 0

    leaves = rows(report, "leaf-obligations.tsv")
    pairs = {(r["family"], r["baseline_definition"], r["producer"]) for r in leaves}
    assert len(leaves) == len(pairs) == metadata["leaf_producer_family_pairs"]
    assert sum(bool(r["boot_root_ids"]) for r in leaves) == metadata["leaf_pairs_with_runtime_or_boot_evidence"]
    for kind in ("whole", "carried", "guarded", "pre_environment", "field", "adapter", "unresolved"):
        summary = rows(report, "family-summary.tsv")
        total, = [r for r in summary if r["family"] == "<all>"]
        for column in (kind, f"{kind}_rooted"):
            assert sum(int(r[column]) for r in summary if r["family"] != "<all>") == int(total[column])
            assert int(total[column]) == metadata["family_leaf_counts"][column]
    assert all(set(filter(None, r["boot_root_ids"].split(","))) <= roots for r in leaves)

    callees = rows(report, "production-contracts.tsv")
    calls = rows(report, "production-contract-calls.tsv")
    calls_by_def = Counter((r["compiler_callee"], r["contract_scope"]) for r in calls)
    reachable = Counter((r["compiler_callee"], r["contract_scope"]) for r in calls if r["boot_root_ids"])
    for r in callees:
        if r["compiler_resolution"] == "unique DefPath":
            target = r["compiler_callee"], r["contract_scope"]
            assert int(r["direct_call_sites"]) == calls_by_def[target]
            assert int(r["reachable_call_sites"]) == reachable[target]
    outer = rows(report, "outer-contract-subcalls.tsv")
    outer_edges = {(r["caller"], r["span"], r["callee"]) for r in outer}
    assert len(outer_edges) == metadata["distinct_calls_to_leaves_without_whole_contract_under_whole_caller"]
    assert all(r["enclosing_contract_scope"].startswith("full-K") and r["leaf_contract"] != "whole" for r in outer)
    assert all((r["family"], r["leaf_definition"], r["leaf_producer"]) in pairs for r in outer)
    direct_edges = {(r["caller"], r["span"], r["callee"]) for r in outer if r["binding"] == "direct-family-call"}
    assert all((r["caller"], r["span"], r["callee"]) not in direct_edges
               for r in outer if r["binding"] != "direct-family-call")

    fixtures = rows(report, "proof-bindings.tsv")
    negative = {r["fixture"]: r for r in rows(report, "conditional-evidence.tsv")}
    assert len(negative) == metadata["conditional_regression_rows"]
    memberships = [r for r in fixtures if r["theorem_site"].startswith("stepboundary/src/unlocked_map_membership.rs:")]
    if memberships:
        for family in ("scheduler", "allocator_4k", "offline_flags"):
            witness = negative[f"foreign_{family}_cell_write_implies_remove_guard_is_false"]
            assert not witness["target"] and not witness["call"]
            for operation in ("insert", "remove"):
                fixture, = [r for r in memberships if r["fixture"] == f"{operation}_{family}_preserves_observer_cell"]
                assert fixture["proof_kind"] == "observer-cell real-call adapter", fixture
                assert fixture["operation"] == f"{operation}_with_perm"
                assert fixture["production_site"].startswith("src/locks/unlocked_map.rs:")
                assert fixture["fixture_call_site"]
    quota = [r for r in fixtures if r["theorem_site"].startswith("stepboundary/src/allocator_quota.rs:")]
    if quota:
        row, = quota
        assert row["proof_kind"] == "observer-cell real-call adapter", row
        assert row["operation"] == "wlock_quota" and row["production_site"].startswith("src/allocator/page_allocator_map.rs:")
        assert row["family_or_shared_operations"] == "allc_4k_mp"
    raw = negative.get("removing_a_process_whose_table_is_held_by_an_observer_breaks_owner_rodata")
    if raw:
        assert raw["target"].startswith("src/proc/process_util_t.rs:")
        assert raw["operation"] == "remove_process_and_reclaim_4k_page_perm"


def check_actor_binding():
    path = Path(__file__).with_name("production-contracts.py")
    spec = importlib.util.spec_from_file_location("production_contracts", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    mutable = SimpleNamespace(params=["Tracked ( lctx ) : Tracked < & mut LocalContext >".split()])
    immutable = SimpleNamespace(params=["Tracked ( lctx ) : Tracked < & LocalContext >".split()])
    actor = module.actor_matches_tracked_context
    assert actor(mutable, "old ( lctx ) . thread_id ( )".split())
    assert actor(immutable, "lctx . thread_id ( )".split())
    for wrong in ("old ( observer ) . thread_id ( )", "final ( lctx ) . thread_id ( )", "lctx . thread_id ( )"):
        assert not actor(mutable, wrong.split())

    kernel = "krnl : & mut KernelK".split()
    frame = "allocator_4k_kept ( * old ( krnl ) , * final ( krnl ) , old ( lctx ) . thread_id ( ) )".split()
    producer = SimpleNamespace(mode="exec", name="retire_allocator", owner=[], params=[kernel, *mutable.params],
                               ensures=[frame], mutable_self=lambda: False)
    assert module.named_contract(producer) == ("local-Allocator-4k-KProjection", "allocator_4k_kept", "", "")
    producer.ensures = [[word if word != "lctx" else "observer" for word in frame]]
    assert module.named_contract(producer) is None

    whole = "other_threads_holdings_kept ( * old ( krnl ) , * final ( krnl ) , old ( lctx ) . thread_id ( ) )".split()
    producer.ret = []
    for prefix in ("crate :: kernel ::", "crate :: kernel :: step_boundary_holdings ::"):
        producer.ensures = [prefix.split() + whole]
        assert module.named_contract(producer) == ("full-K", module.FULL, "", "")
        producer.ensures = [["ready", "==>"] + prefix.split() + whole]
        assert module.named_contract(producer) == ("full-K-guarded", module.FULL, "ready", "")
    qualified = "crate :: kernel ::".split()
    reflexive = whole[:9] + ["old"] + whole[10:]
    paired = ["ready", "==>", "("] + qualified + reflexive + ["&", "&"] + qualified + whole + [")"]
    producer.ensures = [paired]
    assert module.named_contract(producer) == ("full-K-guarded", module.FULL, "ready", "")
    for invalid in (
        ["ready", "==>", "("] + qualified + reflexive + ["|", "|"] + qualified + whole + [")"],
        ["ready", "==>", "("] + qualified + reflexive + ["&", "&"] + qualified + reflexive + [")"],
        ["ready", "==>", "("] + qualified + reflexive + ["&", "&"] + qualified
        + [token if token != "lctx" else "observer" for token in whole] + [")"],
    ):
        producer.ensures = [invalid]
        assert module.named_contract(producer) is None

    producer.ensures = ["crate :: unrelated ::".split() + whole]
    assert module.named_contract(producer) is None
    producer.ensures = ["crate :: kernel :: unrelated ::".split() + whole]
    assert module.named_contract(producer) is None


def check_owned_node_actor_binding():
    from field_contracts import ACTOR_PARAM, CONTAINER_PEER_CLAUSES, CONTAINER_PEER_SCOPE, container_peer_cells_contract

    receiver = "ctn_mp : & mut ContainerLockedMap".split()
    fn = SimpleNamespace(name="container_map_take_parent_node", params=[receiver, ACTOR_PARAM],
                         ensures=CONTAINER_PEER_CLAUSES)
    assert container_peer_cells_contract(fn)[0] == CONTAINER_PEER_SCOPE
    fn.ensures = [[("B" if token == "lctx" else token) for token in clause] for clause in CONTAINER_PEER_CLAUSES]
    assert container_peer_cells_contract(fn) is None
    fn.ensures = CONTAINER_PEER_CLAUSES
    fn.params = ["ctn_mp : & mut ProcessLockedMap".split(), ACTOR_PARAM]
    assert container_peer_cells_contract(fn) is None


def check_definition_body_roots():
    path = Path(__file__).with_name("reconcile-named-bindings.py")
    spec = importlib.util.spec_from_file_location("named_reconciliation", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    body = "veriflat_monolith[abcd]::"
    entry = body + "entry"
    cpu = body + "pagetable_concurrent::{impl#0}::remove_l2_entry"
    iommu = body + "iommu_table::{impl#0}::remove_l2_entry"
    with TemporaryDirectory() as scratch:
        thir = Path(scratch) / "monolith.tsv"
        roots = Path(scratch) / "roots.tsv"
        with thir.open("w", newline="") as stream:
            csv.writer(stream, delimiter="\t").writerows([
                ("event", "caller_def_id", "caller_def_path", "callee_def_id", "callee_def_path_or_call_type"),
                ("body", "0:1", entry, "", ""),
                ("body", "0:2", cpu, "", ""),
                ("body", "0:3", iommu, "", ""),
                ("call", "0:1", entry, "1:2", cpu),
                ("call", "0:1", entry, "0:2", iommu),
                ("call", "0:1", entry, "0:3", iommu),
            ])
        roots.write_text("root_id\tkernel_def_path\nr001\tveriflat_monolith::entry\n")
        found, _ = module.definition_body_roots(thir, roots)
        assert found[module.bare_defpath(cpu)] == set()
        assert found[module.bare_defpath(iommu)] == {"r001"}


def check_projected_body_roots():
    path = Path(__file__).with_name("reconcile-named-bindings.py")
    spec = importlib.util.spec_from_file_location("named_reconciliation", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    body = "veriflat_monolith[abcd]::"
    entry, dead, generic = (body + name for name in ("entry", "dead", "allocator::{impl#4}::wunlock_cache"))
    prefix = "&'{erased} mut locks::unlocked_map::UnLockedMap<usize, allocator::page_allocator::PageAllocator<"
    with TemporaryDirectory() as scratch:
        thir = Path(scratch) / "monolith.tsv"
        roots = Path(scratch) / "roots.tsv"
        with thir.open("w", newline="") as stream:
            csv.writer(stream, delimiter="\t").writerows([
                ("event", "caller_def_id", "caller_def_path", "callee_def_id", "callee_def_path_or_call_type",
                 "argument_source", "mutable_type", "field_indices", "call_span"),
                ("body", "0:1", entry, "", "", "", "", "", ""),
                ("body", "0:2", dead, "", "", "", "", "", ""),
                ("body", "0:3", generic, "", "", "", "", "", ""),
                ("call", "0:1", entry, "0:3", generic, "self.allc_2m_mp", prefix + "1_usize>>", "20", "src/live.rs:3:4"),
                ("call", "0:1", entry, "0:3", generic, "self.allc_1g_mp", prefix + "1_usize>>", "21", "src/live.rs:4:4"),
                ("call", "0:2", dead, "0:3", generic, "self.allc_1g_mp", prefix + "2_usize>>", "21", "src/dead.rs:5:4"),
            ])
        roots.write_text("root_id\tkernel_def_path\nr001\tveriflat_monolith::entry\n")
        found, typed = module.definition_body_roots(thir, roots)
        identity = module.bare_defpath(generic)
        assert found[identity] == {"r001"}
        assert typed[identity, "allc_2m_mp"] == {("r001", "src/live.rs:3:4")}
        assert (identity, "allc_1g_mp") not in typed


if __name__ == "__main__":
    check_actor_binding()
    check_definition_body_roots()
    check_projected_body_roots()
    check_owned_node_actor_binding()
    verify(Path(sys.argv[1]))
    print("fresh compiler/lexical audit checks passed")
