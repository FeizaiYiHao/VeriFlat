#!/usr/bin/env python3
"""Bind verified actor-owned writebacks to compiler-resolved payload and production edges."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from verified_functions import verified_functions

SPAN = re.compile(r"^(.*?\.rs):(\d+):(\d+):")
MODULES = {"thread_state_writebacks", "thread_quota_writebacks", "page_payload_writebacks", "thread_nested_writebacks", "queue_writebacks", "rooted_payload_writebacks"}
CPU_PAYLOAD = {"transfer_off_cpu_to_container", "transfer_idle_cpu_to_container", "publish_idle_from_off", "publish_off_from_idle"}
OWNER_TYPES = {"thrd_mp": "Thread", "pg_arr": "Page", "ctn_mp": "Container", "prc_mp": "Process",
               "ep_mp": "Endpoint", "sched_mp": "Scheduler", "cpu_arr": "Cpu", "cpu_set_mp": "CpuSet",
               "pcid_allc_mp": "PcidAllocator"}
OWNER_PARAMETERS = {"thrd_mp": ("thrd_mp", "thread_map"), "pg_arr": ("pg_arr", "page_array", "pages"),
                    "ctn_mp": ("ctn_mp", "containers"), "prc_mp": ("prc_mp", "process_map", "processes"),
                    "ep_mp": ("ep_mp", "endpoint_map", "endpoints"),
                    "sched_mp": ("sched_mp",), "cpu_arr": ("cpu_arr",), "cpu_set_mp": ("cpu_set_mp", "cpu_sets"),
                    "pcid_allc_mp": ("pcid_allc_mp",)}
BORROW_NAMES = {"borrow_mut_typed", "borrow_mut_shard_typed"}

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inventory import Source


def is_payload_fixture(caller):
    _, module, function = caller.split("::", 2)
    return (module in MODULES or (module == "cpu_transition_writebacks"
                                   and function.removesuffix("_carries_holdings") in CPU_PAYLOAD)
            or (module == "pcid_allocator_writebacks" and function in {
                "pcid_allocator_alloc_writeback_carries_holdings", "pcid_allocator_release_writeback_carries_holdings"
            })
            or (module == "actor_writebacks" and function != "process_map_wunlock_carries_holdings")
            or (module == "rooted_cpuset_writebacks" and function.startswith("cpu_set_owned_cpus_"))
            or (module == "rooted_page_transitions" and function.startswith(("page_free_list_node_", "page_array_"))))


def defpath(path):
    alloc = re.match(r"^veriflat_alloc_page\[[0-9a-f]+\]::((?:merge_2m|split_2m)::.+)$", path)
    if alloc:
        return "veriflat_kernel_core::kernel::implementation::" + alloc[1]
    return re.sub(r"^veriflat_(?:monolith|kernel_core)\[[0-9a-f]+\]::", "veriflat_kernel_core::", path)


def rows(path):
    with path.open(newline="", encoding="utf-8") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def site(row, checkout, column="call_span"):
    match = SPAN.match(row[column])
    if not match:
        return None
    file, line, col = match.groups()
    source = (checkout / file).resolve()
    return source, int(line), int(col)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("proof_json", type=Path)
    cli.add_argument("fixture_thir", type=Path)
    cli.add_argument("production_thir", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    repo = args.checkout.resolve()
    proof = json.loads(args.proof_json.read_text())
    if proof["verification-results"]["errors"]:
        cli.error("proof verifier reported errors")
    passed = {fn["function"] for fn in verified_functions(proof) if fn.get("mode:") == "exec"}
    code = {}

    def lines(path):
        if path not in code:
            code[path] = path.read_text().splitlines()
        return code[path]

    def owner_field(edge, parameter=False):
        recv = edge["argument_source"].removeprefix("&mut ").strip()
        typ = edge["mutable_type"]
        for name, cls in OWNER_TYPES.items():
            receivers = {f"krnl.{name}", f"self.{name}"}
            if parameter:
                receivers.update(OWNER_PARAMETERS[name])
            if recv in receivers and re.search(rf"::{cls}(?:,|>)", typ):
                return name
        return ""

    fixtures = defaultdict(list)
    for edge in rows(args.fixture_thir):
        caller = re.sub(r"^veriflat_stepboundary\[[0-9a-f]+\]::", "veriflat_stepboundary::", edge["caller_def_path"])
        if caller in passed and is_payload_fixture(caller) and edge["event"] == "call" and edge["mutable_argument"] == "0":
            fixtures[caller].append(edge)

    selected = []
    for fixture, edges in fixtures.items():
        if "::rooted_page_transitions::page_array_" in fixture:
            field_calls = [(owner_field(edge), edge) for edge in edges if owner_field(edge) == "pg_arr"]
            if len(field_calls) != 1:
                cli.error(f"{fixture}: no unique typed page-array producer")
            family, leaf = field_calls[0]
            selected.append((fixture, family, defpath(leaf["callee_def_path_or_call_type"]), "",
                             site(leaf, repo / "stepboundary"), None))
            continue
        borrows = [(owner_field(e), e) for e in edges if defpath(e["callee_def_path_or_call_type"]).rsplit("::", 1)[-1] in BORROW_NAMES]
        if len(borrows) != 1 or not borrows[0][0]:
            cli.error(f"{fixture}: no unique typed KernelK borrow")
        family, borrow = borrows[0]
        payload = [e for e in edges if re.fullmatch(r"(?:value|cpu|allocator)(?:\.\w+)?", e["argument_source"]) and e["callee_def_id"]]
        if len(payload) != 1:
            cli.error(f"{fixture}: expected exactly one write to the borrowed value")
        leaf = payload[0]
        borrow_site = site(borrow, repo / "stepboundary")
        if not re.search(rf"let (?:value|cpu|allocator) = krnl\.{family}\.borrow_mut_(?:shard_)?typed\(", lines(borrow_site[0])[borrow_site[1] - 1]):
            cli.error(f"{fixture}: cannot prove local alias of the owner's typed borrow")
        selected.append((fixture, family, defpath(leaf["callee_def_path_or_call_type"]),
                         re.sub(r"^(?:value|cpu|allocator)", "", leaf["argument_source"]), site(leaf, repo / "stepboundary"), borrow_site))

    expected = {name for name in passed if is_payload_fixture(name)}
    if not expected or {x[0] for x in selected} != expected:
        cli.error("THIR does not account for every verified fixture")
    targets = {x[2] for x in selected}
    body_sites = defaultdict(set)
    production_bodies = defaultdict(set)
    calls = defaultdict(list)
    by_target = defaultdict(list)
    inbound = defaultdict(list)
    for edge in rows(args.production_thir):
        caller = defpath(edge["caller_def_path"])
        event = edge["event"]
        place = site(edge, repo)
        if not place or not place[0].is_relative_to(repo) or not place[0].is_file():
            continue
        if event == "body" and caller:
            production_bodies[caller].add(place)
            if caller in targets:
                body_sites[caller].add(place)
        elif event == "call" and edge["mutable_argument"] and edge["callee_def_id"]:
            callee = defpath(edge["callee_def_path_or_call_type"])
            inbound[callee, int(edge["mutable_argument"])].append((caller, edge, place))
            if edge["mutable_argument"] == "0":
                calls[caller].append((callee, edge, place))
                by_target[callee].append((caller, edge, place))

    def text(place):
        return f"{place[0].relative_to(repo)}:{place[1]}:{place[2]}"

    sources = {}

    def source(path):
        if path not in sources:
            sources[path] = Source(path)
        return sources[path]

    def formal_owner(caller, edge, family):
        if owner_field(edge, parameter=True) != family:
            return None
        expected = edge["argument_source"].removeprefix("&mut ").strip()
        for body_file, line, _ in production_bodies[caller]:
            for fn in source(body_file).functions:
                if (fn.name != caller.rsplit("::", 1)[-1]
                        or not int(fn.location().rsplit(":", 1)[1]) <= line
                        <= int(fn.file.location(fn.end).rsplit(":", 1)[1])):
                    continue
                for i, param in enumerate(fn.params):
                    if param and param[0] == expected and "mut" in param:
                        return i
        return None

    def first_payload_member(caller, argument, nested, family):
        if argument == "self" + nested:
            return True
        if not argument.endswith(nested):
            return False
        parameter = argument.removesuffix(nested)
        for body_file, line, _ in production_bodies[caller]:
            for fn in source(body_file).functions:
                if (fn.name == caller.rsplit("::", 1)[-1] and fn.params and fn.params[0]
                        and fn.params[0][0] == parameter and "mut" in fn.params[0]
                        and OWNER_TYPES[family] in fn.params[0]
                        and int(fn.location().rsplit(":", 1)[1]) <= line
                        <= int(fn.file.location(fn.end).rsplit(":", 1)[1])):
                    return True
        return False

    def from_owner(caller, payload, place, family, parameter=False):
        receiver = payload["argument_source"]
        for method, edge, borrow_loc in calls[caller]:
            direct_owner = owner_field(edge) == family
            formal = formal_owner(caller, edge, family) if parameter and not direct_owner else None
            owns = direct_owner or formal is not None
            if (method.rsplit("::", 1)[-1] not in BORROW_NAMES or not owns
                    or borrow_loc[0] != place[0] or borrow_loc[1] > place[1]):
                continue
            field_access = edge["argument_source"] + "." + method.rsplit("::", 1)[-1] + "("
            if receiver.startswith(field_access):
                return (direct_owner, formal)
            line = lines(borrow_loc[0])[borrow_loc[1] - 1]
            alias = re.search(r"let (?:mut )?(\w+)\s*=\s*" + re.escape(field_access), line)
            if alias and (receiver == alias[1] or receiver.startswith(alias[1] + ".")):
                intervening = "\n".join(lines(place[0])[borrow_loc[1]:place[1]])
                if not re.search(rf"\b(?:let (?:mut )?{alias[1]}\b|{alias[1]}\s*=)", intervening):
                    return (direct_owner, formal)
        return None

    def forwards_owner(callee, argument, family, depth, visited):
        if depth == 0 or callee in visited:
            return set()
        routes = set()
        for caller, edge, place in inbound[callee, argument]:
            if owner_field(edge) == family:
                routes.add((text(place),))
            elif (forwarded_argument := formal_owner(caller, edge, family)) is not None:
                for route in forwards_owner(caller, forwarded_argument, family, depth - 1, visited | {callee}):
                    routes.add((*route, text(place)))
        return routes

    def payload_owner_routes(caller, call, place, family, depth):
        owner = from_owner(caller, call, place, family, parameter=True)
        if owner is None:
            return set()
        concrete, argument = owner
        if concrete:
            return {(text(place),)}
        return {(*path, text(place)) for path in forwards_owner(caller, argument, family, depth, set())}

    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / "actor-payload-bindings.tsv"
    with path.open("w", newline="", encoding="utf-8") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(("family", "nested_field", "payload_defpath", "payload_body", "payload_declaration", "fixture", "fixture_payload_site",
                      "fixture_owner_borrow", "production_direct_owner", "production_one_level_owner",
                      "production_two_level_owner", "production_three_level_owner", "typed_payload_calls_without_owner_binding", "fixture_requires"))
        for fixture, family, target, nested, leaf, borrowed in sorted(selected):
            if len(body_sites[target]) != 1:
                cli.error(f"{target}: no unique production declaration")
            routes_by_depth = defaultdict(set)
            unresolved = set()
            for caller, call, place in by_target[target]:
                if nested and not call["argument_source"].endswith(nested):
                    continue
                if borrowed is None and owner_field(call) == family:
                    paths = {(text(place),)}
                elif borrowed is None and (arg := formal_owner(caller, call, family)) is not None:
                    paths = {(*route, text(place)) for route in forwards_owner(caller, arg, family, 3, set())}
                else:
                    paths = payload_owner_routes(caller, call, place, family, depth=3)
                if nested and first_payload_member(caller, call["argument_source"], nested, family):
                    for outer, outer_call, outer_place in by_target[caller]:
                        for path in payload_owner_routes(outer, outer_call, outer_place, family, depth=2):
                            paths.add((*path, text(place)))
                if paths:
                    for path in paths:
                        routes_by_depth[len(path) - 1].add(" -> ".join(path))
                else:
                    unresolved.add(text(place))
            body = next(iter(body_sites[target]))
            declarations = [fn for fn in source(body[0]).functions if fn.name == target.rsplit("::", 1)[-1]
                            and int(fn.location().rsplit(":", 1)[1]) <= body[1]
                            <= int(fn.file.location(fn.end).rsplit(":", 1)[1])]
            specs = [fn for fn in source(leaf[0]).functions if fn.name == fixture.rsplit("::", 1)[-1]]
            if len(declarations) != 1 or len(specs) != 1:
                cli.error(f"{fixture}: ambiguous source definition")
            f = specs[0]
            sig = f.file.t[f.index:f.body]
            requires = " ".join(sig[sig.index("requires") + 1:sig.index("ensures")])
            decl = declarations[0].location().removeprefix(str(repo) + "/")
            out.writerow((family, nested.removeprefix("."), target, text(body), decl,
                          fixture, text(leaf), text(borrowed) if borrowed else "",
                          *(";".join(sorted(routes_by_depth[i])) for i in range(4)),
                          ";".join(sorted(unresolved)), requires))

    info = {
        "source_commit": subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip(),
        "verified": proof["verification-results"]["verified"],
        "fixture_rows": len(selected),
        "extractor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "inputs_sha256": {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in (args.proof_json, args.fixture_thir, args.production_thir)},
    }
    (args.output / "actor-payload-metadata.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    main()
