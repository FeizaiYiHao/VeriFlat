#!/usr/bin/env python3
"""Audit KernelK mutation occurrences and candidate operation definitions."""
import argparse
import bisect
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

TOKEN = re.compile(
    r"//[^\n]*|/\*|r(?P<raw>\#*)\"|\"(?:\\.|[^\"\\])*\"|"
    r"'(?:\\.|[^'\\\n])'|\w+|<==>|==>|=~~=|=~=|==|!=|<=|>=|->|::|"
    r"\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]"
)
IDENT = re.compile(r"[a-zA-Z_]\w*\Z")
ASSIGN = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="}
BORROWS = {"borrow_mut", "borrow_mut_typed", "borrow_perm_mut", "get_mut", "tracked_borrow_mut"}
CONTEXT_FAMILIES = {
    "Thread": "thrd_mp", "Process": "prc_mp", "Container": "ctn_mp",
    "CpuSet": "cpu_set_mp", "Cpu": "cpu_arr", "Page": "pg_arr",
    "PageTable": "pt_mp", "Endpoint": "ep_mp",
}
TRACKED_OPERATIONS = {"tracked_insert", "tracked_remove", "tracked_swap", "tracked_take"}
DIRECT_CALLS = {"write_volatile", "tracked_swap"}
DIRECT_ROLES = {"direct-write", "direct-external-write", "tracked-direct"}
GENERIC_KERNEL_CONTAINERS = {
    "LockedMap": "locked_map.rs", "LockedArray": "lock_array.rs",
    "LockedArray2D": "lock_array_2d.rs", "TokenLock": "token_lock.rs",
    "UnLockedMap": "unlocked_map.rs",
}
LOCK_PERMISSION_SOURCES = {
    "src/proc/scheduler_lock_t.rs": {"sched_mp"},
    "src/cpu/cpu_offline_flags_lock_t.rs": {"cpu_offline_mp"},
    "src/allocator/page_allocator_lock_t.rs": {"allc_4k_mp", "allc_2m_mp", "allc_1g_mp"},
}
REVIEWED_EXTERNAL = {
    "src/cpu/cpu_op.rs": {"enter_step", "exit_step", "ipi_running_to_idle", "mark_idle_after_wake"},
    "src/cpu/cpu_tlb_def.rs": {"write_cr3_pcid"},
    "src/cpu/cpu_tlb_def/cpu_tlb_flush.rs": {
        "flush_remote_pcid", "flush_remote_va_range", "flush_local_va_range", "flush_all_local_pcids",
    },
    "src/cpu/atomic_pcid_cr3.rs": {"ipi_remote_running_to_idle_raw", "store"},
    "src/iommu/iotlb.rs": {"invalidate_domain", "invalidate_iotlb_domain"},
}

WHOLE = "<KernelK>"
TRANSITION = {"kernel_step_boundary_raw"}
WRAPPERS = {"Tracked", "Ghost", "Some", "Ok", "Err"}
READ_NAMES = {
    "view", "dom", "contains", "len", "index", "wf", "inv", "borrow", "get",
    "lock_id", "lock_id_by_key", "unwrap", "unwrap_or", "unwrap_or_else",
    "tracked_borrow", "remove_keys", "filter_keys",
}
MODES = {"spec", "proof"}
CONTRACT = {
    "requires", "ensures", "recommends", "decreases", "opens_invariants", "no_unwind",
    "returns",
}


def lex(source):
    values, offsets = [], []
    cursor = 0
    while match := TOKEN.search(source, cursor):
        word = match[0]
        cursor = match.end()
        if word.startswith("//"):
            continue
        if word == "/*":
            depth = 1
            while depth:
                comment = re.search(r"/\*|\*/", source[cursor:])
                if not comment:
                    raise ValueError("unterminated block comment")
                cursor += comment.end()
                depth += 1 if comment[0] == "/*" else -1
            continue
        if match.group("raw") is not None:
            close = '"' + match.group("raw")
            cursor = source.index(close, cursor) + len(close)
            word = "<literal>"
        elif word.startswith('"') or (word.startswith("'") and len(word) > 1):
            word = "<literal>"
        values.append(word)
        offsets.append(match.start())
    return values, offsets


def split_parameters(tokens):
    stack = []
    start = 0
    for i, word in enumerate(tokens):
        if word in ("(", "[", "<", "{"):
            stack.append(word)
        elif word in (")", "]", ">", "}") and stack:
            stack.pop()
        elif word == "," and not stack:
            yield tokens[start:i]
            start = i + 1
    yield tokens[start:]


def mut_reference(tokens):
    for i, word in enumerate(tokens):
        if word != "&":
            continue
        after = i + 1
        if tokens[after:after+1] == ["'"]:
            after += 2
        if tokens[after:after+1] == ["mut"]:
            return after + 1
    return None


@dataclass
class Function:
    file: object
    name: str
    index: int
    body: int
    end: int
    mode: str
    owner: list
    params: list
    ret: list
    ensures: list

    def location(self):
        return self.file.location(self.index)

    def mutable_self(self):
        if not self.params:
            return False
        first = self.params[0]
        position = mut_reference(first)
        return position is not None and first[position:position+1] == ["self"]

    def kind(self):
        if not self.ensures:
            return "no-ensures"
        named, inline = [], False
        for clause in self.ensures:
            if not clause:
                continue
            match = re.match(r"^(?:(?:\w+ :: )*)(\w+_ensures) \(", " ".join(clause))
            if match:
                named.append(match[1])
            else:
                inline = True
        if not named:
            return "inline"
        return ("mixed:" if inline else "named:") + "+".join(dict.fromkeys(named))


class Source:
    def __init__(self, path):
        self.path = str(path)
        self.source = Path(path).read_text()
        self.t, self.offsets = lex(self.source)
        self.lines = [-1] + [match.start() for match in re.finditer("\n", self.source)]
        self.pair = {}
        stack = []
        for i, word in enumerate(self.t):
            if word in ("(", "[", "{"):
                stack.append(i)
            elif word in (")", "]", "}") and stack:
                start = stack.pop()
                self.pair[start] = i
                self.pair[i] = start
        impls = []
        for i, word in enumerate(self.t):
            if word != "impl" or self.t[i-1] in (":", "->"):
                continue
            start = i + 1
            while start < len(self.t) and self.t[start] not in ("{", ";", "}"):
                start += 1
            if self.t[start:start+1] == ["{"] and start in self.pair:
                impls.append((start, self.pair[start], self.t[i+1:start]))
        self.functions = []
        for i, word in enumerate(self.t):
            if word != "fn" or not IDENT.fullmatch(self.t[i+1]):
                continue
            at = i + 2
            while at < len(self.t) and self.t[at] not in ("(", ";", "{", "}"):
                at += 1
            if self.t[at:at+1] != ["("] or at not in self.pair:
                continue
            close = self.pair[at]
            j, cuts = close + 1, {}
            while j < len(self.t):
                item = self.t[j]
                if item in CONTRACT:
                    cuts[item] = j
                if item == "{":
                    end = self.pair.get(j, j)
                    if self.t[end+1:end+2] in ([","], ["&&&"], ["|||"], [")"], ["==>"],
                                                 ["else"], ["{"], ["ensures"], ["decreases"]):
                        j = end + 1
                        continue
                    break
                if item in (";", "}", "fn"):
                    break
                j = self.pair.get(j, j) + 1
            if self.t[j:j+1] not in (["{"], [";"]):
                continue
            clause = []
            if "ensures" in cuts:
                low = cuts["ensures"] + 1
                high = min([v for v in cuts.values() if v >= low] + [j])
                position = low
                while position < high:
                    if self.t[position] == ",":
                        clause.append(self.t[low:position])
                        low = position + 1
                    position = self.pair.get(position, position) + 1
                if low < high:
                    clause.append(self.t[low:high])
            owner = next((decl for start, end, decl in reversed(impls) if start < i < end), [])
            self.functions.append(Function(
                self, self.t[i+1], i, j, self.pair.get(j, j),
                self.t[i-1] if self.t[i-1] in MODES else "exec", owner,
                list(split_parameters(self.t[at+1:close])),
                self.t[close+1:min([j] + list(cuts.values()))], clause,
            ))

    def location(self, at):
        return f"{self.path}:{bisect.bisect_right(self.lines, self.offsets[at])}"

    def site(self, at):
        line = bisect.bisect_right(self.lines, self.offsets[at])
        column = self.offsets[at] - self.lines[line-1]
        return f"{self.path}:{line}:{column}"

    def expression(self, at):
        """Collect an arbitrarily deep postfix chain and surrounding reborrow."""
        t = self.t
        methods, projections = [], []
        j = at + 1
        while j < len(t):
            if t[j] == "[":
                j = self.pair.get(j, j) + 1
            elif t[j] == ")" and self.pair.get(j, j) < at:
                left = self.pair.get(j, j)
                if left and IDENT.fullmatch(t[left-1]) and t[left-1] not in WRAPPERS:
                    break
                j += 1
            elif t[j] == "." and j + 1 < len(t):
                label, method_at = t[j+1], j+1
                j += 2
                if t[j:j+2] == ["::", "<"]:
                    close = self.angle_close(j+1)
                    if close is not None:
                        j = close+1
                if t[j:j+1] == ["("]:
                    methods.append((label, method_at))
                    j = self.pair.get(j, j) + 1
                else:
                    projections.append(label)
            else:
                break
        left = at
        while left and t[left-1] in ("*", "mut", "&", "("):
            left -= 1
        tags = []
        if t[j:j+1] and t[j] in ASSIGN:
            tags.append("assignment")
        if mut_reference(t[left:at]) is not None:
            tags.append("explicit-mut")
        if any(borrow_name(method) for method, _ in methods):
            tags.append("mut-return")
        return tags, methods, projections, j

    def angle_close(self, start):
        depth = 0
        for i in range(start, len(self.t)):
            if self.t[i] == "<":
                depth += 1
            elif self.t[i] == ">":
                depth -= 1
                if depth == 0:
                    return i
            elif self.t[i] == ";":
                break
        return None

    def enclosing_call(self, at, floor):
        # Skip wrappers, control-flow punctuation and delimiters.
        excluded = WRAPPERS | {"if", "while", "match", "let", "return"}
        for left in range(at - 1, floor, -1):
            if self.t[left] != "(" or self.pair.get(left, -1) <= at or left == 0:
                continue
            name = self.t[left-1]
            if name == ">":
                depth = 0
                for j in range(left-1, floor, -1):
                    if self.t[j] == ">":
                        depth += 1
                    elif self.t[j] == "<":
                        depth -= 1
                        if not depth:
                            if self.t[j-1] == "::":
                                name = self.t[j-2]
                            break
            if IDENT.fullmatch(name) and name not in excluded:
                return name, left
        return "", -1


def borrow_name(name):
    return name in BORROWS or name.startswith("borrow_mut_") or name.startswith("borrow_") and name.endswith("_mut")


def is_read_projection(name):
    return name in READ_NAMES or name.startswith(("spec_", "view_", "is_", "has_", "dom_"))


def field_types():
    source = Path("src/kernel/kernel_k_define_spec.rs").read_text()
    fields = re.findall(r"^\s*pub (\w+): ([^\n,]+)", source.split("pub struct KernelK")[1].split("}")[0], re.M)
    types = defaultdict(set)
    for family, typename in fields:
        for token in re.findall(r"\w+", typename):
            if token[0].isupper() and token != "Tracked":
                types[token].add(family)
    return dict(fields), types


def seed(fn, types, receiver_types=None):
    # Generic container definitions enter through call resolution, not as
    # simultaneous instances of every family in the source-site scan.
    if receiver_types is None:
        receiver_types = types
    roots = {}
    if fn.mutable_self():
        for name in reversed(fn.owner):
            if name == "KernelK":
                roots["self"] = {WHOLE}
                break
            if name in receiver_types:
                roots["self"] = receiver_types[name]
                break
    for param in fn.params:
        if ":" not in param:
            continue
        colon = param.index(":")
        ref = mut_reference(param[colon+1:])
        if ref is None:
            continue
        suffix = param[colon+ref+1:]
        if not suffix:
            continue
        if suffix[0] == "KernelK":
            family = {WHOLE}
        elif suffix[0] in ("PointsTo", "LockObjPerm"):
            family = types.get(suffix[2], set()) if len(suffix) > 2 else set()
        else:
            family = types.get(suffix[0], set())
        names = [t for t in param[:colon] if IDENT.fullmatch(t) and t not in WRAPPERS | {"mut", "tracked", "ghost"}]
        if family and len(names) == 1:
            roots[names[0]] = family
    return roots


def resolve(families, fields, projections):
    if WHOLE in families and projections and projections[0] in fields:
        return (families - {WHOLE}) | {projections[0]}
    return families


def alias_roots(fn, roots, fields, returning_kernel):
    f, t = fn.file, fn.file.t
    origins, bindings = set(), set()
    for i in range(fn.body+1, fn.end):
        if t[i] != "let":
            continue
        j = i+1
        lhs = []
        while j < fn.end and t[j] not in ("=", ";", ":"):
            lhs.append(t[j])
            bindings.add(j)
            j += 1
        if t[j] != "=" or "ghost" in lhs:
            continue
        names = [word for word in lhs if IDENT.fullmatch(word)
                 and word not in WRAPPERS | {"mut", "tracked", "ghost"}]
        if len(names) != 1:
            continue
        rhs = j+1
        while t[rhs] in ("&", "mut", "*", "(") or t[rhs] in WRAPPERS:
            rhs += 1
        qualified = rhs
        while t[qualified+1:qualified+2] == ["::"]:
            qualified += 2
        if t[qualified] in returning_kernel and t[qualified+1:qualified+2] == ["("]:
            roots.setdefault(names[0], set()).add(WHOLE)
            continue
        if t[rhs] not in roots:
            continue
        tags, methods, projections, _ = f.expression(rhs)
        if (not methods and ("explicit-mut" in tags or not projections and t[j+1] == t[rhs])
                or methods and borrow_name(methods[-1][0])):
            families = resolve(roots[t[rhs]], fields, projections)
            if families:
                roots.setdefault(names[0], set()).update(families)
                origins.add(rhs)
    return origins, bindings


def collect(fn, names, fields, receiver_types, payload_types, returning_kernel):
    f, t = fn.file, fn.file.t
    roots = seed(fn, payload_types)
    if fn.mode == "spec":
        return
    origins, bindings = alias_roots(fn, roots, fields, returning_kernel)
    for i in range(fn.body+1, fn.end):
        if t[i:i+2] == ["update_lock_id", "("] and t[i-1] == ".":
            match = t[i+2:i+5]
            family = CONTEXT_FAMILIES.get(match[2], "<unmapped>") if len(match) == 3 and match[:2] == ["KernelObjId", "::"] else "<unmapped>"
            defs = [d for d in names.get("update_lock_id", []) if "LocalContext" in d.owner]
            yield (family, f.site(i), fn.name, fn.mode, "lock-id-bookkeeping", "update_lock_id",
                   "context-only", tuple(d.location() for d in defs), " ".join(t[i:i+12])), defs
        if i in bindings or t[i-1] in (".", "let", "fn") or t[i+1] == ":":
            continue
        related = []
        if t[i] in returning_kernel and t[i+1] == "(":
            close = f.pair.get(i+1, i+1)
            tags, methods, projections, end = f.expression(close)
            families = resolve({WHOLE}, fields, projections)
            related.append((i, t[i], "K-mutable-return", returning_kernel[t[i]]))
        elif t[i] in roots:
            tags, methods, projections, end = f.expression(i)
            families = resolve(roots[t[i]], fields, projections)
        else:
            continue
        if i in origins:
            tags.append("alias-source")
        call, _ = f.enclosing_call(i, fn.body)
        for name, at in methods:
            definitions = names.get(name, [])
            mdefs = [d for d in definitions if d.mutable_self() and d.mode != "spec"]
            kdefs = [d for d in mdefs if "KernelK" in d.owner]
            if is_read_projection(name):
                break
            if name in TRANSITION and WHOLE in families:
                related.append((at, name, "interleaving-boundary", kdefs))
            elif WHOLE in families and kdefs:
                related.append((at, name, "K-delegation", kdefs))
            elif borrow_name(name):
                preferred = [d for d in mdefs if families & set().union(*(receiver_types.get(word, set()) for word in d.owner))]
                # Tracked::borrow_mut on these fields is in vstd.
                if name == "borrow_mut" and any(fields.get(f, "").startswith("Tracked<") for f in families) and len(projections) == 1:
                    preferred = []
                    mdefs = []
                related.append((at, name, "mut-borrow", preferred or mdefs))
            elif mdefs:
                preferred = [d for d in mdefs if families & set().union(*(receiver_types.get(word, set()) for word in d.owner))]
                matches = preferred or mdefs
                role = "method-candidate" if len(matches) == 1 else "ambiguous-method"
                related.append((at, name, role, matches))
            elif name in TRACKED_OPERATIONS:
                related.append((at, name, "tracked-direct", []))
            elif not definitions:
                related.append((at, name, "unresolved-method", []))
        if "assignment" in tags and not any(is_read_projection(name) for name, _ in methods):
            related.append((i, "assignment", "direct-write", []))
        if call and ("explicit-mut" in tags or "mut-return" in tags or (not projections and not methods)):
            defs = [d for d in names.get(call, []) if d.mode != "spec" and
                    any(mut_reference(param) is not None for param in d.params)]
            if call in DIRECT_CALLS:
                related.append((i, call, "direct-external-write", []))
            elif defs or "explicit-mut" in tags or "mut-return" in tags:
                kind = "unresolved-consumer"
                if defs:
                    kind = "borrow-consumer" if "mut-return" in tags else (
                        "K-delegation" if WHOLE in families else "field-delegation"
                    )
                related.append((i, call, kind, defs))
        if tags and not related:
            role = "alias-reborrow" if i in origins else "unresolved-reborrow"
            related.append((i, "-", role, []))
        for at, name, kind, defs in related:
            for family in families:
                yield (
                    family, f.site(at), fn.name, fn.mode, kind, name,
                    ",".join(tags), tuple(d.location() for d in defs),
                    " ".join(t[i:min(end, i+36)]),
                ), defs


def primary_inventory(files, rows, receiver_types):
    """Keep leaf definitions, direct body owners and lifting APIs distinct."""
    direct_owners = defaultdict(set)
    for row in rows:
        if row[4] in DIRECT_ROLES:
            direct_owners[(row[1].rsplit(":", 2)[0], row[2])].add(row[0])
    observed = defaultdict(set)
    for row in rows:
        if row[4] in {"interleaving-boundary", "lock-id-bookkeeping", "K-delegation"}:
            continue
        for loc in row[7]:
            observed[loc].add(row[0])
    output = set()
    for source in files:
        for fn in source.functions:
            if fn.mode == "spec":
                continue
            families = set().union(*(receiver_types.get(word, set()) for word in fn.owner))
            observed_families = observed[fn.location()]
            direct_families = direct_owners[(source.path, fn.name)]
            primitive = set()
            if source.path in LOCK_PERMISSION_SOURCES and any(mut_reference(p) is not None for p in fn.params):
                primitive = LOCK_PERMISSION_SOURCES[source.path]
            if source.path == "src/locks/locked_points_to.rs" and any(mut_reference(p) is not None for p in fn.params):
                primitive = pointer_families(fn.name)
                if fn.name in {"take", "put", "update_ghost"}:
                    primitive &= {
                        row[0] for row in rows
                        if row[5] == fn.name and row[4] in {"method-candidate", "ambiguous-method"}
                    }
            if fn.name in REVIEWED_EXTERNAL.get(source.path, set()):
                primitive.update(families | {f for group in seed(fn, receiver_types).values() for f in group})
            for family in sorted(families | observed_families | direct_families | primitive):
                if family in primitive:
                    role = "permission-primitive" if source.path not in REVIEWED_EXTERNAL else "hardware-primitive"
                    if borrow_name(fn.name):
                        role = "permission-reborrow"
                elif family in direct_families:
                    role = "direct-body-owner"
                elif family in observed_families:
                    if fn.name == "remove_with_perm":
                        role = "domain-removal-requires-caller"
                    elif fn.name == "insert_with_perm":
                        role = "domain-insertion"
                    elif mut_reference(fn.ret) is not None:
                        role = "mutable-return"
                    elif any(source.path == "src/locks/" + file and owner in fn.owner
                             for owner, file in GENERIC_KERNEL_CONTAINERS.items()):
                        role = "container-lift"
                    else:
                        continue
                else:
                    continue
                output.add((family, fn.location(), fn.name, role, fn.kind()))
    return output


def pointer_families(name):
    no_kill_maps = {"pt_mp", "it_mp", "ep_mp", "pcid_allc_mp"}
    kill_maps = {"ctn_mp", "prc_mp", "thrd_mp", "cpu_set_mp"}
    if name in {"wlock", "wunlock"}:
        return no_kill_maps | {"irt"}
    if name in {"rlock", "runlock", "downgrade"}:
        return {"pt_mp"}
    if name in {"has_kill_state_rlock", "has_kill_state_rlock_unless_killed", "has_kill_state_runlock"}:
        return {"cpu_set_mp"}
    if "dynamic" in name:
        return {"ctn_mp"}
    if name == "mark_kill":
        return {"thrd_mp", "cpu_arr"}
    if name == "try_wlock_and_mark_kill":
        return {"prc_mp", "cpu_set_mp"}
    if name in {"wlock_unless_killed", "has_kill_state_wunlock"}:
        return kill_maps - {"ctn_mp"}
    if "array_cell" in name or name == "unkill":
        return {"pg_arr"} if name in {"wlock_array_cell", "wunlock_array_cell"} else {"cpu_arr"}
    if "object_minor" in name:
        return {"pcid_needflush"}
    if name in {"take", "put", "borrow_mut", "update_ghost"}:
        return no_kill_maps | kill_maps | {"cpu_arr", "pg_arr", "pcid_needflush", "irt"}
    return set()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", help="limit occurrence output to these files")
    args = parser.parse_args()
    tracked = subprocess.check_output(
        ["git", "ls-files", "--", "src/**/*.rs", "src/*.rs", "boot/**/*.rs", "crates/**/*.rs"],
        text=True,
    ).splitlines()
    paths = args.paths or tracked
    fields, types = field_types()
    receiver_types = defaultdict(set, {name: set(fam) for name, fam in types.items()})
    alias_source = Path("src/kernel/kernel_k_define_spec.rs").read_text()
    aliases = re.findall(r"\btype (\w+)(?:<[^;=]+>)?\s*=\s*(\w+)\b", alias_source)
    for path in ("src/proc/thread_def.rs", "src/proc/scheduler_def.rs", "src/cpu/cpu_offline_flags.rs",
                 "src/cpu/pcid_needflush.rs", "src/iommu/root_table.rs"):
        aliases += re.findall(r"\btype (\w+)(?:<[^;=]+>)?\s*=\s*(\w+)\b", Path(path).read_text())
    for alias, original in aliases:
        if alias in types:
            receiver_types[original].update(types[alias])
    receiver_types["AtomicPcidCr3"].add("cpu_hw_cr3_pcid")
    for receiver, family in (
        ("Thread", "thrd_mp"), ("Process", "prc_mp"), ("Container", "ctn_mp"),
        ("Endpoint", "ep_mp"), ("Scheduler", "sched_mp"), ("SchedulerShard", "sched_mp"),
        ("PcidAllocator", "pcid_allc_mp"), ("CpuSet", "cpu_set_mp"),
        ("PageTableBigLocked", "pt_mp"), ("PageTableHigher", "pt_mp"),
        ("PageTableLower", "pt_lower"),
        ("IommuTable", "it_mp"), ("IommuRootTable", "irt"), ("Cpu", "cpu_arr"),
        ("Page", "pg_arr"), ("PcidNeedFlush", "pcid_needflush"),
        ("CpuOfflineFlags", "cpu_offline_mp"), ("CpuOfflineFlag", "cpu_offline_mp"),
    ):
        receiver_types[receiver].add(family)
    for receiver in ("PageAllocator", "AllocatorCache", "AllocatorQuota", "AllocatorGlobalPool"):
        receiver_types[receiver].update(("allc_4k_mp", "allc_2m_mp", "allc_1g_mp"))
    payload_types = {name: fam for name, fam in receiver_types.items()
                     if name in types or name not in ("LockedMap", "UnLockedMap", "LockedArray", "LockedArray2D", "TokenLock", "Map")}
    files = [Source(path) for path in paths]
    names = defaultdict(list)
    for f in files:
        for fn in f.functions:
            names[fn.name].append(fn)
    returning_kernel = {
        name: [d for d in defs if mut_reference(d.ret) is not None and "KernelK" in d.ret]
        for name, defs in names.items()
    }
    returning_kernel = {name: defs for name, defs in returning_kernel.items() if defs}
    rows, candidates = set(), set()
    for f in files:
        for fn in f.functions:
            for row, defs in collect(fn, names, fields, receiver_types, payload_types, returning_kernel):
                rows.add(row)
                for d in defs:
                    candidates.add((row[0], d.location(), d.name, d.kind(), row[4]))
    print("# occurrence\tfamily\tsite\tfunction\tmode\trole\toperation\tevidence\tpossible-definitions\texpression")
    for row in sorted(rows, key=lambda row: (row[0], row[1].rsplit(":", 2)[0], *map(int, row[1].rsplit(":", 2)[1:]), row[2:])):
        print("occurrence", *row[:7], ",".join(row[7]), row[8], sep="\t")
    print("# candidate\tfamily\tdefinition\toperation\tcontract-shape\trole")
    for row in sorted(candidates):
        print("candidate", *row, sep="\t")
    primary = primary_inventory(files, rows, receiver_types)
    print("# operation\tfamily\tdefinition\tfunction\tboundary-role\tcontract-shape")
    for row in sorted(primary):
        print("operation", *row, sep="\t")
    print("# operation-total\tfamily\trole\tcontract-shape\tdistinct-definitions")
    operation_counts = Counter((r[0], r[3], r[4].split(":")[0]) for r in primary)
    for key, count in sorted(operation_counts.items()):
        print("operation-total", *key, count, sep="\t")
    print("# total\tfamily\trole\tdistinct-occurrence-rows")
    counts = Counter((row[0], row[4]) for row in rows)
    for key, count in sorted(counts.items()):
        print("total", *key, count, sep="\t")
    print("# fields with zero rows:", ", ".join(sorted(fields.keys() - {row[0] for row in rows})))
    print(f"Scanned {len(files)} files, {sum(len(f.functions) for f in files)} function definitions", file=sys.stderr)


if __name__ == "__main__":
    main()
