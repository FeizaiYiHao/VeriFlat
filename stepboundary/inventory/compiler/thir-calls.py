#!/usr/bin/env python3
"""Extract resolved runtime calls and typed mutable arguments from rustc THIR."""
import argparse
import csv
import re
import sys
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path

DEF = r"DefId\((\d+:\d+) ~ ([^)]+)\)"
OWNER = re.compile(rf"^{DEF}:$")
FN_DEF = re.compile(rf"^ty: FnDef\({DEF},")
SPAN = re.compile(r"^(.*?\.rs):(\d+):(\d+): (\d+):(\d+) \(#\d+\)$")
MUTABLE = re.compile(r"^&(?:'\{[^}]+\}|'\w+)?\s*mut\s|^\*mut\s")


@dataclass
class Argument:
    index: int
    ty: str = ""
    span: str = ""
    fields: list[str] = field(default_factory=list)


@dataclass
class Call:
    indent: int
    caller_id: str
    caller: str
    callee_id: str = ""
    callee: str = ""
    span: str = ""
    args_indent: int | None = None
    arg_indent: int | None = None
    args: list[Argument] = field(default_factory=list)
    event: str = "call"


@lru_cache(maxsize=512)
def read_lines(file: Path) -> list[str]:
    return file.read_text(encoding="utf-8").splitlines(keepends=True)


def source_fragment(span: str, checkout: Path) -> str:
    match = SPAN.fullmatch(span)
    if not match:
        return ""
    name, line, col, end_line, end_col = match.groups()
    try:
        lines = read_lines(checkout / name)
        start, finish = int(line) - 1, int(end_line) - 1
        selected = lines[start:finish + 1]
        if not selected:
            return ""
        selected[-1] = selected[-1][:int(end_col) - 1]
        selected[0] = selected[0][int(col) - 1:]
        return " ".join("".join(selected).split())
    except (OSError, IndexError, UnicodeError):
        return ""


def resolved_calls(lines, body_spans=False):
    stack = []
    owner_id, owner = "", ""
    in_body_header = False
    for raw in lines:
        value = raw.strip()
        if not value:
            continue
        owner_match = OWNER.fullmatch(value) if not raw[0].isspace() else None
        if owner_match:
            yield from reversed(stack)
            stack.clear()
            owner_id, owner = owner_match.groups()
            in_body_header = False
            continue
        if body_spans and raw.startswith("body:"):
            in_body_header = True
        elif in_body_header and raw.startswith("        span: "):
            yield Call(0, owner_id, owner, span=value[6:], event="body")
            in_body_header = False
        indent = len(raw) - len(raw.lstrip())
        while stack and indent <= stack[-1].indent:
            yield stack.pop()
        if stack:
            call = stack[-1]
            if indent == call.indent + 4:
                if match := FN_DEF.match(value):
                    call.callee_id, call.callee = match.groups()
                elif value.startswith("ty: "):
                    call.callee = value[4:]
                elif value.startswith("fn_span: "):
                    call.span = value[9:]
                elif value in ("args: [", "lhs:"):
                    call.args_indent = indent
                elif value == "rhs:":
                    call.args_indent = call.arg_indent = None
            if call.args_indent is not None and indent == call.args_indent + 4 and value == "Expr {":
                call.args.append(Argument(len(call.args)))
                call.arg_indent = indent
            if call.arg_indent is not None and indent > call.arg_indent:
                arg = call.args[-1]
                if indent == call.arg_indent + 4:
                    if value.startswith("ty: "):
                        arg.ty = value[4:]
                    elif value.startswith("span: "):
                        arg.span = value[6:]
                elif value.startswith("name: ") and value[6:].isdigit():
                    arg.fields.append(value[6:])
        if value in ("Call {", "Assign {", "AssignOp {"):
            event = "call" if value == "Call {" else "assignment"
            stack.append(Call(indent, owner_id, owner, event=event))
    yield from reversed(stack)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="rustc working directory for source spans")
    parser.add_argument("--mutable", action="store_true", help="only calls with a mutable argument")
    parser.add_argument("--body-spans", action="store_true", help="emit each THIR owner header span")
    parser.add_argument("--caller", help="filter caller DefPaths by regex")
    args = parser.parse_args()
    pattern = re.compile(args.caller) if args.caller else None
    output = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    output.writerow(["caller_def_id", "caller_def_path", "callee_def_id", "callee_def_path_or_call_type",
                     "call_span", "mutable_argument", "mutable_type", "mutable_span", "argument_source", "field_indices", "event"])
    direct = indirect = mutable = assignments = 0
    for call in resolved_calls(sys.stdin, body_spans=args.body_spans):
        if pattern and not pattern.search(call.caller):
            continue
        if call.event == "body":
            output.writerow([call.caller_id, call.caller, "", "", call.span, "", "", "", "", "", call.event])
            continue
        if call.event == "assignment":
            if call.args:
                arg = call.args[0]
                assignments += 1
                output.writerow([call.caller_id, call.caller, "", "", arg.span, arg.index,
                                 arg.ty, arg.span, source_fragment(arg.span, args.checkout),
                                 " ".join(arg.fields), call.event])
            continue
        direct += bool(call.callee_id)
        indirect += not call.callee_id
        arguments = [arg for arg in call.args if MUTABLE.match(arg.ty)]
        mutable += bool(arguments)
        leading = [call.caller_id, call.caller, call.callee_id, call.callee, call.span]
        for arg in arguments:
            output.writerow(leading + [arg.index, arg.ty, arg.span, source_fragment(arg.span, args.checkout), " ".join(arg.fields), call.event])
        if not arguments and not args.mutable:
            output.writerow(leading + ["", "", "", "", "", call.event])
    print(f"THIR calls: {direct} resolved, {indirect} indirect or unknown, {mutable} with mutable arguments, {assignments} assignments", file=sys.stderr)


if __name__ == "__main__":
    main()
