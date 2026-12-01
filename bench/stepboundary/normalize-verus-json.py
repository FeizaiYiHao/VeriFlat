"""Adapt the pinned Verus status fields to the timing reporter's schema."""

import json
import sys


def main() -> int:
    try:
        report = json.load(sys.stdin)
        status = report["verification-results"]
        flags = ("encountered-error", "encountered-vir-error")
        if any(key in status for key in flags):
            errors = [status[key] for key in flags]
            if not all(isinstance(flag, bool) for flag in errors):
                raise ValueError("Verus error flags must be Boolean")
            status["success"] = not any(errors)
        elif not isinstance(status.get("success"), bool):
            raise ValueError("missing Verus verification status")
    except (KeyError, TypeError, ValueError) as exc:
        print(f"timing report unavailable: {exc}", file=sys.stderr)
        return 2

    modules = report.get("times-ms", {}).get("smt", {}).get("smt-run-module-times", [])
    for module in modules:
        functions = module.get("function-breakdown", [])
        if functions and "success" not in module:
            module["success"] = all(function.get("success", True) for function in functions)

    json.dump(report, sys.stdout)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
