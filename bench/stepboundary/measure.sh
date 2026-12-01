#!/usr/bin/env bash
# Run a cold theorem verification and report time per family and per function.
set -euo pipefail
if (( $# != 1 )); then
    echo "Usage: measure.sh PROOF_WORKTREE" >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
proof=$(cd -- "$1" && pwd)
test -x "$proof/stepboundary/verify-stepboundary.sh"
run_dir=$(mktemp -d -- "${TMPDIR:-/tmp}/stepboundary-bench.XXXXXXXX")
trap 'rm -rf -- "$run_dir"' EXIT
echo "Proof commit $(git -C "$proof" rev-parse HEAD)" >&2
verify_status=0
STEPBOUNDARY_TARGET_DIR="$run_dir/target" "$proof/stepboundary/verify-stepboundary.sh" --time-expanded --output-json >"$run_dir/raw.json" || verify_status=$?

report_status=0
if python3 "$here/normalize-verus-json.py" < "$run_dir/raw.json" > "$run_dir/timing.json"; then
    module_status=0
    function_status=0
    python3 "$proof/smt_parse.py" --modules "$run_dir/timing.json" || module_status=$?
    python3 "$proof/smt_parse.py" "$run_dir/timing.json" || function_status=$?
    report_status=$(( module_status != 0 ? module_status : function_status ))
else
    report_status=$?
fi
(( verify_status == 0 )) || exit "$verify_status"
exit "$report_status"
