#!/usr/bin/env bash
set -euo pipefail
if (( $# < 2 || $# > 3 )); then
    printf 'Usage: %s FEATURE_WORKTREE COMPACT_REPORT_DIR [MAIN_WORKTREE]\n' "${0##*/}" >&2
    exit 2
fi
tools="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
checkout="$(cd -- "$1" && pwd -P)"
output="$2"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-$(sed -n 's/^channel *= *"\([^"]*\)"$/\1/p' "$checkout/verus/rust-toolchain.toml")}"
export STEPBOUNDARY_AUDIT_TARGET="${STEPBOUNDARY_AUDIT_TARGET:-$checkout/target/stepboundary-callgraph/monolith}"
export STEPBOUNDARY_BOOT_AUDIT_TARGET="${STEPBOUNDARY_BOOT_AUDIT_TARGET:-$checkout/target/stepboundary-callgraph/boot}"
export BOOT_THIR_TARGET="${BOOT_THIR_TARGET:-$(rustc -vV | sed -n 's/^host: //p')}"
if ! command -v nasm >/dev/null; then
    printf 'NASM is required by boot/kernel/build.rs. Add it to PATH and retry.\n' >&2
    exit 127
fi
scratch="$(mktemp -d)"
export PYTHONDONTWRITEBYTECODE=1
trap 'rm -rf -- "$scratch"' EXIT
python3 "$tools/../audit-lexical.py" "$checkout" "$scratch/lexical" >"$scratch/lexical.log"
STEPBOUNDARY_THIR_BODY_SPANS=1 "$tools/audit-calls.sh" "$checkout" "$scratch" VeriFlat
if ! "$tools/emit-boot-thir.sh" "$checkout" 2>"$scratch/boot.err" |
    python3 "$tools/thir-calls.py" "$checkout/boot" --body-spans >"$scratch/boot.tsv"; then
    grep -m 8 -E "^error|^Caused by" "$scratch/boot.err" >&2 || tail -n 20 "$scratch/boot.err" >&2
    exit 1
fi
python3 "$tools/check-cr3-edge.py" "$scratch/VeriFlat.tsv"
python3 "$tools/report-calls.py" "$checkout" "$scratch/VeriFlat.tsv" "$scratch/boot.tsv" "$output" \
    --lexical-dir "$scratch/lexical" --rustc-version "$(rustc --version)" --boot-thir-target "$BOOT_THIR_TARGET"

summary_args=()
if (( $# == 3 )); then
    python3 "$tools/../audit-lexical.py" "$3" "$scratch/main-lexical" >"$scratch/main-lexical.log"
    summary_args+=(--main-lexical "$scratch/main-lexical")
fi
python3 "$tools/summarize-obligations.py" "$output" "$scratch/lexical" "${summary_args[@]}"
python3 "$tools/test-audit.py" "$output"
