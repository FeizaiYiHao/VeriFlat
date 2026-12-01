#!/usr/bin/env bash
set -euo pipefail
if (( $# == 0 )); then
    printf 'Usage: %s WORKTREE [PACKAGE]\n' "${0##*/}" >&2
    exit 2
fi
kernel_dir="$(cd -- "$1" && pwd -P)"
package="${2:-veriflat_kernel_core}"
export PATH="$HOME/.cargo/bin:$PATH"
cache_dir="${STEPBOUNDARY_AUDIT_TARGET:-$kernel_dir/target/stepboundary-callgraph/monolith}"
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-$(sed -n 's/^channel *= *"\([^"]*\)"$/\1/p' "$kernel_dir/verus/rust-toolchain.toml")}"
features=()
if [[ "$package" == VeriFlat ]]; then
    features=(--no-default-features)
fi
cd -- "$kernel_dir"
RUSTC_BOOTSTRAP=1 cargo rustc --locked --lib -p "$package" "${features[@]}" --target-dir "$cache_dir" -- -Zunpretty=thir-tree
