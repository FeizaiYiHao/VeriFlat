#!/usr/bin/env bash
set -euo pipefail
if (( $# == 0 )); then
    printf 'Usage: %s WORKTREE\n' "${0##*/}" >&2
    exit 2
fi
kernel_dir="$(cd -- "$1" && pwd -P)"
export PATH="$HOME/.cargo/bin:$PATH"
cache_dir="${STEPBOUNDARY_BOOT_AUDIT_TARGET:-$kernel_dir/target/stepboundary-callgraph/boot}"
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-$(sed -n 's/^channel *= *"\([^"]*\)"$/\1/p' "$kernel_dir/verus/rust-toolchain.toml")}"
host="$(rustc -vV | sed -n 's/^host: //p')"
cd -- "$kernel_dir/boot"
CARGO_PROFILE_DEV_PANIC=abort cargo rustc --locked  -p kernel --bin kernel \
    --target "${BOOT_THIR_TARGET:-$host}" --target-dir "$cache_dir" -- -Zunpretty=thir-tree
