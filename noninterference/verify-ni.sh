#!/usr/bin/env bash
# Verify the noninterference workspace: the user-projection facts crate and the
# noninterference crate. Kernel dependencies are compiled for their
# exported specifications but not reverified; verify them with the kernel's
# own scripts.

set -euo pipefail

CURRENT_DIR="$(cd "$(dirname "$0")" >/dev/null 2>&1 && pwd)"
REPO_DIR="$(dirname "$CURRENT_DIR")"
CARGO_VERUS_BIN="$REPO_DIR/verus/source/target-verus/release/cargo-verus"
COUNTER_DIR="$REPO_DIR/.verus-log"
COUNTER_FILE="$COUNTER_DIR/verify-count"
COUNTER_LOCK="$COUNTER_DIR/verify-count.lock"
# All five theorem scripts share one Cargo target directory, so vstd and the kernel crates are built once for all of
# them. Cargo's fingerprints (file content, the Verus arguments of each crate, and the imported .vir files) rebuild a
# crate, and every crate that imports it, whenever its sources change. Override with VERIFLAT_THEOREM_TARGET_DIR.
TARGET_DIR="${VERIFLAT_THEOREM_TARGET_DIR:-$REPO_DIR/target/theorems}"

if [[ ! -x "$CARGO_VERUS_BIN" ]]; then
    printf 'verify-ni.sh: Cargo-Verus binary is not executable: %s\n' "$CARGO_VERUS_BIN" >&2
    exit 127
fi

export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-1.99.1-x86_64-unknown-linux-gnu}"
export PATH="$HOME/.cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
# -Zthreads parallelizes rustc type checking and borrow checking, as in verify.sh (kernel_core builds in 42 s instead
# of 56 s); Cargo's own rustc probe accepts it only with RUSTC_BOOTSTRAP, which Cargo-Verus sets for the build anyway.
export RUSTC_BOOTSTRAP=1
export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-Zthreads=8"

mkdir -p "$COUNTER_DIR"
exec 9>"$COUNTER_LOCK"
flock 9
run_count=0
if [[ -f "$COUNTER_FILE" ]]; then
    read -r run_count < "$COUNTER_FILE"
fi
if [[ ! "$run_count" =~ ^[0-9]+$ ]]; then
    printf 'verify-ni.sh: invalid counter in %s: %q\n' "$COUNTER_FILE" "$run_count" >&2
    exit 2
fi
run_count=$((run_count + 1))
counter_tmp="$COUNTER_FILE.$$"
printf '%s\n' "$run_count" > "$counter_tmp"
mv "$counter_tmp" "$COUNTER_FILE"
flock -u 9

printf 'verification run #%s (noninterference)\n' "$run_count" >&2

cd "$CURRENT_DIR"
"$CARGO_VERUS_BIN" focus --workspace --target-dir "$TARGET_DIR" -j 8 -- --num-threads 32 --time "$@"
