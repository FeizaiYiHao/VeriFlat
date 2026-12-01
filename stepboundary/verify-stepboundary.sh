#!/usr/bin/env bash
# Verify the stepboundary workspace. The kernel crates are compiled for their exported specifications but not
# reverified; verify them with their own scripts.

set -euo pipefail

CURRENT_DIR="$(cd "$(dirname "$0")" >/dev/null 2>&1 && pwd)"
REPO_DIR="$(dirname "$CURRENT_DIR")"
CARGO_VERUS_BIN="$REPO_DIR/verus/source/target-verus/release/cargo-verus"
COUNTER_DIR="$REPO_DIR/.verus-log"
COUNTER_FILE="$COUNTER_DIR/verify-count"
COUNTER_LOCK="$COUNTER_DIR/verify-count.lock"

if [[ ! -x "$CARGO_VERUS_BIN" ]]; then
    printf 'verify-stepboundary.sh: Cargo-Verus binary is not executable: %s\n' "$CARGO_VERUS_BIN" >&2
    exit 127
fi

export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-1.99.1-x86_64-unknown-linux-gnu}"
export PATH="$HOME/.cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

mkdir -p "$COUNTER_DIR"
exec 9>"$COUNTER_LOCK"
flock 9
run_count=0
if [[ -f "$COUNTER_FILE" ]]; then
    read -r run_count < "$COUNTER_FILE"
fi
if [[ ! "$run_count" =~ ^[0-9]+$ ]]; then
    printf 'verify-stepboundary.sh: invalid counter in %s: %q\n' "$COUNTER_FILE" "$run_count" >&2
    exit 2
fi
run_count=$((run_count + 1))
counter_tmp="$COUNTER_FILE.$$"
printf '%s\n' "$run_count" > "$counter_tmp"
mv "$counter_tmp" "$COUNTER_FILE"
flock -u 9

printf 'verification run #%s (%s/%s)\n' "$run_count" "$(hostname)" "${CURRENT_DIR##*/}" >&2

TARGET_DIR="${STEPBOUNDARY_TARGET_DIR:-$REPO_DIR/target/verus-theorems/${CURRENT_DIR##*/}}"
cd "$CURRENT_DIR"
"$CARGO_VERUS_BIN" focus --workspace --locked \
    --target-dir "$TARGET_DIR" -j 2 -- --num-threads 4 --time "$@"
