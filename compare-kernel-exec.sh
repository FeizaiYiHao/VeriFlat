#!/usr/bin/env bash
# Usage: ./compare-kernel-exec.sh [MAIN_REV [PROOFS_REV]]   (defaults: main and HEAD)
# Builds boot/'s kernel image from both revisions, one after the other, at the same temporary path, and compares the
# image sections byte for byte. Exit 0 when every executable section is equal; neither checkout is touched.

set -euo pipefail

REPO="$(cd "$(dirname "$0")" >/dev/null 2>&1 && pwd)"
MAIN_REV="${1:-main}"
PROOFS_REV="${2:-HEAD}"
PROFILE="${PROFILE:-release}"
# A fixed work path: the path is part of the build, and a different one changes code layout between runs.
WORK="${TMPDIR:-/tmp}/veriflat-exec-cmp"
exec 9> "$WORK.lock"
flock -n 9 || { echo "another compare-kernel-exec.sh run holds $WORK.lock" >&2; exit 3; }
rm -rf "$WORK"; mkdir -p "$WORK"
trap 'rm -rf "$WORK" "$WORK.lock"' EXIT

build() {
    # $1 = revision, $2 = output ELF. Both builds use the tree $WORK/tree and the target directory $WORK/target, so every
    # path the image embeds is the same; `verus` is the checkout's own submodule, linked in.
    rm -rf "$WORK/tree" "$WORK/target"
    mkdir -p "$WORK/tree"
    git -C "$REPO" archive --format=tar "$1" | tar -x -C "$WORK/tree"
    rmdir "$WORK/tree/verus" 2>/dev/null || true
    ln -s "$REPO/verus" "$WORK/tree/verus"
    if ! (cd "$WORK/tree/boot" && CARGO_TARGET_DIR="$WORK/target" cargo +1.99.1 build -q --profile "$PROFILE" -p kernel) > "$WORK/build.log" 2>&1; then
        cat "$WORK/build.log" >&2; echo "build of $1 failed" >&2; exit 2
    fi
    cp "$WORK/target/x86_64-unknown-none/$PROFILE/kernel" "$2"
}

# One line per section: name, type, flags (or -).
sections() {
    readelf -SW "$1" | sed -n 's/^ *\[ *[0-9]*\] *//p' | awk '$1 ~ /^\./ { f = ($7 ~ /^[A-Za-z]+$/) ? $7 : "-"; print $1, $2, f }'
}

# Section contents; objcopy cannot dump the symbol and string tables, so those are compared in readelf's rendering.
dump() {
    case "$3" in
        NOBITS) : > "$4" ;;
        SYMTAB) readelf -sW "$1" | tail -n +2 > "$4" ;;
        STRTAB) readelf -p "$2" "$1" | tail -n +2 > "$4" ;;
        *) objcopy --dump-section "$2=$4" "$1" "$WORK/scratch.o" ;;
    esac
}

build "$MAIN_REV" "$WORK/kernel.main"
build "$PROOFS_REV" "$WORK/kernel.proofs"
rm -rf "$WORK/tree" "$WORK/target"

status=0
printf 'main %s vs proofs %s (%s profile)\n' "$(git -C "$REPO" rev-parse --short "$MAIN_REV")" "$(git -C "$REPO" rev-parse --short "$PROOFS_REV")" "$PROFILE"
if ! diff <(sections "$WORK/kernel.main") <(sections "$WORK/kernel.proofs") > /dev/null; then
    echo "section headers differ (names, types, or flags)"; status=1
fi
while read -r name type flags; do
    dump "$WORK/kernel.main" "$name" "$type" "$WORK/a"; dump "$WORK/kernel.proofs" "$name" "$type" "$WORK/b"
    if [[ "$flags" == *X* ]]; then kind=exec; else kind=other; fi
    if cmp -s "$WORK/a" "$WORK/b"; then result=same; else result="DIFFERENT ($({ cmp -l "$WORK/a" "$WORK/b" 2>/dev/null || true; } | wc -l) bytes)"; fi
    printf '%-6s %-24s %-9s %10s bytes  %s\n' "$kind" "$name" "$flags" "$(stat -c %s "$WORK/a")" "$result"
    if [[ "$kind" == exec && "$result" != same ]]; then status=1; fi
done < <(sections "$WORK/kernel.main")
if (( status == 0 )); then echo "executable sections equal"; else echo "executable sections DIFFER"; fi
exit "$status"
