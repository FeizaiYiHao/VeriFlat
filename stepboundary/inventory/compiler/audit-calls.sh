#!/usr/bin/env bash
set -euo pipefail
audit_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
if (( $# < 2 )); then
    printf 'Usage: %s KERNEL_CHECKOUT OUTPUT_DIR [PACKAGE ...]\n' "${0##*/}" >&2
    exit 2
fi
kernel_dir="$(cd -- "$1" && pwd -P)"
mkdir -p -- "$2"
output_dir="$(cd -- "$2" && pwd -P)"
shift 2

export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-$(sed -n 's/^channel *= *"\([^"]*\)"$/\1/p' "$kernel_dir/verus/rust-toolchain.toml")}"
if (( $# == 0 )); then
    packages="$(cd -- "$kernel_dir" && cargo metadata --format-version 1 --no-deps | python3 -c '
import json
import sys
metadata = json.load(sys.stdin)
members = set(metadata["workspace_members"])
for package in metadata["packages"]:
    if package["id"] in members and package["name"] != "VeriFlat":
        print(package["name"])
')"
    mapfile -t selected <<< "$packages"
else
    selected=("$@")
fi

diagnostics="$(mktemp "$output_dir/.compiler-diagnostics.XXXXXXXX")"
trap 'rm -f -- "$diagnostics"' EXIT
failed=()
options=()
if [[ "${STEPBOUNDARY_THIR_BODY_SPANS:-0}" == 1 ]]; then
    options+=(--body-spans)
fi
for package in "${selected[@]}"; do
    if [[ ! "$package" =~ ^[a-zA-Z0-9_-]+$ ]]; then
        printf 'Invalid package name: %s\n' "$package" >&2
        exit 2
    fi
    printf '%s: ' "$package" >&2
    if ! "$audit_dir/emit-thir.sh" "$kernel_dir" "$package" 2>"$diagnostics" |
        python3 "$audit_dir/thir-calls.py" "$kernel_dir" "${options[@]}" >"$output_dir/$package.tsv"; then
        grep -m 4 -E "^error" "$diagnostics" >&2 || tail -n 12 "$diagnostics" >&2
        rm -f -- "$output_dir/$package.tsv"
        failed+=("$package")
        continue
    fi
    if [[ $(wc -l <"$output_dir/$package.tsv") -le 1 ]]; then
        printf 'No call records produced for %s\n' "$package" >&2
        rm -f -- "$output_dir/$package.tsv"
        failed+=("$package")
    fi
done
if (( ${#failed[@]} )); then
    printf 'No compiler inventory for: %s\n' "${failed[*]}" >&2
    exit 1
fi
