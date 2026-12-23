#!/usr/bin/env bash
# Verify the five theorem crates of branch `proofs` (noninterference with u_facts, liveness, usermem, deadlockfree,
# pagesafety) through their own scripts and print one summary. The kernel crates are built for their exported
# specifications, not reverified; the kernel monolith (`./verify.sh`) verifies them.
#
# The crates run in lanes. Each lane runs its scripts one after the other in one Cargo target directory, so vstd and
# the kernel crates are built once per lane; lane 0 uses the scripts' default directory `target/theorems`, which the
# scripts also use when run alone, and lane k > 0 uses `target/theorems-lane<k>`. Lanes run in parallel. Cargo's
# fingerprints decide what is rebuilt (see the scripts), so every crate is checked against the current sources.

set -uo pipefail

CURRENT_DIR="$(cd "$(dirname "$0")" >/dev/null 2>&1 && pwd)"
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-1.99.1-x86_64-unknown-linux-gnu}"
export PATH="$HOME/.cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

usage() {
    cat <<'EOF'
Usage: ./verify-theorems.sh [--jobs N] [--fresh] [-- VERUS_ARGS...]

  --jobs N   number of parallel lanes (1-3). Default: 3 when the machine has at least 48 hardware threads and
             56 GB of available memory, else 1. Three lanes peaked at about 26 GB on a 56-thread node, and each lane
             builds vstd and the kernel crates in its own directory.
               1 lane:  noninterference, liveness, usermem, deadlockfree, pagesafety
               2 lanes: liveness, deadlockfree, pagesafety | noninterference, usermem
               3 lanes: liveness, deadlockfree, pagesafety | noninterference | usermem
  --fresh    delete the theorem crates' own artifacts first, so every crate re-verifies and prints its results
             even when its sources are unchanged (vstd and the kernel crates are kept when they are current).
  VERUS_ARGS are passed to every script (for example --time-expanded).

A crate whose inputs are unchanged since its last green run in the same directory is a cached no-op: Cargo does not
rerun it and it prints no verification results; the summary marks it "cached". Use --fresh for a counted result.
EOF
}

jobs=""
fresh=0
verus_args=()
while (($# > 0)); do
    case "$1" in
        --jobs)
            (($# >= 2)) || { printf 'missing value after --jobs\n' >&2; exit 2; }
            jobs="$2"
            shift 2
            ;;
        --fresh)
            fresh=1
            shift
            ;;
        --)
            shift
            verus_args=("$@")
            break
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            printf 'unknown argument: %s\n' "$1" >&2
            usage >&2
            exit 2
            ;;
    esac
done

if [[ -z "$jobs" ]]; then
    threads="$(nproc)"
    mem_kb="$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)"
    if ((threads >= 48 && mem_kb >= 56 * 1024 * 1024)); then
        jobs=3
    else
        jobs=1
    fi
fi
if [[ ! "$jobs" =~ ^[1-3]$ ]]; then
    printf -- '--jobs must be 1, 2, or 3: %q\n' "$jobs" >&2
    exit 2
fi

declare -A script_of=(
    [noninterference]=noninterference/verify-ni.sh
    [liveness]=liveness/verify-liveness.sh
    [usermem]=usermem/verify-usermem.sh
    [deadlockfree]=deadlockfree/verify-deadlockfree.sh
    [pagesafety]=pagesafety/verify-pagesafety.sh
)
# Packages of each workspace that the script verifies (its roots), in the order they report.
declare -A roots_of=(
    [noninterference]="veriflat_u_facts veriflat_noninterference"
    [liveness]=veriflat_liveness
    [usermem]=veriflat_user_memory
    [deadlockfree]=veriflat_deadlockfree
    [pagesafety]=veriflat_pagesafety
)
case "$jobs" in
    1) lanes=("noninterference liveness usermem deadlockfree pagesafety") ;;
    2) lanes=("liveness deadlockfree pagesafety" "noninterference usermem") ;;
    3) lanes=("liveness deadlockfree pagesafety" "noninterference" "usermem") ;;
esac

seconds() {
    awk -v a="$1" -v b="$2" 'BEGIN { printf "%.0f", b - a }'
}

lane_dir() {
    if (($1 == 0)); then
        printf '%s\n' "$CURRENT_DIR/target/theorems"
    else
        printf '%s\n' "$CURRENT_DIR/target/theorems-lane$1"
    fi
}

# The five Cargo.lock files must pin the same registry crates (the proc-macro dependencies of vstd); otherwise vstd and
# the kernel crates get different artifact hashes per workspace and are built once per script again.
lock_versions() {
    awk '/^\[\[package\]\]/ {name = ""; version = ""} /^name = / {name = $3} /^version = / {version = $3}
         /^source = "registry/ {print name, version}' "$1" | sort
}
reference_lock="$(lock_versions "$CURRENT_DIR/noninterference/Cargo.lock")"
for crate in liveness usermem deadlockfree pagesafety; do
    if [[ "$(lock_versions "$CURRENT_DIR/$crate/Cargo.lock")" != "$reference_lock" ]]; then
        printf 'verify-theorems.sh: warning: %s/Cargo.lock pins other registry versions than noninterference/Cargo.lock;\n' \
            "$crate" >&2
        printf '  the kernel crates are then built separately for it (slower, not unsound)\n' >&2
    fi
done

log_dir="$(mktemp -d "${TMPDIR:-/tmp}/verify-theorems.XXXXXX")"
trap 'rm -rf "$log_dir"' EXIT

if ((fresh)); then
    for lane in "${!lanes[@]}"; do
        dir="$(lane_dir "$lane")/verus-partial"
        [[ -d "$dir" ]] || continue
        for crate in ${lanes[$lane]}; do
            clean_args=()
            for root in ${roots_of[$crate]}; do
                clean_args+=(-p "$root")
            done
            (cd "$CURRENT_DIR/$(dirname "${script_of[$crate]}")" &&
                cargo clean --quiet "${clean_args[@]}" --target-dir "$dir") || exit 2
        done
    done
fi

run_lane() {
    local lane="$1" crate start end status
    export VERIFLAT_THEOREM_TARGET_DIR
    VERIFLAT_THEOREM_TARGET_DIR="$(lane_dir "$lane")"
    for crate in ${lanes[$lane]}; do
        start="$EPOCHREALTIME"
        if ((jobs == 1)); then
            "$CURRENT_DIR/${script_of[$crate]}" "${verus_args[@]}" 2>&1 | tee "$log_dir/$crate.log"
        else
            "$CURRENT_DIR/${script_of[$crate]}" "${verus_args[@]}" 2>&1 | tee "$log_dir/$crate.log" |
                sed -u "s/^/[$crate] /"
        fi
        status="${PIPESTATUS[0]}"
        end="$EPOCHREALTIME"
        printf '%s %s %s\n' "$status" "$start" "$end" > "$log_dir/$crate.status"
    done
}

printf 'verify-theorems.sh: %s lane(s)\n' "$jobs" >&2
for lane in "${!lanes[@]}"; do
    printf '  lane %s (%s): %s\n' "$lane" "$(lane_dir "$lane")" "${lanes[$lane]}" >&2
done
all_start="$EPOCHREALTIME"
pids=()
for lane in "${!lanes[@]}"; do
    run_lane "$lane" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do
    wait "$pid"
done
all_end="$EPOCHREALTIME"

overall=0
printf '\ntheorem crates summary (%s lane(s), wall %s s)\n' "$jobs" "$(seconds "$all_start" "$all_end")"
printf '  %-16s %-8s %7s  %-6s  %s\n' crate status wall run results
for crate in noninterference liveness usermem deadlockfree pagesafety; do
    log="$log_dir/$crate.log"
    if [[ ! -f "$log_dir/$crate.status" ]]; then
        printf '  %-16s %-8s\n' "$crate" "not run"
        overall=1
        continue
    fi
    read -r status start end < "$log_dir/$crate.status"
    run="$(sed -n 's/^verification run #\([0-9]*\).*/#\1/p' "$log" | head -1)"
    # Name each results line after its package: the roots that Cargo checked in this run, in their report order.
    checked=()
    for root in ${roots_of[$crate]}; do
        if grep -q "Checking $root v" "$log"; then
            checked+=("$root")
        fi
    done
    results="$(awk -v names="${checked[*]}" -v nroots="$(wc -w <<< "${roots_of[$crate]}")" '
        BEGIN { nnames = split(names, name, " ") }
        /^verification results::/ { n = $3; e = $5; sub(",", "", n); res[++k] = n " verified, " e " errors" }
        /total smt-(init|run):/ { for (i = 2; i <= NF; i++) if ($i == "rlimit") r[k] += $(i - 1) }
        END {
            # --time prints the rlimit lines of a crate after its results line.
            for (i = 1; i <= k; i++) {
                if (nroots > 1 && nnames == k) res[i] = name[i] " " res[i]
                line = line sep res[i]; if (i in r) line = line sprintf(", rlimit %d", r[i]); sep = "; "
            }
            print line
        }' "$log")"
    if ((status != 0)); then
        label="FAILED"
        overall=1
    elif [[ -z "$results" ]]; then
        label="cached"
        results="no verification results: inputs unchanged since the last green run (use --fresh to re-verify)"
    else
        label="ok"
    fi
    if grep -q '^verification results::.* [1-9][0-9]* errors' "$log"; then
        label="FAILED"
        overall=1
    fi
    printf '  %-16s %-8s %6ss  %-6s  %s\n' "$crate" "$label" "$(seconds "$start" "$end")" "${run:--}" "$results"
    if [[ "$label" == FAILED ]]; then
        grep -E '^error' "$log" | head -5 | sed 's/^/      /'
    fi
done
exit "$overall"
