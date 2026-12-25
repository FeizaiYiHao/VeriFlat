#!/usr/bin/env bash
# Checks the guest log of a boot of dom0's self-test (boot/dom0) against the plan dom0 logs first, boot/run.sh runs it after
# every boot that QEMU ends with status 1 (dom0 passed).
#
# Usage: boot/tools/check-dom0-log.sh <log> [name...]: the names are the planned syscalls and checks that this boot's
# configuration cannot run, which must be skipped, and the only ones that may be (boot/run.sh derives them).
#
# The log passes when:
# - dom0 logged its plan (`self-test plan: <names...>` lines, then `self-test plan: end (<n> names)` with n the number of names);
# - every planned name has exactly one `self-test: <name> ok` line or exactly one `self-test: <name> skipped: <reason>` line, not
#   both, and no name outside the plan has either;
# - the skipped names are exactly the names given;
# - no line reports an error: a kernel `ERROR` line (panics included), a dom0 `ERROR:` line, a `panic`, or a wait that `timed out`;
# - `dom0 self-test passed` appears once, and when that line names the zombie threads the kernel must count, the kernel's exit
#   line (`zombie threads <n>`) counts at least that many.
# Exit status 0 when the log passes, 1 otherwise (each problem on its own line), 2 on a usage error.
set -euo pipefail

if [ $# -lt 1 ] || [ ! -f "$1" ]; then
    echo "usage: $0 <log> [name...]" >&2
    exit 2
fi
log=$1
shift

sed 's/\x1b\[[0-9;]*m//g' "$log" | tr -d '\r' | EXPECT_SKIP="$*" awk '
    BEGIN {
        n = split(ENVIRON["EXPECT_SKIP"], list, " ");
        for (i = 1; i <= n; i++) expect_skip[list[i]] = 1;
        problems = 0;
    }
    function problem(text) { print "check-dom0-log: " text; problems++; }
    /(^| )ERROR( |:)/ || /panic/ || /timed out/ { problem("error line: " $0); }
    {
        p = index($0, "self-test plan: ");
        if (p > 0) {
            rest = substr($0, p + 16);
            if (rest ~ /^end \([0-9]+ names\)$/) {
                plan_end++;
                sub(/^end \(/, "", rest); sub(/ names\)$/, "", rest);
                plan_count = rest + 0;
            } else {
                k = split(rest, words, " ");
                for (i = 1; i <= k; i++) {
                    if (words[i] in planned) problem("planned twice: " words[i]);
                    planned[words[i]] = 1; planned_n++;
                }
            }
            next;
        }
        p = index($0, "self-test: ");
        if (p > 0) {
            rest = substr($0, p + 11);
            if (match(rest, /^[^ ]+ ok( |$)/)) {
                name = rest; sub(/ ok( .*)?$/, "", name);
                ok[name]++;
            } else if (match(rest, /^[^ ]+ skipped: /)) {
                name = rest; sub(/ skipped: .*$/, "", name);
                skipped[name]++;
            }
        }
    }
    /dom0 self-test passed/ {
        passed++;
        if (match($0, /at least [0-9]+ zombie threads/)) {
            s = substr($0, RSTART, RLENGTH); gsub(/[^0-9]/, "", s); zombies_expected = s + 0;
        }
    }
    /exit\([0-9]+\): .*zombie threads [0-9]+/ {
        match($0, /zombie threads [0-9]+/);
        s = substr($0, RSTART, RLENGTH); gsub(/[^0-9]/, "", s); zombies_counted = s + 0; exit_line++;
    }
    END {
        if (plan_end != 1) problem("expected one plan end line, found " plan_end + 0);
        else if (plan_count != planned_n) problem("the plan names " planned_n + 0 " names, its end line says " plan_count);
        for (name in planned) {
            o = (name in ok) ? ok[name] : 0;
            k = (name in skipped) ? skipped[name] : 0;
            if (o > 0 && k > 0) problem(name ": both ok and skipped");
            else if (o + k == 0) problem(name ": neither ok nor skipped");
            else if (o + k > 1) problem(name ": reported " o + k " times");
            if (k > 0 && !(name in expect_skip)) problem(name ": skipped, which this boot must run");
            if (o > 0 && (name in expect_skip)) problem(name ": ran, which this boot must skip");
        }
        for (name in expect_skip) if (!(name in planned)) problem(name ": expected to be skipped but not planned");
        for (name in ok) if (!(name in planned)) problem(name ": ok line for a name outside the plan");
        for (name in skipped) if (!(name in planned)) problem(name ": skip line for a name outside the plan");
        if (passed != 1) problem("expected one \"dom0 self-test passed\" line, found " passed + 0);
        if (exit_line != 1) problem("expected one kernel exit line with a zombie count, found " exit_line + 0);
        else if (zombies_counted < zombies_expected) problem("the kernel counted " zombies_counted " zombie threads, dom0 expects at least " zombies_expected);
        nok = 0; for (name in ok) nok++;
        nskip = 0; for (name in skipped) nskip++;
        if (problems == 0) {
            printf "check-dom0-log: passed: %d planned, %d ok, %d skipped", planned_n, nok, nskip;
            if (nskip > 0) { printf " ("; sep = ""; for (name in skipped) { printf "%s%s", sep, name; sep = " "; } printf ")"; }
            printf ", zombie threads %d (at least %d expected)\n", zombies_counted, zombies_expected;
        }
        exit problems > 0 ? 1 : 0;
    }
'
