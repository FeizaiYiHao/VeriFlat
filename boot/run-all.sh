#!/usr/bin/env bash
# Boots dom0's self-test (boot/run.sh) in every boot variant, one after the other, and reports which passed. Each boot passes only
# when boot/run.sh does (QEMU status 1 and the guest-log check of tools/check-dom0-log.sh, with the skips that variant's
# configuration implies, so a variant that should run a test cannot skip it silently).
#
# Usage: boot/run-all.sh [variant...]   (default: every required variant; `boot/run-all.sh --list` prints them)
# BOOT_LOCK=path runs each boot under `flock path` (one QEMU at a time on a shared machine); LOG_DIR=dir (default
# target/run-all-<date>) keeps each boot's guest log as dir/<variant>.log and its build and QEMU output as dir/<variant>.out.
# Exit status 0 when every chosen required variant passed, 1 otherwise; known-failing variants are reported, not counted.
#
# The variants, and why the default boot does not cover them:
#   smp4, smp4-again  SMP 4, the default boot, twice (the handoff set).
#   smp16             SMP 16: more CPUs for the kill stress and the TLB tests.
#   high-bar          SMP 4 with QEMU ivshmem, whose 2 GiB BAR2 SeaBIOS places above 4 GiB: dom0's io_high_bar check and the
#                     map_pci_bar_2m / unmap_pci_bar_2m syscalls run only when a BAR holds a whole 2M chunk, and edu's 1 MiB BAR0
#                     does not; the backing memory costs the host 2 GiB more, so the default boot leaves the device out.
#   xsaveopt          SMP 4 with `-append fp_save=xsaveopt`: every CPU saves the extended registers with `xsaveopt` although the
#                     host has `xsavec` (the path of a pre-XSAVEC CPU's fp_save choice, otherwise reached only on such a CPU).
#   xsaveopt-smp16    the same at SMP 16.
#   no-xsavec         SMP 4 on a CPU model without `xsavec` (`-cpu host,+invtsc,-xsavec`): the kernel picks `xsaveopt` itself.
#   no-1g             SMP 4 on a CPU model without pdpe1gb and a kernel built without the free 1G block: the six 1G syscalls
#                     must be skipped (on this host the default boot runs them; a host without pdpe1gb would skip them there).
#   nmi-storm         the `no-timer` kernel at SMP 4 with NMI_STORM=1 (test feature `nmi-storm` of kernel and dom0): every
#                     wake-up IPI is followed, after a random delay, by a flush NMI to its target, and dom0's `halt_wake` runs
#                     10000 online/offline cycles of CPUs 1-3; without ticks a wake-up lost at a halt hangs the boot. Under KVM no
#                     NMI lands between the `sti` and the `hlt` (KVM waits for the STI shadow to end), so the exit line counts
#                     no skipped halt there; the variant checks that NMIs around halts lose no wake-up.
#   no-timer          known failing: the `no-timer` kernel at SMP 4. dom0 skips orphan_pull and kill_stress there, but an
#                     offline request sends no IPI, so its waits for an idle CPU to go Off time out (README, Known limitations).
# orphan_pull runs in every timer boot (it is skipped only without ticks, in no-timer); the 1G syscalls run in every boot on a
# host with pdpe1gb.
set -uo pipefail
cd "$(dirname "$0")"

IVSHMEM="-object memory-backend-ram,id=hm,size=2G -device ivshmem-plain,memdev=hm"
# name | environment | QEMU arguments | required (1) or known failing (0) | text the guest log must contain (the variant took effect)
VARIANTS=(
    "smp4|SMP=4||1|self-test: kill_stress ok"
    "smp4-again|SMP=4||1|self-test: kill_stress ok"
    "smp16|SMP=16||1|CPU 15 is online"
    "high-bar|SMP=4|$IVSHMEM|1|self-test: io_high_bar ok"
    "xsaveopt|SMP=4|-append fp_save=xsaveopt|1|saved with xsaveopt"
    "xsaveopt-smp16|SMP=16|-append fp_save=xsaveopt|1|saved with xsaveopt"
    "no-xsavec|SMP=4|-cpu host,+invtsc,-xsavec|1|saved with xsaveopt"
    "no-1g|SMP=4 VERIFLAT_BOOT_1G_BLOCKS=0|-cpu host,+invtsc,-pdpe1gb|1|self-test: mmap_1g skipped"
    "no-timer|SMP=4 NO_TIMER=1 BOOT_TIMEOUT=120||0|self-test: kill_stress skipped"
    "nmi-storm|SMP=4 NO_TIMER=1 NMI_STORM=1||1|nmi-storm: flush NMIs after wake-up IPIs"
)

if [ "${1:-}" = --list ]; then
    for v in "${VARIANTS[@]}"; do
        IFS='|' read -r name env args required expect <<< "$v"
        printf '%-16s %-8s %s %s\n' "$name" "$([ "$required" = 1 ] && echo required || echo known-fail)" "$env" "$args"
    done
    exit 0
fi

chosen=("$@")
LOG_DIR=${LOG_DIR:-target/run-all-$(date +%Y%m%d-%H%M%S)}
mkdir -p "$LOG_DIR"
LOG_DIR=$(cd "$LOG_DIR" && pwd)
failed=0
summary=()
for v in "${VARIANTS[@]}"; do
    IFS='|' read -r name env args required expect <<< "$v"
    if [ ${#chosen[@]} -gt 0 ]; then
        [[ " ${chosen[*]} " == *" $name "* ]] || continue
    elif [ "$required" != 1 ]; then
        continue
    fi
    lock=()
    [ -z "${BOOT_LOCK:-}" ] || lock=(flock "$BOOT_LOCK")
    start=$(date +%s)
    # shellcheck disable=SC2086
    "${lock[@]}" env $env BOOT_LOG="$LOG_DIR/$name.log" ./run.sh $args > "$LOG_DIR/$name.out" 2>&1 < /dev/null
    status=$?
    seconds=$(( $(date +%s) - start ))
    check=$(grep -a '^check-dom0-log: passed' "$LOG_DIR/$name.out" | sed 's/^check-dom0-log: passed: //')
    if [ "$status" = 1 ] && ! grep -aqF "$expect" "$LOG_DIR/$name.log"; then
        result="FAILED: the guest log lacks \"$expect\", so the variant did not take effect"
        [ "$required" != 1 ] || failed=1
    elif [ "$status" = 1 ]; then
        result="passed ($check)"
    else
        result="FAILED, status $status: $(grep -a 'check-dom0-log:\|ERROR\|boot/run.sh:' "$LOG_DIR/$name.out" | head -3 | tr '\n' ' ')"
        [ "$required" != 1 ] || failed=1
    fi
    [ "$required" = 1 ] || result="$result [known failing, not counted]"
    summary+=("$(printf '%-16s %4ss  %s' "$name" "$seconds" "$result")")
    echo "${summary[-1]}"
done
echo "run-all: logs in $LOG_DIR"
exit $failed
