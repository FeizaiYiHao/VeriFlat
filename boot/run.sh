#!/usr/bin/env bash
# Boots VeriFlat under QEMU: aloader (multiboot) loads the kernel and dom0 from a jumbo initrd
# (kernel ELF followed by dom0 ELF). dom0 reports its result through isa-debug-exit, so QEMU
# exits with status (code << 1) | 1: 1 means dom0 passed.
#
# Usage: boot/run.sh [extra qemu args...]
# NO_TIMER=1 builds the kernel with feature `no-timer` (no scheduling tick). dom0's self-test skips its orphan_pull and
# kill_stress checks without ticks, but an idle, halted cpu then wakes only at some other interrupt and an offline request
# sends no IPI, so its waits for such a cpu to go Off time out: the self-test fails in this build (README.md, Known
# limitations).
# NMI_STORM=1 (test only) builds the kernel and dom0 with feature `nmi-storm`: every wake-up IPI is followed, after a random
# delay, by a flush NMI to its target, and dom0's `halt_wake` check runs 10000 online/offline cycles instead of 20; with
# NO_TIMER=1 a wake-up lost at a halt hangs the boot (boot/run-all.sh variant `nmi-storm`).
# VERIFLAT_BOOT_2M_BLOCKS=n (default 4) sets the free 2M blocks of the kernel build, the root container's 2M quota;
# VERIFLAT_BOOT_1G_BLOCKS=0|1 (default 1) sets the free 1G block [1 GiB, 2 GiB) of the kernel build, the root container's
# 1G quota (0 without CPUID pdpe1gb). The page array covers [0, 4 GiB); `-m 2304` is RAM, the rest stays Unavailable,
# BAR pages included: device memory is described by the PCI table's BAR slots, not by the page array.
# Devices: `intel-iommu` (VT-d, required), `edu` (IOMMU self-test), and an NVMe controller behind the PCIe root port
# rp1 (`-device pcie-root-port,id=rp1,chassis=1 -drive file=$OUT/nvme.img,if=none,id=nvm,format=raw
# -device nvme,drive=nvm,serial=veriflat0,bus=rp1`), as an SSD sits on a real server, so every boot takes the loader
# across a PCI-to-PCI bridge; it is backed by a 64 MiB sparse raw image created once in the build output directory.
# The loader reports every assigned memory BAR, above 4 GiB too, and maps none: dom0 maps BAR pages of functions it
# owns with map_pci_bar_4k/2m. A high BAR for a test: append
# `-object memory-backend-ram,id=hm,size=2G -device ivshmem-plain,memdev=hm` (SeaBIOS places the 2 GiB BAR2 above
# 4 GiB); dom0's `io_high_bar` check then claims ivshmem, maps two 2M chunks of BAR2 with map_pci_bar_2m, and writes
# and reads them.
# `+invtsc` makes the TSC rate known to QEMU, which then reports it in the hypervisor leaf 4000_0010H.
# NVME_BLOCK_SIZE=4096 (default 512) formats the emulated NVMe namespace with that logical block size.
# `-append fp_save=xsaveopt` (test only) makes every CPU save the extended registers with `xsaveopt` even where `xsavec` exists.
#
# The result: QEMU's exit status alone does not pass a boot. After status 1, tools/check-dom0-log.sh checks the guest log against
# the plan dom0 logs first (every syscall and named check of boot/dom0/src/main.rs): each planned name reports `ok` once or
# `skipped` once, the skipped names are exactly those this configuration cannot run (below), no line reports an error (a kernel or
# dom0 ERROR line, a panic, a wait that timed out), and the kernel counts at least the zombie threads dom0 says it produced.
# The names to skip follow from the configuration, unless EXPECT_SKIP="name ..." gives them: the 2M BAR syscalls and io_high_bar
# without an `ivshmem` device among the arguments; the six 1G syscalls with VERIFLAT_BOOT_1G_BLOCKS=0, with `-pdpe1gb` among the
# arguments, or under KVM on a host CPU without pdpe1gb; orphan_pull and kill_stress with NO_TIMER=1.
# Exit status: 1 when the boot passed; QEMU's status when it is not 1 (3: dom0 failed, 9: kernel panic); 2 when a build check
# fails; 124 when the boot runs longer than BOOT_TIMEOUT seconds (default 900); 6 when QEMU exited with 1 but the log check failed.
# BOOT_LOG=path keeps the guest log there; otherwise it goes to a temporary file, kept (and named) only when the boot fails.
# boot/run-all.sh boots every variant (SMP 4 twice, SMP 16, the high BAR, fp_save=xsaveopt, a CPU without xsavec, one without
# pdpe1gb, and the known-failing no-timer kernel) and checks that each variant took effect.
set -euo pipefail
cd "$(dirname "$0")"

PROFILE=${PROFILE:-release}
BUILD_FEATURES=()
if [ -n "${NO_TIMER:-}" ]; then BUILD_FEATURES+=(--features kernel/no-timer); fi
if [ -n "${NMI_STORM:-}" ]; then BUILD_FEATURES+=(--features kernel/nmi-storm,dom0/nmi-storm); fi
cargo +1.99.1 build --profile "$PROFILE" -p aloader -p kernel -p dom0 "${BUILD_FEATURES[@]}"
OUT=target/x86_64-unknown-none/$PROFILE
# The kernel must stay soft-float: the run stops (exit status 2) when its ELF contains floating-point or vector code.
tools/check-kernel-soft-float.sh "$OUT/kernel"
# dom0's root thread uses no floating point: only its FP self-test's register routines may contain such code.
tools/check-dom0-fp-scope.sh "$OUT/dom0"

[ -f "$OUT/nvme.img" ] || qemu-img create -q -f raw "$OUT/nvme.img" 64M

JUMBO=$(mktemp --suffix=.veriflat-jumbo)
LOG=${BOOT_LOG:-$(mktemp --suffix=.veriflat-boot.log)}
KEEP_LOG=${BOOT_LOG:+1}
trap 'rm -f "$JUMBO"; [ -n "$KEEP_LOG" ] || rm -f "$LOG"' EXIT
cat "$OUT/kernel" "$OUT/dom0" > "$JUMBO"

if [ -n "${EXPECT_SKIP+set}" ]; then
    SKIP=($EXPECT_SKIP)
else
    SKIP=()
    [[ " $* " == *ivshmem* ]] || SKIP+=(map_pci_bar_2m unmap_pci_bar_2m io_high_bar)
    if [ "${VERIFLAT_BOOT_1G_BLOCKS:-1}" = 0 ] || [[ " $* " == *-pdpe1gb* ]] || { [ -w /dev/kvm ] && ! grep -qw pdpe1gb /proc/cpuinfo; }; then
        SKIP+=(alloc_quota_1g alloc_thread_quota_1g return_quota_1g return_thread_quota_1g mmap_1g unmap_1g)
    fi
    [ -z "${NO_TIMER:-}" ] || SKIP+=(orphan_pull kill_stress)
fi

if [ -w /dev/kvm ]; then
    ACCEL=(-enable-kvm -cpu host,+invtsc -machine q35,kernel_irqchip=split)
else
    echo "warning: /dev/kvm not writable, falling back to TCG" >&2
    ACCEL=(-cpu max,+pcid -machine q35)
fi

set +e
timeout --foreground "${BOOT_TIMEOUT:-900}" qemu-system-x86_64 "${ACCEL[@]}" -smp ${SMP:-4} -m 2304 \
    -kernel "$OUT/aloader" -initrd "$JUMBO" \
    -nographic -serial mon:stdio \
    -device isa-debug-exit,iobase=0xf4,iosize=0x04 \
    -device intel-iommu,aw-bits=48,intremap=on -device edu,dma_mask=0xffffffffffff -nic none \
    -device pcie-root-port,id=rp1,chassis=1 \
    -drive file="$OUT/nvme.img",if=none,id=nvm,format=raw -device nvme,drive=nvm,serial=veriflat0,bus=rp1,logical_block_size=${NVME_BLOCK_SIZE:-512},physical_block_size=${NVME_BLOCK_SIZE:-512} \
    -no-reboot "$@" | tee "$LOG"
STATUS=${PIPESTATUS[0]}
set -e
if [ "$STATUS" != 1 ]; then
    [ "$STATUS" != 124 ] || echo "boot/run.sh: the boot timed out after ${BOOT_TIMEOUT:-900} s" >&2
    KEEP_LOG=1
    echo "boot/run.sh: QEMU exited with status $STATUS; guest log $LOG" >&2
    exit "$STATUS"
fi
if ! tools/check-dom0-log.sh "$LOG" "${SKIP[@]}"; then
    KEEP_LOG=1
    echo "boot/run.sh: the guest log check failed; guest log $LOG" >&2
    exit 6
fi
exit 1
