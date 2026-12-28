#!/usr/bin/env bash
# Builds the no-timer kernel + dom0 exactly as `NO_TIMER=1 boot/bench/run.sh` does and stores the boot image
# (aloader + jumbo initrd = kernel ELF followed by dom0-bench ELF) in OUT_DIR, default boot/bench/out/image,
# with built-from.txt naming the commit, the dirty src/ and boot/ files, the parallel timings, and the
# image hashes.
# WORKTREE builds another checkout instead of this one, such as a `git worktree add` of a baseline
# commit for an A/B comparison, or an exported snapshot (no git metadata needed).
# PARALLEL picks the parallel timings dom0 runs (`VERIFLAT_PARALLEL` of the dom0 build): a comma-separated
# list of `call` (the default), `mmap`, `mmap2m`, `unmapn`, and `mmap1g`.
# BOOT_2M_BLOCKS sets the free 2M blocks of the kernel build (`VERIFLAT_BOOT_2M_BLOCKS`, the root
# container's 2M quota), 4 in a build without it. By default here: 24 per pair, for PAIRS pairs (default 16),
# when PARALLEL lists mmap2m, 128 (256 MiB) otherwise. A parallel mmap_2m worker's thread keeps up to 8 2M
# quota that its unmap_2m calls refund to it (THREAD_QUOTA_2M_REFUND_CAP) and that it never counts, and holds
# up to 8 it funded (at hand or mapped); in the _xproc phases dom0's n worker threads still keep their 8 each
# while the n children's threads take 16 each: 24 per pair. Every 2M block is 512 4K pages fewer in the 4K
# pool, and the mmap_2m timing's 4K twins need about 13-14K pages per pair, so at run-parallel-call.sh's MEM=6144
# (2 GiB of RAM below 4 GiB) 16 pairs is the most an image with mmap2m covers; with mmap1g as well, which needs
# MEM=2815 or less, 14 (PAIRS=14). See "Pair counts and guest memory" in README.md.
# Usage: [WORKTREE=<checkout>] [PARALLEL=call|mmap|mmap2m|unmapn|mmap1g|...] [PAIRS=n] [BOOT_2M_BLOCKS=n] build-parallel-call-image.sh [out_dir]
set -euo pipefail
BENCH=$(realpath "$(dirname "$0")")
WT=$(realpath "${WORKTREE:-$BENCH/../..}")
PARALLEL=${PARALLEL:-call}
case ",$PARALLEL," in
    *,mmap2m,*) BOOT_2M_BLOCKS=${BOOT_2M_BLOCKS:-$((24 * ${PAIRS:-16}))} ;;
    *) BOOT_2M_BLOCKS=${BOOT_2M_BLOCKS:-128} ;;
esac
mkdir -p "${1:-$BENCH/out/image}"; OUT_DIR=$(realpath "${1:-$BENCH/out/image}")
cd "$WT/boot"
VERIFLAT_PARALLEL=$PARALLEL VERIFLAT_BOOT_2M_BLOCKS=$BOOT_2M_BLOCKS cargo +1.99.1 build --profile release -p aloader -p kernel -p dom0-bench --features kernel/no-timer,dom0-bench/no-timer
OUT=target/x86_64-unknown-none/release
"$BENCH/../tools/check-kernel-soft-float.sh" "$OUT/kernel"
"$BENCH/../tools/check-dom0-fp-scope.sh" "$OUT/dom0-bench" dom0_bench::fp_bench::regs
cp "$OUT/aloader" "$OUT_DIR/aloader"
cat "$OUT/kernel" "$OUT/dom0-bench" > "$OUT_DIR/jumbo"
if git -C "$WT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    git -C "$WT" log -1 --format='%H %s' > "$OUT_DIR/built-from.txt"
    git -C "$WT" status --short -- src boot >> "$OUT_DIR/built-from.txt"
else
    echo "$WT (not a git checkout)" > "$OUT_DIR/built-from.txt"
    [ -f "$WT/SNAPSHOT_OF" ] && cat "$WT/SNAPSHOT_OF" >> "$OUT_DIR/built-from.txt"
fi
echo "parallel timings: $PARALLEL" >> "$OUT_DIR/built-from.txt"
echo "boot 2M blocks: $BOOT_2M_BLOCKS" >> "$OUT_DIR/built-from.txt"
sha256sum "$OUT_DIR/aloader" "$OUT_DIR/jumbo" >> "$OUT_DIR/built-from.txt"
