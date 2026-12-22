#!/usr/bin/env bash
# Fails the build when the kernel ELF contains floating-point or vector code (trusted fact: the kernel is soft-float, so it
# never reads or writes a user thread's extended registers except where it means to).
#
# Usage: boot/tools/check-kernel-soft-float.sh <kernel ELF>; run by boot/run.sh after every build.
#
# Rule: `objdump -d -M intel` of the kernel ELF shows no instruction with an x87 (`st`), MMX (`mm0-7`), XMM, YMM, ZMM or
# opmask (`k0-7`) register operand and no x87, MMX, SSE, AVX or AVX-512 mnemonic, except exactly `xsavec64`, `xsaveopt64`,
# `xrstor64`, `clts`, and the `xmmword ptr` memory operand of `invpcid`. A mnemonic counts when the instruction reads or
# writes that register state without naming a register: every x87 mnemonic (`f...`, `wait`), `emms`, `ldmxcsr` / `stmxcsr`
# and their `v` forms, `vzeroupper`, `vzeroall`, and the save / restore family (`fxsave*`, `fxrstor*`, `xsave*`,
# `xrstor*`). Instructions of those extensions that touch no such register (`pause`, `lfence`, `mfence`, `sfence`,
# `clflush`, `prefetch*`, `movnti`) and the XCR0 accesses `xgetbv` / `xsetbv` are not floating-point or vector code.
# Exit status 2 when a forbidden instruction is found or the check cannot run (a dom0 result is always odd).
set -euo pipefail

if [ $# -ne 1 ] || [ ! -f "$1" ]; then
    echo "usage: $0 <kernel ELF>" >&2
    exit 2
fi

found=$(objdump -d -M intel --no-show-raw-insn "$1" | perl -ne '
    if (/^[0-9a-f]+ <(.*)>:$/) { $function = $1; next; }
    next unless /^\s*([0-9a-f]+):\t(.*)$/;
    my ($address, $instruction) = ($1, $2);
    (my $text = lc $instruction) =~ s/#.*//;
    $text =~ s/<[^>]*>//g;
    my @tokens = grep { length } split /[^a-z0-9_()]+/, $text;
    # A control transfer names its target as a bare hex address, which may read as an x87 mnemonic (`fadd`); it has no FP operand.
    next if grep { /^(call|jmp|j[a-z]+|loop[a-z]*|xbegin)$/ } @tokens;
    my %token = map { $_ => 1 } @tokens;
    my $bad = 0;
    for (@tokens) {
        next if /^(xsavec64|xsaveopt64|xrstor64|clts|fs|fword)$/;
        $bad = 1 if /^(st|st\(\d\)|mm[0-7]|[xyz]mm\d+|k[0-7])$/;
        $bad = 1 if /^[xyz]mmword$/ && !($_ eq "xmmword" && $token{invpcid});
        $bad = 1 if /^(f[a-z0-9]+|wait|emms|v?ldmxcsr|v?stmxcsr|vzeroupper|vzeroall|xsave[a-z0-9]*|xrstor[a-z0-9]*)$/;
    }
    print "$address <$function>: $instruction\n" if $bad;
') || { echo "error: cannot disassemble $1" >&2; exit 2; }

if [ -n "$found" ]; then
    echo "error: $1 contains floating-point or vector instructions (the kernel must stay soft-float):" >&2
    echo "$found" >&2
    exit 2
fi
echo "check-kernel-soft-float: $1 has no floating-point or vector instructions"
