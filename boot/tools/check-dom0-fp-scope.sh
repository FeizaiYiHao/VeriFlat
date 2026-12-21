#!/usr/bin/env bash
# Fails the build when the dom0 ELF has floating-point or vector code outside one module, by default `dom0::fp_test::regs`: dom0's
# root thread does not use floating point (it is created without the flag), so only the FP self-test threads may execute such
# instructions, and they do so only through `regs` (plus `regs::probe`, which threads created without the flag run to be stopped).
#
# Usage: boot/tools/check-dom0-fp-scope.sh <dom0 ELF> [module path]; run by boot/run.sh after every build (the benchmark dom0's
# run script passes its own FP module).
#
# What counts as floating-point or vector code is the rule of check-kernel-soft-float.sh (the segment register `fs` and the
# `fword` operand size are not), without its kernel allow-list.
# Exit status 2 when such an instruction is found elsewhere or the check cannot run (a dom0 result is always odd).
set -euo pipefail

if [ $# -lt 1 ] || [ $# -gt 2 ] || [ ! -f "$1" ]; then
    echo "usage: $0 <dom0 ELF> [module path]" >&2
    exit 2
fi
module=${2:-dom0::fp_test::regs}

found=$(objdump -d -M intel -C --no-show-raw-insn "$1" | MODULE="$module" perl -ne '
    if (/^[0-9a-f]+ <(.*)>:$/) { $function = $1; next; }
    next unless /^\s*([0-9a-f]+):\t(.*)$/;
    my ($address, $instruction) = ($1, $2);
    (my $text = lc $instruction) =~ s/#.*//;
    $text =~ s/<[^>]*>//g;
    my @tokens = grep { length } split /[^a-z0-9_()]+/, $text;
    next if grep { /^(call|jmp|j[a-z]+|loop[a-z]*|xbegin)$/ } @tokens;
    my $bad = 0;
    for (@tokens) {
        next if /^(fs|fword)$/;
        $bad = 1 if /^(st|st\(\d\)|mm[0-7]|[xyz]mm\d+|k[0-7]|[xyz]mmword)$/;
        $bad = 1 if /^(f[a-z0-9]+|wait|emms|v?ldmxcsr|v?stmxcsr|vzeroupper|vzeroall|xsave[a-z0-9]*|xrstor[a-z0-9]*)$/;
    }
    next unless $bad;
    if (index($function, "$ENV{MODULE}::") == 0) { $inside{$function}++; } else { print "$address <$function>: $instruction\n"; }
    END { print STDERR "check-dom0-fp-scope: FP instructions only in ", join(", ", map { "$_ ($inside{$_})" } sort keys %inside), "\n"; }
') || { echo "error: cannot disassemble $1" >&2; exit 2; }

if [ -n "$found" ]; then
    echo "error: $1 contains floating-point or vector instructions outside $module:" >&2
    echo "$found" >&2
    exit 2
fi
