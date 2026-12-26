# Third-Party Notices

VeriFlat's own code is released under the [MIT NON-AI License](LICENSE). The files and portions listed
below come from other projects. They remain under their original licenses, whose copyright notices and
license texts follow. A path names the file in this repository; "portions" means that the file mixes
upstream code with VeriFlat's own.

The `verus` submodule is a separate project with its own license and is not covered here. Dependencies
that Cargo fetches from crates.io carry their own licenses and are not listed.

## Atmosphere

Upstream: <https://github.com/mars-research/atmosphere>, license: MIT.

The boot code was taken from Atmosphere's loader and kernel (upstream revision
`bd485f22f1d5e4d1623e133700dc233086059603`, 2026-02-02, or an earlier one) and adapted:

- `boot/aelf/`, `boot/astd/`, `boot/kernel-logger/`
- `boot/ns16550a/src/lib.rs`
- `boot/aloader/`: `build.rs`, `src/linker.ld`, `src/acpi.rs`, `src/boot/crt0.asm`, `src/boot/hvm.rs`,
  `src/boot/mod.rs`, `src/boot/multiboot2.rs`, `src/boot/multiboot2_header.asm`, `src/console/mod.rs`,
  `src/debugger.rs`, `src/logging.rs`, `src/main.rs` (portions), `src/memory/` (all files)
- `boot/kernel/`: `build.rs`, `src/boot/ap_start.asm`, `src/boot/ap_start.rs`, `src/boot/command_line.rs`,
  `src/boot/mod.rs` (portions), `src/console/mod.rs` (portions), `src/cpu.rs` (portions), `src/debugger.rs`,
  `src/error.rs`, `src/gdt/mod.rs`, `src/gdt/types.rs`, `src/interrupt/exception.rs`, `src/interrupt/idt.rs`,
  `src/interrupt/ioapic.rs`, `src/interrupt/lapic.rs` (portions), `src/interrupt/mod.rs` (portions),
  `src/interrupt/mps.rs`, `src/interrupt/x86_xapic.rs`, `src/logging.rs`, `src/main.rs` (portions),
  `src/ring_buffer.rs`
- `boot/vsys/src/logger.rs` (from `asys/src/logger.rs`)

The NVMe driver and its benchmark were ported from Atmosphere's `nvme_driver/`, `user/libdma/` and
`ring_buffer/` (upstream revision `c7cece4b091363d9cb8d7b4e473b7d0daf111620`, 2026-11-18):

- `boot/dom0-bench/src/nvme/`: `cmd.rs`, `regs.rs`, `queue.rs`, `device.rs`, `dma.rs`, `ring_buffer.rs`, `mod.rs`,
  `nvme_test.rs` (portions)

The first versions of these verified-kernel files were copied from Atmosphere's `kernel/verified/`
(upstream revision `4f5327d9969c88573cd85e381c0ce243e03a924f`, 2025-10-14) and have been rewritten since:

- `src/pagetable_seq/` (from `kernel/verified/pagetable/`) and `src/iommu_table/` (split from it)
- `src/pagetable_concurrent/pagetable_concurrent_util.rs`, `src/pagetable_concurrent/pagetable_concurrent_util_eof.rs` (portions)
- `src/lemma/` (from `kernel/verified/lemma/`)
- `src/util/page_ptr_util_u.rs`
- `src/primitive/array.rs`, `src/primitive/array_set.rs`, `src/primitive/array_vec.rs`
- `src/define/types.rs`, `src/define/constants.rs` (from `kernel/verified/define.rs`)
- `src/proc/trap_frame_def.rs` (from `kernel/verified/trap.rs`)

Some of the Atmosphere files above themselves contain code from the projects in the next sections.

```
MIT License

Copyright (c) 2025 Mars Research Group

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## nix-ld-rs

Upstream: <https://github.com/nix-community/nix-ld-rs> (revision `f1c82bda746815f2162a9cc959296bfa0fc50499`,
2024-04-09), license: MIT. Taken through Atmosphere.

- `boot/aelf/src/lib.rs` (portions, from `src/elf.rs`), `boot/aelf/src/dynamic.rs` (from `src/fixup.rs`)

The file header of `boot/aelf/src/lib.rs` reads "Copyright (c) 2023 Zhaofeng Li and nix-ld-rs contributors".

```
MIT License

Copyright (c) 2020-2023 Jörg Thalheim, nix-ld contributors
Copyright (c) 2023 Zhaofeng Li

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## x86 (rust-x86)

Upstream: <https://github.com/gz/rust-x86> (crate `x86`, version 0.52.0, revision
`e4f2d1e9868611d1581b15eded3d552297b41519`), license: MIT. Taken through Atmosphere.

- `boot/kernel/src/interrupt/x86_xapic.rs` (from `src/apic/xapic.rs`, with local modifications marked `LOCAL MOD`)

```
The MIT License (MIT)

Copyright (c) 2015 Gerd Zellweger
Copyright (c) 2015 The libcpu Developers

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
```

## x86_64 and BlogOS interrupt code (Philipp Oppermann)

Upstream: <https://github.com/rust-osdev/x86_64> (formerly `phil-opp/x86_64`; revision
`14eba7efab9c99bbf9911ff088b1a700fc90b97d`, 2021-05-28, file `src/structures/idt.rs`), dual-licensed
MIT or Apache-2.0; used here under the MIT license, as the file headers state. Taken through Atmosphere.

- `boot/kernel/src/interrupt/idt.rs`, `boot/kernel/src/interrupt/mod.rs` (portions)

The file headers read "Copyright 2021 Zhaofeng Li" and "Copyright 2017 Philipp Oppermann".

```
The MIT License (MIT)

Copyright (c) 2018 Philipp Oppermann
Copyright (c) 2015 Gerd Zellweger
Copyright (c) 2015 The libcpu Developers

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
```

## blog_os, first edition (Philipp Oppermann)

Upstream: <https://github.com/phil-opp/blog_os> (first-edition code, last present at revision
`f5797b7fd22094332ddc737dce686095f5ea32a2`, files `src/arch/x86_64/boot.asm`, `multiboot_header.asm`,
`linker.ld`), dual-licensed MIT or Apache-2.0; used here under the MIT license. Taken through RedLeaf and
Atmosphere.

- `boot/aloader/src/boot/crt0.asm` (portions: the multiboot, CPUID and long-mode checks, the early page
  tables and the 64-bit GDT)
- `boot/aloader/src/boot/multiboot2_header.asm` (its comment cites kernelstack.net, whose header matches
  blog_os's `multiboot_header.asm`)
- `boot/aloader/src/linker.ld` (portions)

```
The MIT License (MIT)

Copyright (c) 2015 Philipp Oppermann

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
```

## Redox OS drivers

Upstream: <https://gitlab.redox-os.org/redox-os/drivers> (mirror <https://github.com/redox-os/drivers>, revision
`084587ed0245098c9d28916f34aae90d96001964`, 2019-09-11, file `nvmed/src/nvme.rs`), license: MIT. Taken through
RedLeaf and Atmosphere.

- `boot/dom0-bench/src/nvme/cmd.rs`, `boot/dom0-bench/src/nvme/queue.rs`, `boot/dom0-bench/src/nvme/device.rs` (portions)
- `boot/dom0-bench/src/nvme/dma.rs` (portions, through Atmosphere's `user/libdma/src/dma.rs`, whose header reads
  "Adapted from the Redox OS Project: Copyright (c) 2017 Redox OS Developers, MIT License")

```
MIT License

Copyright (c) 2017 Redox OS

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## RedLeaf

Upstream: <https://github.com/mars-research/redleaf> (revision `7194295d1968c8013ae6b3d104a9192f03516449`,
2022-05-09). The upstream repository has no license file. These portions reached VeriFlat through
Atmosphere, which distributes them under its MIT license (above).

- `boot/kernel/src/boot/ap_start.asm` (portions, from `kernel/src/entryother.asm`)
- `boot/aloader/src/boot/crt0.asm` and `boot/aloader/src/linker.ld` (portions)
- `boot/dom0-bench/src/nvme/`: `cmd.rs`, `regs.rs`, `dma.rs`, `queue.rs`, `device.rs` (portions, from
  `lib/devices/nvme/` and `lib/devices/libdma/`)
