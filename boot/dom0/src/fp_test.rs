//! Floating-point self-test (stage S5 of the extended-register design): threads created with the floating-point flag (bit 0 of
//! r15 on the eight thread-creating syscalls) keep their x87, SSE, AVX (and, where the machine enables it, AVX-512) register content
//! across every kind of thread switch, start from the initial configuration, a thread created without the flag is stopped at its
//! first floating-point or vector instruction, a floating-point thread that raises an x87 or SIMD exception or takes a page fault
//! without a pager ends, an FP thread that executes `int3` resumes with its content, the kill of a running floating-point thread leaves
//! its CPU clean, an FP thread whose page fault a pager (with or without floating point) handles resumes with its content, an FP thread
//! keeps its content while remote TLB flush NMIs reach its CPU, and an FP thread that becomes a zombie leaves its CPU clean. Where the
//! CPU reports XINUSE, threads without floating point that run after FP threads (switched in, replied to, handed a page fault, or first
//! on the CPU after a block, a kill, a fault exit or a zombie) read no XINUSE bit that dom0 did not read before any FP thread ran.
//! `test_fp` logs 16 `self-test: fp_* ok` lines.
//!
//! dom0's root thread never executes a floating-point or vector instruction: only the functions of [`regs`] do, and only the threads
//! created with the flag call them, apart from [`regs::probe`], which the threads created without it run to be stopped.
//! `boot/tools/check-dom0-fp-scope.sh` checks after every build that the dom0 image has such instructions in [`regs`] only, and the
//! kernel enforces it at run time: dom0's root thread is created without the flag, so it always runs with CR0.TS set, and a
//! floating-point or vector instruction there would raise #NM and end it before `dom0 self-test passed`.
//!
//! The per-CPU tests run in child containers that own CPU `FP_CPU` alone, so every thread of a test shares that CPU: `FP_CPU` gets
//! back to dom0 when a container is killed and goes Off before the next one takes it.

use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use super::*;

/// The CPU of the FP test containers: `EXIT_CPU`, which `test_zombie_stress` left with dom0.
const FP_CPU: usize = EXIT_CPU;
/// dom0's descriptor for the endpoint of the FP tests: descriptor 0 of the first FP container's root thread.
const FP_ENDPOINT: usize = 6;
/// The 4K funding of the first FP container besides its two child processes, of which its root process gets
/// `CONTAINER_PROCESS_QUOTA`.
const FP_FUNDING: usize = 88;
/// Buffers of the FP test threads that may run at the same time.
const SLOTS: usize = 6;
/// Rounds of the yield / preemption, blocking-IPC and call tests.
const SPIN_ROUNDS: usize = 4;
const IPC_ROUNDS: usize = 32;
const CALL_ROUNDS: usize = 32;
/// Calls of a thread without floating point to the FP call server.
const PLAIN_CALLS: usize = 8;
/// Breakpoints of the breakpoint test; the kernel logs the whole frame of each.
const BREAKPOINTS: usize = 4;
/// TSC cycles of one spin of the preemption test (about 12 ms at 2.4 GHz, more than a timer tick), and the gap between two TSC reads
/// that counts as a preemption.
const SPIN_CYCLES: u64 = 30_000_000;
const PREEMPTION_GAP: u64 = 2_000_000;
/// The probes of `regs::probe`.
const PROBE_SSE: usize = 0;
const PROBE_AVX: usize = 1;
const PROBE_X87: usize = 2;
const PROBE_XSAVE: usize = 3;
const PROBE_AVX512: usize = 4;
const PROBE_NAMES: [&str; 5] = ["SSE", "AVX", "x87", "xsave64", "AVX-512"];
/// The NMI test container's page for the remote-flush test; the pages the FP container's page-fault workers read, one per
/// case, unmapped in its process (both L4 index 1, outside dom0's image).
const VA_FP_NMI: usize = 0xce_0000_0000;
const VA_FP_FAULT: usize = 0xcd_0000_0000;
/// map / unmap rounds of the remote-flush test while an FP thread spins on another CPU.
const NMI_ROUNDS: usize = 64;
/// The 4K quota the NMI test container's root thread needs: one for the spinner's thread page; two for the L2 and L1 pages that the
/// first `mmap_4k` of `VA_FP_NMI` installs and that stay (the L3 page of L4 index 1 exists already: dom0's image, which every child
/// process maps, lies in the same 512 GiB); and the four that `mmap_4k` requires for one page, of which it spends one, the page, which
/// the `unmap_4k` of every round refunds to the thread. So the thread holds 7, 6, 3 after the first map, 4 after each unmap, and
/// every map finds the four it checks for.
const NMI_ROOT_QUOTA: usize = 7;
/// The FP root's descriptor for the pager endpoint of its page-fault tests.
const FAULT_ENDPOINT: usize = 3;
/// The page-fault cases: the fault of an FP worker handed to a waiting pager or queued until one accepts it, while another FP thread
/// runs on the CPU, the pager with or without floating point; a handed-off fault is resumed by `reply` (the scheduler switches the
/// worker back in), a queued one by `reply_and_receive` (the reply hands the CPU to the worker).
const FAULT_HANDOFF_PLAIN: usize = 0;
const FAULT_QUEUED_FP: usize = 1;
const FAULT_HANDOFF_FP: usize = 2;
const FAULT_QUEUED_PLAIN: usize = 3;
const FAULT_CASES: usize = FAULT_QUEUED_PLAIN + 1;
const FAULT_CASE_NAMES: [&str; FAULT_CASES] = ["handed to a waiting pager without floating point", "queued, then accepted by an FP pager",
    "handed to a waiting FP pager", "queued, then accepted by a pager without floating point"];
/// The ways an FP thread ends by a fault in `end_caller`'s fault-exit tests.
const END_X87: usize = 0;
const END_SIMD: usize = 1;
const END_PAGE_FAULT: usize = 2;
const END_PAGER_USIZE: usize = 3;
const END_PAGER_EXITS: usize = 4;
const END_KINDS: usize = END_PAGER_EXITS + 1;
const END_NAMES: [&str; END_KINDS] = ["#MF (x87)", "#XM (SIMD)", "a page fault without a pager", "a usize reply of its pager to its page fault",
    "the exit of its pager holding its page fault"];
/// The ways an FP thread blocks in `end_caller`'s block tests: on a receive, and by a page fault queued on its pager endpoint.
const BLOCK_RECEIVE: usize = 0;
const BLOCK_PAGE_FAULT: usize = 1;
const BLOCK_NAMES: [&str; 2] = ["blocked on a receive", "blocked by a page fault queued for its pager"];
/// Threads of the child process of a zombie test container, all blocked until the kill; and the attempts at a zombie.
const ZOMBIE_CHILD_THREADS: usize = 4;
const ZOMBIE_ATTEMPTS: usize = 8;

/// The content an FP test thread loads into its extended registers.
#[repr(C, align(64))]
pub(crate) struct FpImage {
    /// ymm0-15, 32 bytes each.
    ymm: [u64; 64],
    /// zmm0-31, 64 bytes each; the low 256 bits of zmm0-15 are `ymm` (AVX-512 only).
    zmm: [u64; 256],
    /// k0-7 (AVX-512 only).
    k: [u16; 8],
    /// Pushed onto the x87 stack in this order.
    x87: [u64; 3],
    mxcsr: u32,
    fcw: u16,
}

/// The extended registers as an FP test thread reads them back.
#[repr(C, align(64))]
pub(crate) struct FpDump {
    /// `fxsave64`: FCW at 0, FSW at 2, the abridged tag word at 4, MXCSR at 24, ST0-7 at 32 + 16 i (10 bytes each).
    legacy: [u8; 512],
    ymm: [u64; 64],
    zmm: [u64; 256],
    k: [u16; 8],
}

impl FpImage {
    const ZERO: Self = Self { ymm: [0; 64], zmm: [0; 256], k: [0; 8], x87: [0; 3], mxcsr: 0, fcw: 0 };
}

impl FpDump {
    const ZERO: Self = Self { legacy: [0; 512], ymm: [0; 64], zmm: [0; 256], k: [0; 8] };

    fn fcw(&self) -> u16 {
        u16::from_le_bytes([self.legacy[0], self.legacy[1]])
    }
    fn fsw(&self) -> u16 {
        u16::from_le_bytes([self.legacy[2], self.legacy[3]])
    }
    fn ftw(&self) -> u8 {
        self.legacy[4]
    }
    fn mxcsr(&self) -> u32 {
        u32::from_le_bytes([self.legacy[24], self.legacy[25], self.legacy[26], self.legacy[27]])
    }
    /// The 80-bit x87 register ST(`i`).
    fn st(&self, i: usize) -> &[u8] {
        &self.legacy[32 + 16 * i..42 + 16 * i]
    }
}

/// One FP test thread's image, the registers right after it loaded them, and the latest read-back.
struct Slot {
    img: FpImage,
    base: FpDump,
    dump: FpDump,
}

static mut SLOTS_DATA: [Slot; SLOTS] = [const { Slot { img: FpImage::ZERO, base: FpDump::ZERO, dump: FpDump::ZERO } }; SLOTS];
static mut FP_STACKS: [[u8; 16384]; 8] = [[0; 16384]; 8];

/// What the threads of the FP tests report.
static STAGE: AtomicUsize = AtomicUsize::new(0);
static DONE: AtomicUsize = AtomicUsize::new(0);
static PLAIN_DONE: AtomicBool = AtomicBool::new(false);
static PREEMPTIONS: AtomicU64 = AtomicU64::new(0);
static FLAG_KIND: AtomicUsize = AtomicUsize::new(0);
static FLAG_DONE: AtomicBool = AtomicBool::new(false);
static PROBE_KIND: AtomicUsize = AtomicUsize::new(0);
static KILL_READY: AtomicUsize = AtomicUsize::new(0);
static KILL_BEATS: AtomicU64 = AtomicU64::new(0);
static PROBE_ROOT_DONE: AtomicBool = AtomicBool::new(false);
static FRESH_DONE: AtomicBool = AtomicBool::new(false);
static ROOT_DONE: AtomicBool = AtomicBool::new(false);
static PARKED: AtomicBool = AtomicBool::new(false);
static REUSE_DONE: AtomicBool = AtomicBool::new(false);
static OFFLINE_READY: AtomicBool = AtomicBool::new(false);
static OFFLINE_BACK: AtomicBool = AtomicBool::new(false);
static OFFLINE_DONE: AtomicBool = AtomicBool::new(false);
static BREAKPOINT_DONE: AtomicBool = AtomicBool::new(false);
/// XINUSE as dom0's root thread reads it before any FP thread exists: the bits a CPU whose registers hold their initial content
/// reports (a CPU may keep a bit set in the initial configuration, e.g. SSE's once MXCSR was loaded).
static CLEAN_IN_USE: AtomicU64 = AtomicU64::new(0);
/// The pages of the parked FP thread the first FP container's root killed and of the FP thread it created next.
static KILLED_PAGE: AtomicUsize = AtomicUsize::new(0);
static NEXT_PAGE: AtomicUsize = AtomicUsize::new(0);
/// The remote-flush test: the CPU the FP spinner last ran on, its rounds, and the stop request.
static NMI_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
static NMI_BEATS: AtomicU64 = AtomicU64::new(0);
static NMI_STOP: AtomicBool = AtomicBool::new(false);
static NMI_DONE: AtomicBool = AtomicBool::new(false);
static NMI_REMOTE: AtomicUsize = AtomicUsize::new(usize::MAX);
/// The second CPU of the NMI test container: CPU 2, or CPU 1 when dom0's root runs on CPU 2 (dom0 does not take its own CPU Off).
static NMI_SECOND_CPU: AtomicUsize = AtomicUsize::new(0);
/// The page-fault tests.
static FAULT_CASE: AtomicUsize = AtomicUsize::new(0);
static FAULT_WORKER_DONE: AtomicBool = AtomicBool::new(false);
static FAULT_PAGER_DONE: AtomicBool = AtomicBool::new(false);
static BYSTANDER_ROUNDS: AtomicUsize = AtomicUsize::new(0);
static BYSTANDER_STOP: AtomicBool = AtomicBool::new(false);
static BYSTANDER_DONE: AtomicBool = AtomicBool::new(false);
/// The fault-exit tests.
static END_KIND: AtomicUsize = AtomicUsize::new(0);
static END_FRESH_DONE: AtomicBool = AtomicBool::new(false);
static BLOCK_KIND: AtomicUsize = AtomicUsize::new(0);
static BLOCK_PARKED: AtomicBool = AtomicBool::new(false);
static BLOCK_DONE: AtomicBool = AtomicBool::new(false);
/// The zombie tests: the root's progress and what the threads that run after its exit saw.
static ZOMBIE_READY: AtomicBool = AtomicBool::new(false);
static ZOMBIE_CHILDREN: AtomicUsize = AtomicUsize::new(0);
static ZOMBIE_OLDER_RAN: AtomicBool = AtomicBool::new(false);
static ZOMBIE_PLAIN_RAN: AtomicBool = AtomicBool::new(false);
static ZOMBIE_EXITING: AtomicBool = AtomicBool::new(false);
static ZOMBIE_EXIT_RETURNED: AtomicBool = AtomicBool::new(false);
static ZOMBIE_PLAIN_AFTER: AtomicUsize = AtomicUsize::new(0);
static ZOMBIE_OLDER_AFTER: AtomicUsize = AtomicUsize::new(0);

/// The only code that executes floating-point or vector instructions.
mod regs {
    use super::{FpDump, FpImage};
    use core::arch::asm;
    use core::mem::offset_of;

    /// Whether this machine enables the AVX-512 state components (XCR0 bits 5-7); `xgetbv` reads no extended register.
    pub fn avx512() -> bool {
        let lo: u32;
        unsafe { asm!("xgetbv", in("ecx") 0u32, out("eax") lo, out("edx") _, options(nomem, nostack, preserves_flags)) };
        lo & 0xE0 == 0xE0
    }

    /// XCR0 AND XINUSE (`xgetbv` with ECX = 1) where CPUID.(EAX=0Dh,ECX=1):EAX[2] offers that form, else `None`: bit i is clear
    /// when state component i is in its initial configuration. `xgetbv` reads no extended register and runs with CR0.TS set.
    pub fn in_use() -> Option<u64> {
        if core::arch::x86_64::__cpuid_count(0xd, 1).eax & 4 == 0 {
            return None;
        }
        let (lo, hi): (u32, u32);
        unsafe { asm!("xgetbv", in("ecx") 1u32, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags)) };
        Some((hi as u64) << 32 | lo as u64)
    }

    /// Loads `img` into the x87 control word and stack, MXCSR, ymm0-15 and, with `avx512`, zmm0-31 and k0-7.
    #[inline(never)]
    pub unsafe fn load(img: *const FpImage, avx512: bool) {
        asm!(
            "fninit",
            "fldcw word ptr [{p} + {fcw}]",
            "fild qword ptr [{p} + {x87}]",
            "fild qword ptr [{p} + {x87} + 8]",
            "fild qword ptr [{p} + {x87} + 16]",
            "ldmxcsr dword ptr [{p} + {mxcsr}]",
            "vmovdqu ymm0, ymmword ptr [{p} + 0]",
            "vmovdqu ymm1, ymmword ptr [{p} + 32]",
            "vmovdqu ymm2, ymmword ptr [{p} + 64]",
            "vmovdqu ymm3, ymmword ptr [{p} + 96]",
            "vmovdqu ymm4, ymmword ptr [{p} + 128]",
            "vmovdqu ymm5, ymmword ptr [{p} + 160]",
            "vmovdqu ymm6, ymmword ptr [{p} + 192]",
            "vmovdqu ymm7, ymmword ptr [{p} + 224]",
            "vmovdqu ymm8, ymmword ptr [{p} + 256]",
            "vmovdqu ymm9, ymmword ptr [{p} + 288]",
            "vmovdqu ymm10, ymmword ptr [{p} + 320]",
            "vmovdqu ymm11, ymmword ptr [{p} + 352]",
            "vmovdqu ymm12, ymmword ptr [{p} + 384]",
            "vmovdqu ymm13, ymmword ptr [{p} + 416]",
            "vmovdqu ymm14, ymmword ptr [{p} + 448]",
            "vmovdqu ymm15, ymmword ptr [{p} + 480]",
            p = in(reg) img, fcw = const offset_of!(FpImage, fcw), x87 = const offset_of!(FpImage, x87),
            mxcsr = const offset_of!(FpImage, mxcsr), options(nostack, readonly),
        );
        if avx512 {
            asm!(
            "vmovdqu64 zmm0, zmmword ptr [{p} + {zmm} + 0]",
            "vmovdqu64 zmm1, zmmword ptr [{p} + {zmm} + 64]",
            "vmovdqu64 zmm2, zmmword ptr [{p} + {zmm} + 128]",
            "vmovdqu64 zmm3, zmmword ptr [{p} + {zmm} + 192]",
            "vmovdqu64 zmm4, zmmword ptr [{p} + {zmm} + 256]",
            "vmovdqu64 zmm5, zmmword ptr [{p} + {zmm} + 320]",
            "vmovdqu64 zmm6, zmmword ptr [{p} + {zmm} + 384]",
            "vmovdqu64 zmm7, zmmword ptr [{p} + {zmm} + 448]",
            "vmovdqu64 zmm8, zmmword ptr [{p} + {zmm} + 512]",
            "vmovdqu64 zmm9, zmmword ptr [{p} + {zmm} + 576]",
            "vmovdqu64 zmm10, zmmword ptr [{p} + {zmm} + 640]",
            "vmovdqu64 zmm11, zmmword ptr [{p} + {zmm} + 704]",
            "vmovdqu64 zmm12, zmmword ptr [{p} + {zmm} + 768]",
            "vmovdqu64 zmm13, zmmword ptr [{p} + {zmm} + 832]",
            "vmovdqu64 zmm14, zmmword ptr [{p} + {zmm} + 896]",
            "vmovdqu64 zmm15, zmmword ptr [{p} + {zmm} + 960]",
            "vmovdqu64 zmm16, zmmword ptr [{p} + {zmm} + 1024]",
            "vmovdqu64 zmm17, zmmword ptr [{p} + {zmm} + 1088]",
            "vmovdqu64 zmm18, zmmword ptr [{p} + {zmm} + 1152]",
            "vmovdqu64 zmm19, zmmword ptr [{p} + {zmm} + 1216]",
            "vmovdqu64 zmm20, zmmword ptr [{p} + {zmm} + 1280]",
            "vmovdqu64 zmm21, zmmword ptr [{p} + {zmm} + 1344]",
            "vmovdqu64 zmm22, zmmword ptr [{p} + {zmm} + 1408]",
            "vmovdqu64 zmm23, zmmword ptr [{p} + {zmm} + 1472]",
            "vmovdqu64 zmm24, zmmword ptr [{p} + {zmm} + 1536]",
            "vmovdqu64 zmm25, zmmword ptr [{p} + {zmm} + 1600]",
            "vmovdqu64 zmm26, zmmword ptr [{p} + {zmm} + 1664]",
            "vmovdqu64 zmm27, zmmword ptr [{p} + {zmm} + 1728]",
            "vmovdqu64 zmm28, zmmword ptr [{p} + {zmm} + 1792]",
            "vmovdqu64 zmm29, zmmword ptr [{p} + {zmm} + 1856]",
            "vmovdqu64 zmm30, zmmword ptr [{p} + {zmm} + 1920]",
            "vmovdqu64 zmm31, zmmword ptr [{p} + {zmm} + 1984]",
            "kmovw k0, word ptr [{p} + {k} + 0]",
            "kmovw k1, word ptr [{p} + {k} + 2]",
            "kmovw k2, word ptr [{p} + {k} + 4]",
            "kmovw k3, word ptr [{p} + {k} + 6]",
            "kmovw k4, word ptr [{p} + {k} + 8]",
            "kmovw k5, word ptr [{p} + {k} + 10]",
            "kmovw k6, word ptr [{p} + {k} + 12]",
            "kmovw k7, word ptr [{p} + {k} + 14]",
                p = in(reg) img, zmm = const offset_of!(FpImage, zmm), k = const offset_of!(FpImage, k), options(nostack, readonly),
            );
        }
    }

    /// Reads the x87 and SSE state (`fxsave64`), ymm0-15 and, with `avx512`, zmm0-31 and k0-7 into `out`.
    #[inline(never)]
    pub unsafe fn dump(out: *mut FpDump, avx512: bool) {
        asm!(
            "fxsave64 [{d}]",
            "vmovdqu ymmword ptr [{d} + {ymm} + 0], ymm0",
            "vmovdqu ymmword ptr [{d} + {ymm} + 32], ymm1",
            "vmovdqu ymmword ptr [{d} + {ymm} + 64], ymm2",
            "vmovdqu ymmword ptr [{d} + {ymm} + 96], ymm3",
            "vmovdqu ymmword ptr [{d} + {ymm} + 128], ymm4",
            "vmovdqu ymmword ptr [{d} + {ymm} + 160], ymm5",
            "vmovdqu ymmword ptr [{d} + {ymm} + 192], ymm6",
            "vmovdqu ymmword ptr [{d} + {ymm} + 224], ymm7",
            "vmovdqu ymmword ptr [{d} + {ymm} + 256], ymm8",
            "vmovdqu ymmword ptr [{d} + {ymm} + 288], ymm9",
            "vmovdqu ymmword ptr [{d} + {ymm} + 320], ymm10",
            "vmovdqu ymmword ptr [{d} + {ymm} + 352], ymm11",
            "vmovdqu ymmword ptr [{d} + {ymm} + 384], ymm12",
            "vmovdqu ymmword ptr [{d} + {ymm} + 416], ymm13",
            "vmovdqu ymmword ptr [{d} + {ymm} + 448], ymm14",
            "vmovdqu ymmword ptr [{d} + {ymm} + 480], ymm15",
            d = in(reg) out, ymm = const offset_of!(FpDump, ymm), options(nostack),
        );
        if avx512 {
            asm!(
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 0], zmm0",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 64], zmm1",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 128], zmm2",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 192], zmm3",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 256], zmm4",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 320], zmm5",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 384], zmm6",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 448], zmm7",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 512], zmm8",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 576], zmm9",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 640], zmm10",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 704], zmm11",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 768], zmm12",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 832], zmm13",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 896], zmm14",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 960], zmm15",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1024], zmm16",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1088], zmm17",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1152], zmm18",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1216], zmm19",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1280], zmm20",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1344], zmm21",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1408], zmm22",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1472], zmm23",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1536], zmm24",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1600], zmm25",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1664], zmm26",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1728], zmm27",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1792], zmm28",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1856], zmm29",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1920], zmm30",
            "vmovdqu64 zmmword ptr [{d} + {zmm} + 1984], zmm31",
            "kmovw word ptr [{d} + {k} + 0], k0",
            "kmovw word ptr [{d} + {k} + 2], k1",
            "kmovw word ptr [{d} + {k} + 4], k2",
            "kmovw word ptr [{d} + {k} + 6], k3",
            "kmovw word ptr [{d} + {k} + 8], k4",
            "kmovw word ptr [{d} + {k} + 10], k5",
            "kmovw word ptr [{d} + {k} + 12], k6",
            "kmovw word ptr [{d} + {k} + 14], k7",
                d = in(reg) out, zmm = const offset_of!(FpDump, zmm), k = const offset_of!(FpDump, k), options(nostack),
            );
        }
    }

    /// Unmasks the SSE divide-by-zero exception in MXCSR and divides by zero: in a thread created with floating point it raises #XM
    /// and ends the thread.
    #[inline(never)]
    pub unsafe fn simd_fault() {
        let mxcsr: u32 = 0x1f80 & !(1 << 9);
        asm!("ldmxcsr dword ptr [{m}]", "xorps xmm1, xmm1", "mov {t:e}, 1", "cvtsi2ss xmm0, {t:e}", "divss xmm0, xmm1", m = in(reg) &mxcsr, t = out(reg) _,
            options(nostack));
    }

    /// Unmasks the x87 divide-by-zero exception in the control word, divides by zero and waits: in a thread created with floating
    /// point the pending exception raises #MF at `fwait` and ends the thread.
    #[inline(never)]
    pub unsafe fn x87_fault() {
        let fcw: u16 = 0x037f & !(1 << 2);
        asm!("fninit", "fldcw word ptr [{c}]", "fld1", "fldz", "fdivp st(1), st", "fwait", c = in(reg) &fcw, options(nostack));
    }

    /// One SSE, AVX, x87, `xsave64` (into `area`, 64-byte aligned) or AVX-512 instruction: in a thread created without floating point
    /// it raises #NM (the AVX-512 one #UD where the machine does not enable AVX-512) and ends the thread.
    #[inline(never)]
    pub unsafe fn probe(kind: usize, area: *mut u8) {
        match kind {
            super::PROBE_SSE => asm!("xorps xmm0, xmm0", options(nomem, nostack, preserves_flags)),
            super::PROBE_AVX => asm!("vxorps ymm1, ymm1, ymm1", options(nomem, nostack, preserves_flags)),
            super::PROBE_XSAVE => asm!("xsave64 [{}]", in(reg) area, in("eax") u32::MAX, in("edx") u32::MAX, options(nostack, preserves_flags)),
            super::PROBE_AVX512 => asm!("vpxord zmm1, zmm1, zmm1", options(nomem, nostack, preserves_flags)),
            _ => asm!("fld1", "fstp st(0)", options(nomem, nostack)),
        }
    }
}

fn slot(i: usize) -> *mut Slot {
    unsafe { (&raw mut SLOTS_DATA).cast::<Slot>().add(i) }
}

fn fp_stack(i: usize) -> usize {
    unsafe { (&raw const FP_STACKS).cast::<[u8; 16384]>().add(i) as usize + 16384 - 8 }
}

/// splitmix64: integers only, so the patterns cost no floating point.
fn mix(seed: u64) -> u64 {
    let mut z = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Distinct contents per seed: every vector word, MXCSR's rounding mode and flush-to-zero bit, the x87 control word's precision and
/// rounding, and three x87 stack values differ from the initial configuration and from other seeds.
fn make_image(img: &mut FpImage, seed: u64) {
    let base = seed.wrapping_mul(4096);
    for (i, w) in img.ymm.iter_mut().enumerate() {
        *w = mix(base + i as u64);
    }
    for r in 0..32 {
        for w in 0..8 {
            img.zmm[r * 8 + w] = if r < 16 && w < 4 { img.ymm[r * 4 + w] } else { mix(base + 64 + (r * 8 + w) as u64) };
        }
    }
    for (i, k) in img.k.iter_mut().enumerate() {
        *k = mix(base + 400 + i as u64) as u16;
    }
    for (i, x) in img.x87.iter_mut().enumerate() {
        *x = (mix(base + 500 + i as u64) >> 2) | 1;
    }
    img.mxcsr = 0x1f80 | ((1 + seed % 3) as u32) << 13 | ((seed & 1) as u32) << 15;
    img.fcw = [0x027f, 0x007f, 0x0f7f, 0x0b7f, 0x077f][(seed % 5) as usize];
}

fn mismatch(what: &str, field: &str, got: u64, expected: u64) -> ! {
    log::error!("self-test: fp {}: {} reads {:#x}, expected {:#x}", what, field, got, expected);
    unsafe { sys_debug_exit(1) }
}

fn expect_eq(what: &str, field: &str, got: u64, expected: u64) {
    if got != expected {
        mismatch(what, field, got, expected);
    }
}

fn expect_words<T: Copy + Into<u64>>(what: &str, field: &str, got: &[T], expected: &[T]) {
    for (i, (g, e)) in got.iter().zip(expected).enumerate() {
        if (*g).into() != (*e).into() {
            log::error!("self-test: fp {}: {} word {} reads {:#x}, expected {:#x}", what, field, i, (*g).into(), (*e).into());
            unsafe { sys_debug_exit(1) };
        }
    }
}

/// Fails unless the calling thread's extended registers hold their initial configuration: x87 control word 0x37F, an empty x87
/// stack of zeros, MXCSR 0x1F80, and zero vector (and opmask) registers.
fn check_init(i: usize, what: &str) {
    let avx512 = regs::avx512();
    let s = slot(i);
    unsafe {
        regs::dump(&raw mut (*s).dump, avx512);
        let d = &(*s).dump;
        expect_eq(what, "FCW", d.fcw() as u64, 0x37f);
        expect_eq(what, "FSW", d.fsw() as u64, 0);
        expect_eq(what, "abridged FTW", d.ftw() as u64, 0);
        expect_eq(what, "MXCSR", d.mxcsr() as u64, 0x1f80);
        for r in 0..8 {
            expect_words(what, "ST", d.st(r), &[0u8; 10]);
        }
        expect_words(what, "ymm", &d.ymm, &[0u64; 64]);
        if avx512 {
            expect_words(what, "zmm", &d.zmm, &[0u64; 256]);
            expect_words(what, "k", &d.k, &[0u16; 8]);
        }
    }
}

/// Fails unless the calling thread, which has no floating point, reads no XINUSE bit beyond `CLEAN_IN_USE`: no FP content of a
/// thread that left the CPU stays in its registers. No check where the CPU does not report XINUSE.
fn check_clean(what: &str) {
    if let Some(in_use) = regs::in_use() {
        let clean = CLEAN_IN_USE.load(Ordering::SeqCst);
        if in_use & !clean != 0 {
            mismatch(what, "XINUSE", in_use, clean);
        }
    }
}

/// Loads the contents of `seed` into the calling thread's extended registers and records them as slot `i`'s baseline.
fn fill(i: usize, seed: u64) {
    let avx512 = regs::avx512();
    let s = slot(i);
    unsafe {
        make_image(&mut (*s).img, seed);
        regs::load(&raw const (*s).img, avx512);
        regs::dump(&raw mut (*s).base, avx512);
        let (b, img) = (&(*s).base, &(*s).img);
        let what = "loading a pattern";
        expect_eq(what, "FCW", b.fcw() as u64, img.fcw as u64);
        expect_eq(what, "x87 stack top", (b.fsw() >> 11 & 7) as u64, 5);
        expect_eq(what, "abridged FTW", b.ftw() as u64, 0xe0);
        expect_eq(what, "MXCSR", b.mxcsr() as u64, img.mxcsr as u64);
        expect_words(what, "ymm", &b.ymm, &img.ymm);
        if avx512 {
            expect_words(what, "zmm", &b.zmm, &img.zmm);
            expect_words(what, "k", &b.k, &img.k);
        }
    }
}

/// Fails unless the calling thread's extended registers still hold slot `i`'s baseline.
fn check(i: usize, what: &str) {
    let avx512 = regs::avx512();
    let s = slot(i);
    unsafe {
        regs::dump(&raw mut (*s).dump, avx512);
        let (d, b) = (&(*s).dump, &(*s).base);
        expect_eq(what, "FCW", d.fcw() as u64, b.fcw() as u64);
        expect_eq(what, "FSW", d.fsw() as u64, b.fsw() as u64);
        expect_eq(what, "abridged FTW", d.ftw() as u64, b.ftw() as u64);
        expect_eq(what, "MXCSR", d.mxcsr() as u64, b.mxcsr() as u64);
        for r in 0..8 {
            expect_words(what, "ST", d.st(r), b.st(r));
        }
        expect_words(what, "ymm", &d.ymm, &b.ymm);
        if avx512 {
            expect_words(what, "zmm", &d.zmm, &b.zmm);
            expect_words(what, "k", &d.k, &b.k);
        }
    }
}

fn yield_now() {
    ok(NR_SCHEDULE, unsafe { sys_schedule() });
}

fn exit_thread() -> ! {
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// Spins `cycles` TSC cycles without a syscall and counts the gaps longer than `PREEMPTION_GAP` between two TSC reads: another
/// thread ran meanwhile.
fn spin(cycles: u64) -> u64 {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    let (mut last, mut gaps) = (start, 0);
    loop {
        let now = unsafe { core::arch::x86_64::_rdtsc() };
        if now - last > PREEMPTION_GAP {
            gaps += 1;
        }
        last = now;
        if now - start >= cycles {
            return gaps;
        }
        core::hint::spin_loop();
    }
}

/// Yields until `done` holds (as `wait_yield`) and fails unless slot `i`'s registers survived every yield.
fn wait_checking(i: usize, what: &str, done: impl Fn() -> bool) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while !done() {
        if unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            log::error!("self-test: timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
        yield_now();
        check(i, what);
    }
}

// ---- The eight creation syscalls with the flag, in dom0's container -------------------------------------------------------------

/// A thread or the first thread of a process created with the flag by `test_fp_flag`: starts from the initial configuration, keeps a
/// pattern across yields, and then exits (a thread) or yields until dom0 kills its process.
extern "C" fn flag_child() -> ! {
    let kind = FLAG_KIND.load(Ordering::SeqCst);
    check_init(0, "a new thread created with the floating-point flag");
    fill(0, 100 + kind as u64);
    for _ in 0..3 {
        yield_now();
        check(0, "a thread created with the floating-point flag, across yields");
    }
    FLAG_DONE.store(true, Ordering::SeqCst);
    if kind < 2 {
        exit_thread();
    }
    loop {
        yield_now();
        check(0, "a thread created with the floating-point flag, across yields");
    }
}

/// Each of the six creation syscalls that create in dom0's container makes, with the flag, an FP thread that starts from the initial
/// configuration and keeps its content; the two container ones are covered by `test_fp_container` and `test_fp_fresh_container`. Every
/// creation syscall refuses an r15 with any other bit set.
fn test_fp_flag() {
    let (image, pages) = image_range();
    for nr in [NR_NEW_THREAD, NR_NEW_THREAD_WITH_ENDPOINT, NR_NEW_PROCESS, NR_NEW_PROCESS_SHARE_PCID, NR_NEW_PROCESS_WITH_ENDPOINT,
        NR_NEW_PROCESS_WITH_IOMMU_AND_ENDPOINT, NR_NEW_CONTAINER, NR_NEW_CONTAINER_WITH_ENDPOINT] {
        for flags in [2, 3, 1 << 63] {
            expect_error("a creation syscall with an r15 bit other than bit 0", unsafe { syscall8(nr, 0, 0, 0, 0, 0, 0, 0, 0, flags) }.rax, "InvalidArgument");
        }
    }
    for kind in 0..6 {
        // The two threads exit by themselves and keep stacks of their own; each process is killed before the next one starts.
        let stack = fp_stack([6, 7, 0, 0, 0, 0][kind]);
        FLAG_KIND.store(kind, Ordering::SeqCst);
        FLAG_DONE.store(false, Ordering::SeqCst);
        fund(6 + 3 * pages);
        let (nr, ret) = unsafe {
            match kind {
                0 => (NR_NEW_THREAD, sys_new_thread(entry(flag_child), stack, true)),
                1 => (NR_NEW_THREAD_WITH_ENDPOINT, sys_new_thread_with_endpoint(FP_ENDPOINT, entry(flag_child), stack, true)),
                2 => (NR_NEW_PROCESS, sys_new_process(image, pages, entry(flag_child), stack, true)),
                3 => (NR_NEW_PROCESS_SHARE_PCID, sys_new_process_share_pcid(image, pages, entry(flag_child), stack, true)),
                4 => (NR_NEW_PROCESS_WITH_ENDPOINT, sys_new_process_with_endpoint(image, pages, FP_ENDPOINT, entry(flag_child), stack, true)),
                _ => (NR_NEW_PROCESS_WITH_IOMMU_AND_ENDPOINT, sys_new_process_with_iommu_and_endpoint(image, pages, FP_ENDPOINT, entry(flag_child), stack, true)),
            }
        };
        ok(nr, ret);
        wait_yield("an FP thread created with the flag", || FLAG_DONE.load(Ordering::SeqCst));
        if kind >= 2 {
            // dom0's children: the plain child of `test_processes`, then this one.
            ok(NR_KILL_PROCESS, unsafe { sys_kill_process(1) });
        }
    }
}

/// An FP thread of the NMI test container that spins in user mode, checking its pattern between spins and recording its CPU, until the
/// container's root stops it: the root unmaps pages of the same process on the other CPU meanwhile, so the remote TLB flush NMIs reach
/// this thread's CPU while it runs.
extern "C" fn nmi_spinner() -> ! {
    fill(0, 90);
    while !NMI_STOP.load(Ordering::SeqCst) {
        NMI_CPU.store(current_cpu(), Ordering::SeqCst);
        spin(200_000);
        check(0, "an FP thread spinning in user mode while remote TLB flush NMIs reach its CPU");
        NMI_BEATS.fetch_add(1, Ordering::SeqCst);
    }
    NMI_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// Spins until `done` holds, failing after `WAIT_LIMIT`.
fn wait_spinning(what: &str, done: impl Fn() -> bool) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while !done() {
        if unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            log::error!("self-test: timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
        core::hint::spin_loop();
    }
}

/// The root thread of the NMI test container (without floating point) on `FP_CPU`, holding dom0's FP endpoint in descriptor 0:
/// receives CPU `NMI_SECOND_CPU` from dom0, starts the FP spinner, which waits on this CPU's shard, and brings the second CPU online,
/// which pulls the spinner, the container's only queued thread. Without ever yielding it then maps and unmaps one page of its process
/// `NMI_ROUNDS` times; the spinner's CPU holds the process's page table, so every unmap flushes that CPU's TLB with an NMI, and after
/// each the root waits for one more round of the spinner's checks. Counts the rounds in `NMI_REMOTE`.
extern "C" fn nmi_root() -> ! {
    fund(NMI_ROOT_QUOTA);
    let cpu = ok(NR_RECEIVE_CPU, unsafe { sys_receive_cpu(0) });
    if cpu != NMI_SECOND_CPU.load(Ordering::SeqCst) {
        log::error!("self-test: fp receive_cpu returned CPU {}, expected {}", cpu, NMI_SECOND_CPU.load(Ordering::SeqCst));
        unsafe { sys_debug_exit(1) };
    }
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(nmi_spinner), fp_stack(6), true) });
    ok(NR_CPU_ONLINE, unsafe { sys_cpu_online(cpu) });
    wait_spinning("the FP spinner to run on the second CPU of the NMI test container", || {
        NMI_CPU.load(Ordering::SeqCst) == cpu && NMI_BEATS.load(Ordering::SeqCst) >= 2
    });
    let mut remote = 0;
    for round in 0..NMI_ROUNDS {
        ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_FP_NMI, 1) });
        unsafe { (VA_FP_NMI as *mut u64).write_volatile(round as u64) };
        let beats = NMI_BEATS.load(Ordering::SeqCst);
        ok(NR_UNMAP_4K, unsafe { sys_unmap_4k(VA_FP_NMI, 1) });
        wait_spinning("a round of the FP spinner after an unmap", || NMI_BEATS.load(Ordering::SeqCst) != beats);
        if NMI_CPU.load(Ordering::SeqCst) != current_cpu() {
            remote += 1;
        }
    }
    NMI_STOP.store(true, Ordering::SeqCst);
    wait_spinning("the FP spinner to end", || NMI_DONE.load(Ordering::SeqCst));
    NMI_REMOTE.store(remote, Ordering::SeqCst);
    yield_forever()
}

/// Remote TLB flushes (NMIs) to a CPU that runs an FP thread in user mode, in a child container that owns `FP_CPU` and
/// `NMI_SECOND_CPU` (`nmi_root`). Returns the second CPU and the unmaps during which the spinner ran on it.
fn test_fp_nmi() -> (usize, usize) {
    NMI_STOP.store(false, Ordering::SeqCst);
    NMI_REMOTE.store(usize::MAX, Ordering::SeqCst);
    let (image, pages) = image_range();
    let second = if current_cpu() == 2 { 1 } else { 2 };
    NMI_SECOND_CPU.store(second, Ordering::SeqCst);
    // The root process's own quota, and the pool from which the root thread takes its `NMI_ROOT_QUOTA` (nothing else in the
    // container draws 4K quota).
    let funding = CONTAINER_PROCESS_QUOTA + NMI_ROOT_QUOTA;
    prepare_container(funding);
    wait_off(second);
    let ret = unsafe { sys_new_container_with_endpoint(image, pages, funding, CONTAINER_PROCESS_QUOTA, FP_CPU, FP_ENDPOINT, entry(nmi_root), fp_stack(1), false) };
    ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, FP_CPU) });
    ok(NR_SEND_CPU, unsafe { sys_send_cpu(FP_ENDPOINT, second) });
    wait_yield("the NMI test container", || NMI_REMOTE.load(Ordering::SeqCst) != usize::MAX);
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    let ret = unsafe { sys_cpu_online(second) };
    if ret < 0 && error_name(ret) != "ErrorCpuNotOff" {
        fail("cpu_online of the NMI test container's second CPU after the kill", ret);
    }
    let remote = NMI_REMOTE.load(Ordering::SeqCst);
    if remote != NMI_ROUNDS {
        log::error!("self-test: fp the FP spinner ran on the other CPU during only {} of {} unmaps", remote, NMI_ROUNDS);
        unsafe { sys_debug_exit(1) };
    }
    (second, remote)
}

// ---- The per-CPU tests: container 1 on `FP_CPU`, root thread with the flag --------------------------------------------------------

/// The root thread of the first FP container, an FP thread on `FP_CPU` holding dom0's FP endpoint in descriptor 0. It runs the
/// per-CPU tests one after another and checks its own pattern after each; dom0 logs each result from `STAGE`.
extern "C" fn fp_root() -> ! {
    check_init(1, "the root thread of a container created with the floating-point flag");
    fill(1, 1);
    // Initial state and exit: D0 dirties the CPU, then two new FP threads run right after it and exit.
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(d0_thread), fp_stack(2), true) });
    // Blocked: only D0 and the threads it creates run on this CPU until D0 wakes the root.
    ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(0) });
    check(1, "the FP root thread after it blocked");
    STAGE.store(1, Ordering::SeqCst);

    // Yields and timer preemption: two FP threads with different contents and a thread without floating point take turns.
    DONE.store(0, Ordering::SeqCst);
    PLAIN_DONE.store(false, Ordering::SeqCst);
    fund(3);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(spin_a), fp_stack(2), true) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(spin_b), fp_stack(3), true) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(plain_yielder), fp_stack(4), false) });
    wait_checking(1, "the FP root thread while FP and plain threads take turns", || DONE.load(Ordering::SeqCst) == 2 && PLAIN_DONE.load(Ordering::SeqCst));
    STAGE.store(2, Ordering::SeqCst);

    // Blocking IPC and call / reply between FP threads, then calls from a thread without floating point to the FP server.
    DONE.store(0, Ordering::SeqCst);
    PLAIN_DONE.store(false, Ordering::SeqCst);
    fund(7);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(1) });
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(2) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(ipc_sender), fp_stack(2), true) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(ipc_receiver), fp_stack(3), true) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(2, entry(call_server), fp_stack(4), true) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(2, entry(call_client), fp_stack(5), true) });
    wait_checking(1, "the FP root thread during the IPC tests", || DONE.load(Ordering::SeqCst) == 3);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(2, entry(plain_caller), fp_stack(6), false) });
    wait_checking(1, "the FP root thread during the IPC tests", || DONE.load(Ordering::SeqCst) == 4 && PLAIN_DONE.load(Ordering::SeqCst));
    STAGE.store(3, Ordering::SeqCst);

    // CPU offline: dom0 takes this CPU Off while it runs one of two yielding FP threads and brings it back online.
    fund(1);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(offline_worker), fp_stack(2), true) });
    wait_checking(1, "the FP root thread while its CPU goes Off and online", || OFFLINE_DONE.load(Ordering::SeqCst));
    STAGE.store(4, Ordering::SeqCst);

    // Threads created without the flag are stopped at their first SSE, AVX, x87, xsave64 or (where enabled) AVX-512 instruction; an FP
    // thread that raises #XM ends.
    fund(6);
    for kind in [PROBE_SSE, PROBE_AVX, PROBE_X87, PROBE_XSAVE, PROBE_AVX512] {
        if kind == PROBE_AVX512 && !regs::avx512() {
            continue;
        }
        PROBE_KIND.store(kind, Ordering::SeqCst);
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(2, entry(probe_worker), fp_stack(2), false) });
        expect_error("a call to a thread without floating point that runs an FP instruction", unsafe { sys_call(2) }, "ErrorIpcCalleeExited");
        check(1, "the FP root thread after a thread without floating point was stopped");
    }
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(2, entry(simd_fault_worker), fp_stack(2), true) });
    expect_error("a call to an FP thread that raises a SIMD exception", unsafe { sys_call(2) }, "ErrorIpcCalleeExited");
    check(1, "the FP root thread after an FP thread raised a SIMD exception");
    STAGE.store(5, Ordering::SeqCst);

    // Breakpoints: an FP thread executes `int3` between yields to this thread.
    fund(1);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(breakpoint_worker), fp_stack(2), true) });
    wait_checking(1, "the FP root thread while an FP thread executes int3", || BREAKPOINT_DONE.load(Ordering::SeqCst));
    STAGE.store(6, Ordering::SeqCst);

    // A parked FP thread of a child process is killed; the next new FP thread, of another child process, most likely takes its page.
    let (image, pages) = image_range();
    fund(2 * (4 + 3 * pages));
    let ret = unsafe { syscall8(NR_NEW_PROCESS_WITH_ENDPOINT, image, pages, 1, entry(parked_child), fp_stack(2), 0, 0, 0, 1) };
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, ret.rax);
    KILLED_PAGE.store(ret.rdx, Ordering::SeqCst);
    wait_checking(1, "the FP root thread while its child's FP thread parks", || PARKED.load(Ordering::SeqCst));
    let ret = retry("the parked FP thread to block", "ErrorIpcNoPeer", || unsafe { sys_receive_empty_no_block(1) });
    expect_error("receive_empty_no_block next to a blocked FP receiver", ret, "ErrorIpcSameDirection");
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    let ret = unsafe { syscall8(NR_NEW_PROCESS_WITH_ENDPOINT, image, pages, 1, entry(reuse_child), fp_stack(3), 0, 0, 0, 1) };
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, ret.rax);
    NEXT_PAGE.store(ret.rdx, Ordering::SeqCst);
    wait_checking(1, "the FP root thread while a new FP thread starts after the kill", || REUSE_DONE.load(Ordering::SeqCst));
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    check(1, "the FP root thread after killing two child processes");
    STAGE.store(7, Ordering::SeqCst);

    // Page faults of FP threads, handled by a pager thread of this process with or without floating point, handed to it or queued
    // while another FP thread runs on this CPU; the worker resumes with its content.
    fund(1);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(FAULT_ENDPOINT) });
    for case in 0..FAULT_CASES {
        FAULT_CASE.store(case, Ordering::SeqCst);
        FAULT_WORKER_DONE.store(false, Ordering::SeqCst);
        FAULT_PAGER_DONE.store(false, Ordering::SeqCst);
        BYSTANDER_STOP.store(false, Ordering::SeqCst);
        BYSTANDER_DONE.store(false, Ordering::SeqCst);
        let pager_fp = case == FAULT_QUEUED_FP || case == FAULT_HANDOFF_FP;
        if fault_queued(case) {
            fund(3);
            ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(fault_bystander), fp_stack(4), true) });
            ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(FAULT_ENDPOINT, entry(fault_worker), fp_stack(2), true) });
            // The worker's fault call waits in the endpoint's queue: no pager receives yet.
            let ret = retry("an FP worker's page-fault call to queue", "ErrorIpcNoPeer", || unsafe { sys_send_empty_no_block(FAULT_ENDPOINT) });
            expect_error("send_empty_no_block on a queued page-fault call", ret, "ErrorIpcSameDirection");
            let rounds = BYSTANDER_ROUNDS.load(Ordering::SeqCst);
            wait_checking(1, "the FP root thread while an FP worker's page fault waits", || BYSTANDER_ROUNDS.load(Ordering::SeqCst) >= rounds + 3);
            ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(FAULT_ENDPOINT, entry(fault_pager), fp_stack(3), pager_fp) });
        } else {
            fund(2);
            ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(FAULT_ENDPOINT, entry(fault_pager), fp_stack(3), pager_fp) });
            ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(FAULT_ENDPOINT, entry(fault_worker), fp_stack(2), true) });
        }
        wait_checking(1, "the FP root thread during a page fault of an FP worker", || FAULT_WORKER_DONE.load(Ordering::SeqCst) && FAULT_PAGER_DONE.load(Ordering::SeqCst));
        if fault_queued(case) {
            BYSTANDER_STOP.store(true, Ordering::SeqCst);
            wait_checking(1, "the FP root thread while the FP bystander ends", || BYSTANDER_DONE.load(Ordering::SeqCst));
        }
    }
    STAGE.store(8, Ordering::SeqCst);

    // FP threads ended by #MF, #XM, a page fault without a pager, and a pager's usize reply or exit, each serving a call of a thread
    // without floating point; then FP threads that block on a receive and by a queued page fault next to that thread. This root does
    // not compete with it: it blocks until that thread is done, so that thread is the first on this CPU after each end or block.
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(end_caller), fp_stack(2), false) });
    ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(1) });
    check(1, "the FP root thread after FP threads ended by faults and blocked");
    STAGE.store(10, Ordering::SeqCst);

    // The kill: a blocked, a scheduled and a running FP thread on this CPU when dom0 kills the container from another CPU.
    KILL_READY.store(0, Ordering::SeqCst);
    fund(3);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(kill_blocked), fp_stack(2), true) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(kill_scheduled), fp_stack(3), true) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(kill_running), fp_stack(4), true) });
    STAGE.store(11, Ordering::SeqCst);
    // Blocked for good: dom0 never sends on its FP endpoint.
    let ret = unsafe { sys_receive_empty(0) };
    fail("the blocked FP root thread was woken", ret)
}

/// D0: dirties the CPU, then creates two FP threads in turn, each switched in right after D0, and checks its own content throughout.
extern "C" fn d0_thread() -> ! {
    check_init(2, "a new FP thread switched in after an FP thread blocked");
    fill(2, 2);
    fund(2);
    DONE.store(0, Ordering::SeqCst);
    for n in 1..=2 {
        ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(fresh_after_dirty), fp_stack(3), true) });
        wait_checking(2, "an FP thread while new FP threads start and exit", || DONE.load(Ordering::SeqCst) == n);
    }
    ok(NR_SEND_EMPTY, unsafe { sys_send_empty(0) });
    exit_thread()
}

/// A new FP thread that D0's yield switches in: it must see the initial configuration, not D0's content; then it keeps its own
/// content across yields and exits.
extern "C" fn fresh_after_dirty() -> ! {
    check_init(3, "a new FP thread switched in right after another FP thread dirtied the CPU");
    fill(3, 3 + DONE.load(Ordering::SeqCst) as u64);
    for _ in 0..3 {
        yield_now();
        check(3, "an FP thread across yields to another FP thread");
    }
    DONE.fetch_add(1, Ordering::SeqCst);
    exit_thread()
}

fn spin_worker(i: usize, seed: u64) -> ! {
    fill(i, seed);
    let mut gaps = 0;
    for _ in 0..SPIN_ROUNDS {
        gaps += spin(SPIN_CYCLES);
        check(i, "an FP thread across timer preemption");
        yield_now();
        check(i, "an FP thread across a yield");
    }
    PREEMPTIONS.fetch_add(gaps, Ordering::SeqCst);
    DONE.fetch_add(1, Ordering::SeqCst);
    exit_thread()
}

extern "C" fn spin_a() -> ! {
    spin_worker(2, 4)
}

extern "C" fn spin_b() -> ! {
    spin_worker(3, 5)
}

/// A thread without floating point that takes turns with the FP threads until both spinners are done.
extern "C" fn plain_yielder() -> ! {
    while DONE.load(Ordering::SeqCst) < 2 {
        yield_now();
        check_clean("a thread without floating point switched in after FP threads");
    }
    PLAIN_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// Sends on its descriptor 0 (the root's endpoint 1), blocking whenever the receiver does not wait yet.
extern "C" fn ipc_sender() -> ! {
    fill(2, 6);
    for _ in 0..IPC_ROUNDS {
        ok(NR_SEND_EMPTY, unsafe { sys_send_empty(0) });
        check(2, "an FP thread across a blocking send");
    }
    DONE.fetch_add(1, Ordering::SeqCst);
    exit_thread()
}

extern "C" fn ipc_receiver() -> ! {
    fill(3, 7);
    for _ in 0..IPC_ROUNDS {
        ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(0) });
        check(3, "an FP thread across a blocking receive");
    }
    DONE.fetch_add(1, Ordering::SeqCst);
    exit_thread()
}

/// Serves `CALL_ROUNDS` calls of the FP client and `PLAIN_CALLS` of a thread without floating point on descriptor 0 (the root's
/// endpoint 2), replying each value plus one; the calls switch to this thread directly and the replies back.
extern "C" fn call_server() -> ! {
    fill(4, 8);
    let mut value = ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    for round in 0..CALL_ROUNDS + PLAIN_CALLS {
        check(4, "an FP call server across a call");
        if round + 1 == CALL_ROUNDS + PLAIN_CALLS {
            ok(NR_REPLY_USIZE, unsafe { sys_reply_usize(value + 1) });
        } else {
            value = ok(NR_REPLY_AND_RECEIVE_USIZE, unsafe { sys_reply_and_receive_usize(0, value + 1) });
        }
    }
    check(4, "an FP call server after its last reply");
    DONE.fetch_add(1, Ordering::SeqCst);
    exit_thread()
}

extern "C" fn call_client() -> ! {
    fill(5, 9);
    for i in 0..CALL_ROUNDS {
        ok_eq(NR_CALL_USIZE, unsafe { sys_call_usize(0, i) }, i + 1);
        check(5, "an FP caller across a call / reply round trip");
    }
    DONE.fetch_add(1, Ordering::SeqCst);
    exit_thread()
}

/// A thread without floating point calling the FP server.
extern "C" fn plain_caller() -> ! {
    for i in 0..PLAIN_CALLS {
        ok_eq(NR_CALL_USIZE, unsafe { sys_call_usize(0, 1000 + i) }, 1001 + i);
        check_clean("a thread without floating point after the FP server replied");
    }
    PLAIN_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// An FP thread that yields and checks its content until dom0 has taken `FP_CPU` Off and brought it back online, then a few more
/// rounds: the CPU went Off while it or the FP root ran there.
extern "C" fn offline_worker() -> ! {
    fill(2, 15);
    OFFLINE_READY.store(true, Ordering::SeqCst);
    let mut after = 0;
    while after < 3 {
        yield_now();
        check(2, "an FP thread across its CPU going Off and online");
        if OFFLINE_BACK.load(Ordering::SeqCst) {
            after += 1;
        }
    }
    OFFLINE_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// An FP thread holding the root's endpoint 2 in descriptor 0: takes a call, loads a pattern and raises #XM, which must end it while
/// it serves the call.
extern "C" fn simd_fault_worker() -> ! {
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    fill(5, 16);
    unsafe { regs::simd_fault() };
    log::error!("self-test: fp a SIMD divide-by-zero with the exception unmasked did not stop the thread");
    unsafe { sys_debug_exit(1) }
}

/// Executes `int3` with `regs` in the general registers that inline assembly can name and returns what they hold after it.
fn int3(mut regs: [u64; 13]) -> [u64; 13] {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m] = &mut regs;
    unsafe {
        core::arch::asm!("int3", inout("rax") *a, inout("rcx") *b, inout("rdx") *c, inout("rsi") *d, inout("rdi") *e, inout("r8") *f, inout("r9") *g,
            inout("r10") *h, inout("r11") *i, inout("r12") *j, inout("r13") *k, inout("r14") *l, inout("r15") *m, options(nomem, nostack));
    }
    regs
}

/// An FP thread that executes `int3`, which the kernel logs and returns from, each time between two yields to the FP root: the first
/// leaves its content in the save area of its thread page, the second saves its registers there again and loads them back. Its
/// registers must be unchanged after each step. They do not show every write of a handler that runs in the thread page: a save may
/// rewrite what it overwrote, or it may hit only bytes no enabled component uses. The kernel's `breakpoint` handler therefore asserts
/// that it runs on the exception stack, and this test takes it there from ring 3.
extern "C" fn breakpoint_worker() -> ! {
    fill(2, 17);
    for round in 0..BREAKPOINTS {
        yield_now();
        check(2, "an FP thread across a yield before int3");
        let regs = core::array::from_fn(|r| mix((17 * 4096 + 600 + 16 * round + r) as u64));
        expect_words("an FP thread after int3", "general register", &int3(regs), &regs);
        check(2, "an FP thread after int3");
        yield_now();
        check(2, "an FP thread across a yield after int3");
    }
    BREAKPOINT_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// A thread created without floating point, holding the root's endpoint 2 (or the probe root's endpoint 0) in descriptor 0: takes a
/// call and runs probe `PROBE_KIND`, which must end it while it serves the call.
extern "C" fn probe_worker() -> ! {
    let kind = PROBE_KIND.load(Ordering::SeqCst);
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    // xsave64's area: a 64-byte aligned buffer larger than any save image (it is not written: the instruction faults first).
    unsafe { regs::probe(kind, (&raw mut (*slot(5)).dump).cast::<u8>()) };
    log::error!("self-test: fp {} instruction ran in a thread created without floating point", PROBE_NAMES[kind]);
    unsafe { sys_debug_exit(1) }
}

fn fault_queued(case: usize) -> bool {
    case != FAULT_HANDOFF_PLAIN && case != FAULT_HANDOFF_FP
}

/// The word the pager of page-fault case `case` writes at the start of the worker's page.
fn fault_word(case: usize) -> u64 {
    0xfa17_0000_0000 ^ case as u64
}

/// The FP worker of a page-fault case, holding the root's pager endpoint in descriptor 0, which it names as its pager endpoint: loads
/// a pattern, waits for the pager when the case hands the fault off, and reads its unmapped page. The pager resumes it; it must come
/// back with its pattern and the pager's word. In a queued case it then calls the pager, which exits while serving the call.
extern "C" fn fault_worker() -> ! {
    let case = FAULT_CASE.load(Ordering::SeqCst);
    fill(2, 40 + case as u64);
    ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
    if !fault_queued(case) {
        let ret = retry("an FP worker's pager to wait for a call", "ErrorIpcNoPeer", || unsafe { sys_receive_empty_no_block(0) });
        expect_error("receive_empty_no_block on a waiting pager", ret, "ErrorIpcSameDirection");
    }
    check(2, "an FP thread right before its page fault");
    let va = VA_FP_FAULT + case * 4096;
    let value = unsafe { (va as *const u64).read_volatile() };
    check(2, FAULT_CHECKS[case]);
    expect_eq(FAULT_CHECKS[case], "the faulting read", value, fault_word(case));
    if fault_queued(case) {
        expect_error("a call to the pager that exits while serving it", unsafe { sys_call(0) }, "ErrorIpcCalleeExited");
        check(2, "an FP thread after its call to the pager that handled its page fault ended");
    }
    FAULT_WORKER_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

const FAULT_CHECKS: [&str; FAULT_CASES] = [
    "an FP thread resumed after its page fault, handed to a waiting pager without floating point, was handled",
    "an FP thread resumed after its page fault, queued while another FP thread ran, was handled by an FP pager",
    "an FP thread resumed after its page fault, handed to a waiting FP pager, was handled",
    "an FP thread resumed after its page fault, queued while another FP thread ran, was handled by a pager without floating point",
];

/// The pager of a page-fault case, holding the root's pager endpoint in descriptor 0, created with floating point (loading its own
/// pattern) or without: receives the worker's fault (blocking for it when the case hands it off, accepting the queued call otherwise),
/// checks the message, maps the page and writes its word, and resumes the worker with `reply` (handed-off cases: it keeps the CPU and
/// yields) or `reply_and_receive` (queued cases: it hands the CPU to the worker and waits for the worker's call, then exits while
/// serving it). Throughout it checks its own pattern, or, without floating point, that no FP content is left on the CPU.
extern "C" fn fault_pager() -> ! {
    let case = FAULT_CASE.load(Ordering::SeqCst);
    let fp = case == FAULT_QUEUED_FP || case == FAULT_HANDOFF_FP;
    let mine = |what: &str| if fp { check(3, what) } else { check_clean(what) };
    if fp {
        fill(3, 50 + case as u64);
    }
    let va = VA_FP_FAULT + case * 4096;
    let fault = unsafe { syscall1(NR_RECEIVE_CALL, 0) };
    let error_code = ok(NR_RECEIVE_CALL, fault.rax);
    mine("a pager after it received the page fault of an FP thread");
    if error_code & 0b111 != 0b100 || fault.rdx != va {
        log::error!("self-test: fp page fault message: error code {:#x}, address {:#x}; expected a user read of the absent page {:#x}", error_code, fault.rdx, va);
        unsafe { sys_debug_exit(1) };
    }
    fund(4);
    ok(NR_MMAP_4K, unsafe { sys_mmap_4k(va, 1) });
    unsafe { (va as *mut u64).write_volatile(fault_word(case)) };
    if fault_queued(case) {
        ok_eq(NR_REPLY_AND_RECEIVE, unsafe { sys_reply_and_receive(0) }, 0);
        mine("a pager after its reply_and_receive handed the CPU to the FP worker and the worker called it");
    } else {
        ok_eq(NR_REPLY, unsafe { sys_reply() }, 0);
        mine("a pager after its reply scheduled the FP worker");
        for _ in 0..3 {
            yield_now();
            mine("a pager across yields to the FP worker it resumed");
        }
    }
    FAULT_PAGER_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// An FP thread with its own pattern that yields and checks it while a queued page fault of the FP worker waits for its pager.
extern "C" fn fault_bystander() -> ! {
    fill(4, 60 + FAULT_CASE.load(Ordering::SeqCst) as u64);
    while !BYSTANDER_STOP.load(Ordering::SeqCst) {
        yield_now();
        check(4, "an FP thread running while the page fault of another FP thread waits for its pager");
        BYSTANDER_ROUNDS.fetch_add(1, Ordering::SeqCst);
    }
    BYSTANDER_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// The caller of the fault-exit tests, without floating point, holding the root's endpoint 1 in descriptor 0: makes its own endpoint
/// in descriptor 1 and, for each way, an FP worker holding it, calls it, and is the first thread on this CPU after the worker's fault
/// ends it: no FP content may be left. Then a new FP thread starts in the initial configuration, the block tests run, and the root is
/// woken.
extern "C" fn end_caller() -> ! {
    fund(2 + END_KINDS);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(1) });
    for kind in 0..END_KINDS {
        END_KIND.store(kind, Ordering::SeqCst);
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(end_worker), fp_stack(3), true) });
        expect_error("a call to an FP thread that a fault ends", unsafe { sys_call(1) }, "ErrorIpcCalleeExited");
        check_clean(END_CHECKS[kind]);
    }
    END_FRESH_DONE.store(false, Ordering::SeqCst);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(end_fresh), fp_stack(3), true) });
    wait_yield("a new FP thread after FP threads ended by faults", || END_FRESH_DONE.load(Ordering::SeqCst));
    STAGE.store(9, Ordering::SeqCst);
    // The block tests: an FP thread blocks, and this thread, the only other one scheduled on the CPU, runs next and checks the CPU after
    // every yield; then it wakes the FP thread (a send, or as its pager: accepts the queued fault, maps the page and replies), which
    // must come back with its pattern, and is the first thread again after the FP thread exits.
    fund(2 + 4);
    for kind in [BLOCK_RECEIVE, BLOCK_PAGE_FAULT] {
        BLOCK_KIND.store(kind, Ordering::SeqCst);
        BLOCK_PARKED.store(false, Ordering::SeqCst);
        BLOCK_DONE.store(false, Ordering::SeqCst);
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(block_worker), fp_stack(3), true) });
        yield_checking_clean(BLOCK_CHECKS[kind], || BLOCK_PARKED.load(Ordering::SeqCst));
        if kind == BLOCK_RECEIVE {
            let ret = retry("an FP thread to block on its receive", "ErrorIpcNoPeer", || unsafe { sys_receive_empty_no_block(1) });
            expect_error("receive_empty_no_block next to a blocked FP receiver", ret, "ErrorIpcSameDirection");
            check_clean(BLOCK_CHECKS[kind]);
            ok(NR_SEND_EMPTY, unsafe { sys_send_empty(1) });
        } else {
            let ret = retry("an FP thread's page-fault call to queue", "ErrorIpcNoPeer", || unsafe { sys_send_empty_no_block(1) });
            expect_error("send_empty_no_block on a queued page-fault call", ret, "ErrorIpcSameDirection");
            check_clean(BLOCK_CHECKS[kind]);
            let va = block_fault_va();
            let fault = unsafe { syscall1(NR_RECEIVE_CALL, 1) };
            let error_code = ok(NR_RECEIVE_CALL, fault.rax);
            if error_code & 0b111 != 0b100 || fault.rdx != va {
                log::error!("self-test: fp page fault message: error code {:#x}, address {:#x}; expected a user read of the absent page {:#x}", error_code, fault.rdx, va);
                unsafe { sys_debug_exit(1) };
            }
            ok(NR_MMAP_4K, unsafe { sys_mmap_4k(va, 1) });
            unsafe { (va as *mut u64).write_volatile(fault_word(FAULT_CASES)) };
            ok_eq(NR_REPLY, unsafe { sys_reply() }, 0);
        }
        yield_checking_clean("the thread without floating point that runs first after an FP thread it woke exited", || BLOCK_DONE.load(Ordering::SeqCst));
    }
    ok(NR_SEND_EMPTY, unsafe { sys_send_empty(0) });
    exit_thread()
}

const BLOCK_CHECKS: [&str; 2] = [
    "the thread without floating point that runs first after an FP thread blocked on a receive",
    "the thread without floating point that runs first after an FP thread blocked by its page fault",
];

fn block_fault_va() -> usize {
    VA_FP_FAULT + (FAULT_CASES + END_KINDS) * 4096
}

/// Yields until `done` holds, checking after every yield that no FP content is left on the CPU.
fn yield_checking_clean(what: &str, done: impl Fn() -> bool) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    loop {
        yield_now();
        check_clean(what);
        if done() {
            return;
        }
        if unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            log::error!("self-test: timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
    }
}

/// The FP thread of a block test, holding `end_caller`'s endpoint in descriptor 0: loads a pattern and blocks by `BLOCK_KIND`; when
/// `end_caller` wakes it, it must come back with its pattern (and, after its page fault, read `end_caller`'s word), and exits.
extern "C" fn block_worker() -> ! {
    let kind = BLOCK_KIND.load(Ordering::SeqCst);
    fill(5, 80 + kind as u64);
    if kind == BLOCK_RECEIVE {
        BLOCK_PARKED.store(true, Ordering::SeqCst);
        ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(0) });
        check(5, "an FP thread woken after it blocked on a receive");
    } else {
        ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
        BLOCK_PARKED.store(true, Ordering::SeqCst);
        let value = unsafe { (block_fault_va() as *const u64).read_volatile() };
        check(5, "an FP thread resumed after its page fault queued for its pager");
        expect_eq("an FP thread resumed after its page fault queued for its pager", "the faulting read", value, fault_word(FAULT_CASES));
    }
    BLOCK_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

const END_CHECKS: [&str; END_KINDS] = [
    "the thread without floating point that runs first after an FP thread ended by #MF",
    "the thread without floating point that runs first after an FP thread ended by #XM",
    "the thread without floating point that runs first after an FP thread ended by a page fault without a pager",
    "the thread without floating point that runs first after an FP thread ended by a usize reply to its page fault",
    "the thread without floating point that runs first after an FP thread ended by the exit of the pager holding its page fault",
];

/// An FP worker of the fault-exit tests, holding the caller's endpoint in descriptor 0: takes the call, loads a pattern, and faults by
/// `END_KIND`, which must end it while it serves the call. For the two pager kinds it first starts a pager without floating point on
/// that endpoint and names the endpoint as its pager endpoint; the fault is handed to the pager, which ends it (EndThread when the
/// worker is switched back in).
extern "C" fn end_worker() -> ! {
    let kind = END_KIND.load(Ordering::SeqCst);
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    fill(5, 70 + kind as u64);
    let va = VA_FP_FAULT + (FAULT_CASES + kind) * 4096;
    match kind {
        END_X87 => unsafe { regs::x87_fault() },
        END_SIMD => unsafe { regs::simd_fault() },
        END_PAGE_FAULT => {
            ok(NR_SET_PAGER, unsafe { sys_set_pager(NO_PAGER) });
            let _ = unsafe { (va as *const u64).read_volatile() };
        }
        _ => {
            fund(1);
            ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(end_pager), fp_stack(4), false) });
            let ret = retry("the pager of an FP worker to wait for a call", "ErrorIpcNoPeer", || unsafe { sys_receive_empty_no_block(0) });
            expect_error("receive_empty_no_block on a waiting pager", ret, "ErrorIpcSameDirection");
            ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
            check(5, "an FP thread right before its page fault");
            let _ = unsafe { (va as *const u64).read_volatile() };
        }
    }
    log::error!("self-test: fp {} did not end the FP thread", END_NAMES[kind]);
    unsafe { sys_debug_exit(1) }
}

/// The pager of the two pager kinds of the fault-exit tests, without floating point: receives the FP worker's page fault, sees no FP
/// content on the CPU, and ends the worker with a usize reply or by exiting while it holds the fault.
extern "C" fn end_pager() -> ! {
    let kind = END_KIND.load(Ordering::SeqCst);
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    check_clean("a pager without floating point handed the page fault of an FP thread");
    if kind == END_PAGER_USIZE {
        ok_eq(NR_REPLY_USIZE, unsafe { sys_reply_usize(1) }, 0);
    }
    exit_thread()
}

extern "C" fn end_fresh() -> ! {
    check_init(5, "a new FP thread after FP threads ended by faults");
    fill(5, 73);
    for _ in 0..3 {
        yield_now();
        check(5, "an FP thread across yields to a thread without floating point");
    }
    END_FRESH_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// The first thread of a child process of the first FP container, holding the root's endpoint 1: fills its registers and blocks for
/// good, until the root kills its process.
extern "C" fn parked_child() -> ! {
    check_init(2, "the FP thread of a child process");
    fill(2, 13);
    PARKED.store(true, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    fail("the parked FP thread was woken", ret)
}

/// The first thread of the next child process, created right after the parked FP thread's process was killed: starts in the initial
/// configuration whether or not it got the killed thread's page, keeps its content, and blocks until the root kills its process.
extern "C" fn reuse_child() -> ! {
    check_init(3, "a new FP thread created right after a parked FP thread was killed");
    fill(3, 14);
    for _ in 0..3 {
        yield_now();
        check(3, "an FP thread across yields to the FP root");
    }
    REUSE_DONE.store(true, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    fail("the blocked FP thread was woken", ret)
}

extern "C" fn kill_blocked() -> ! {
    fill(2, 10);
    KILL_READY.fetch_or(1, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    fail("the blocked FP thread was woken", ret)
}

extern "C" fn kill_scheduled() -> ! {
    fill(3, 11);
    KILL_READY.fetch_or(2, Ordering::SeqCst);
    loop {
        yield_now();
        check(3, "a scheduled FP thread before the kill");
    }
}

/// Spins in user mode without a syscall, checking its content: the thread the kill finds running on `FP_CPU`.
extern "C" fn kill_running() -> ! {
    fill(4, 12);
    KILL_READY.fetch_or(4, Ordering::SeqCst);
    loop {
        spin(1_000_000);
        check(4, "a running FP thread before the kill");
        KILL_BEATS.fetch_add(1, Ordering::SeqCst);
    }
}

// ---- After the kill: container 2 (root without the flag) and container 3 (root with it) on `FP_CPU` -------------------------------

/// The root thread of the second FP container, without floating point and the first thread on `FP_CPU` after the kill: a thread
/// without floating point that runs SSE there must be stopped (the kill left CR0.TS set), and a new FP thread there must see the
/// initial configuration. It makes its own endpoint, as `new_container` gives it none.
extern "C" fn probe_root() -> ! {
    check_clean("the first thread without floating point on the CPU of a killed running FP thread");
    fund(3);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(0) });
    PROBE_KIND.store(PROBE_SSE, Ordering::SeqCst);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(probe_worker), fp_stack(2), false) });
    expect_error("a call to a thread without floating point that runs SSE on the CPU of the killed FP thread", unsafe { sys_call(0) }, "ErrorIpcCalleeExited");
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(fresh_after_kill), fp_stack(3), true) });
    wait_yield("a new FP thread on the CPU of the killed FP thread", || FRESH_DONE.load(Ordering::SeqCst));
    PROBE_ROOT_DONE.store(true, Ordering::SeqCst);
    yield_forever()
}

extern "C" fn fresh_after_kill() -> ! {
    check_init(2, "a new FP thread on the CPU of a killed FP thread");
    fill(2, 20);
    for _ in 0..3 {
        yield_now();
        check(2, "an FP thread across yields to a thread without floating point");
    }
    FRESH_DONE.store(true, Ordering::SeqCst);
    exit_thread()
}

/// The root thread of the third FP container (`new_container` with the flag): starts from the initial configuration and keeps its
/// content until dom0 kills the container.
extern "C" fn fresh_root() -> ! {
    check_init(2, "the root thread of a container created with the floating-point flag");
    fill(2, 21);
    for _ in 0..3 {
        yield_now();
        check(2, "an FP root thread across yields");
    }
    ROOT_DONE.store(true, Ordering::SeqCst);
    loop {
        yield_now();
        check(2, "an FP root thread across yields");
    }
}

// ---- The zombie: a container on `FP_CPU` whose FP root thread exits while dom0 kills the container -------------------------------

/// The FP root thread of a zombie test container, holding dom0's FP endpoint in descriptor 0. It loads a pattern, makes a child process
/// whose `ZOMBIE_CHILD_THREADS` threads block for good (the kill walk takes the child process before the root's threads, which keeps
/// the window after the root's exit open), a thread without floating point and an older FP thread, both yielding. Then it polls
/// `new_endpoint` into its occupied descriptor 0 without yielding until the kill of its container makes it return ErrorContainerKilled,
/// and exits with its registers dirty: the kernel refuses the exit and makes it a zombie, unless its killer has already marked it, in
/// which case `thread_exit` returns and the running-to-idle IPI takes it. While it polls, the run queue of the CPU holds the thread
/// without floating point and then the older FP thread (each yields once per turn), so after its exit they run in that order.
extern "C" fn zombie_root() -> ! {
    check_init(1, "the FP root thread of a zombie test container");
    fill(1, 30);
    let (image, pages) = image_range();
    fund(4 + 3 * pages + 2);
    let ret = unsafe { syscall8(NR_NEW_PROCESS_WITH_ENDPOINT, image, pages, 0, entry(zombie_child), fp_stack(2), 0, 0, 0, 1) };
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, ret.rax);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(zombie_plain), fp_stack(4), false) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(zombie_older), fp_stack(5), true) });
    wait_checking(1, "the FP root thread of a zombie test container while its threads start", || {
        ZOMBIE_CHILDREN.load(Ordering::SeqCst) == ZOMBIE_CHILD_THREADS && ZOMBIE_OLDER_RAN.load(Ordering::SeqCst) && ZOMBIE_PLAIN_RAN.load(Ordering::SeqCst)
    });
    // The child threads reach their receive within these yields; then only the two yielding threads are scheduled besides this one.
    for _ in 0..4 {
        yield_now();
        check(1, "the FP root thread of a zombie test container across yields");
    }
    ZOMBIE_READY.store(true, Ordering::SeqCst);
    loop {
        let ret = unsafe { sys_new_endpoint(0) };
        if error_name(ret) == "ErrorContainerKilled" {
            break;
        }
        if error_name(ret) != "ErrorIpcEndpointTargetInUse" && error_name(ret) != "ErrorThreadKilled" {
            fail("new_endpoint into an occupied descriptor of a zombie test container", ret);
        }
    }
    check(1, "the FP root thread of a zombie test container right before its exit");
    ZOMBIE_EXITING.store(true, Ordering::SeqCst);
    unsafe { syscall0(NR_THREAD_EXIT) };
    ZOMBIE_EXIT_RETURNED.store(true, Ordering::SeqCst);
    loop {
        core::hint::spin_loop();
    }
}

/// The first thread of the zombie test container's child process (with floating point), holding dom0's FP endpoint in descriptor 0:
/// starts the other threads of its process, and all block on that endpoint, on which dom0 never sends.
extern "C" fn zombie_child() -> ! {
    fill(2, 31);
    fund(ZOMBIE_CHILD_THREADS - 1);
    for stack in [3, 6, 7] {
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(zombie_child_blocked), fp_stack(stack), false) });
    }
    zombie_child_blocked()
}

extern "C" fn zombie_child_blocked() -> ! {
    ZOMBIE_CHILDREN.fetch_add(1, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    fail("a blocked thread of the zombie test container's child process was woken", ret)
}

/// The thread without floating point of the zombie test container: yields and checks that no FP content is left on the CPU. Once the
/// root has reached its exit it counts its check (it runs right after the root's exit) and exits too: once the kill has marked the root
/// process a yield no longer switches, and this exit (a zombie as well) leaves the CPU to the older FP thread.
extern "C" fn zombie_plain() -> ! {
    loop {
        let after = ZOMBIE_EXITING.load(Ordering::SeqCst);
        check_clean(if after {
            "the thread without floating point that runs after an FP thread on its CPU became a zombie"
        } else {
            "a thread without floating point switched in after the FP root of a zombie test container"
        });
        ZOMBIE_PLAIN_RAN.store(true, Ordering::SeqCst);
        if after {
            ZOMBIE_PLAIN_AFTER.fetch_add(1, Ordering::SeqCst);
            unsafe { syscall0(NR_THREAD_EXIT) };
            // Marked by its killer: the running-to-idle IPI takes it.
            loop {
                core::hint::spin_loop();
            }
        }
        let _ = unsafe { sys_schedule() };
    }
}

/// The older FP thread of the zombie test container: loads a pattern, then yields and checks it, and once the root has reached its exit
/// counts its checks (the first one runs after the exit of the thread without floating point, the first thread after the root's exit).
extern "C" fn zombie_older() -> ! {
    fill(3, 32);
    loop {
        ZOMBIE_OLDER_RAN.store(true, Ordering::SeqCst);
        let _ = unsafe { sys_schedule() };
        let after = ZOMBIE_EXITING.load(Ordering::SeqCst);
        check(3, if after {
            "an older FP thread switched in after another FP thread on its CPU became a zombie"
        } else {
            "an older FP thread across yields in a zombie test container"
        });
        if after {
            ZOMBIE_OLDER_AFTER.fetch_add(1, Ordering::SeqCst);
        }
    }
}

/// Runs zombie test containers on `FP_CPU` until one shows the zombie and what ran after it: the root reached its exit, `thread_exit`
/// did not return, the thread without floating point checked the CPU after it and the older FP thread its pattern. Returns the attempts.
fn test_fp_zombie() -> usize {
    let (image, pages) = image_range();
    let funding = CONTAINER_PROCESS_QUOTA + 4 + 3 * pages + 2 + ZOMBIE_CHILD_THREADS + 8;
    for attempt in 1..=ZOMBIE_ATTEMPTS {
        for flag in [&ZOMBIE_READY, &ZOMBIE_OLDER_RAN, &ZOMBIE_PLAIN_RAN, &ZOMBIE_EXITING, &ZOMBIE_EXIT_RETURNED] {
            flag.store(false, Ordering::SeqCst);
        }
        for count in [&ZOMBIE_CHILDREN, &ZOMBIE_PLAIN_AFTER, &ZOMBIE_OLDER_AFTER] {
            count.store(0, Ordering::SeqCst);
        }
        prepare_container(funding);
        let ret = unsafe {
            sys_new_container_with_endpoint(image, pages, funding, CONTAINER_PROCESS_QUOTA, FP_CPU, FP_ENDPOINT, entry(zombie_root), fp_stack(1), true)
        };
        ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
        ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, FP_CPU) });
        wait_yield("a zombie test container to get ready", || ZOMBIE_READY.load(Ordering::SeqCst));
        ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
        let (exiting, returned) = (ZOMBIE_EXITING.load(Ordering::SeqCst), ZOMBIE_EXIT_RETURNED.load(Ordering::SeqCst));
        let (plain, older) = (ZOMBIE_PLAIN_AFTER.load(Ordering::SeqCst), ZOMBIE_OLDER_AFTER.load(Ordering::SeqCst));
        if exiting && !returned && plain > 0 && older > 0 {
            return attempt;
        }
        log::info!("fp: zombie attempt {}: root reached its exit {}, exit returned {}, checks after the exit: {} without floating point, {} of the older FP thread",
            attempt, exiting, returned, plain, older);
    }
    log::error!("self-test: fp no zombie with the CPU checked after it in {} attempts", ZOMBIE_ATTEMPTS);
    unsafe { sys_debug_exit(1) }
}

/// Moves `FP_CPU` Off and funds a child container on it with `funding` 4K pages.
fn prepare_container(funding: usize) {
    let (_, pages) = image_range();
    fund(9 + funding + 3 * pages);
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
    wait_off(FP_CPU);
}

/// The floating-point tests; logs one `self-test: fp_* ok` line per part. Needs SMP 4 or more (`FP_CPU`).
pub(crate) fn test_fp() {
    let avx512 = regs::avx512();
    let clean = regs::in_use();
    CLEAN_IN_USE.store(clean.unwrap_or(0), Ordering::SeqCst);
    log::info!("fp: the machine enables {}", if avx512 { "x87, SSE, AVX and AVX-512 (zmm and opmask registers are checked too)" } else { "x87, SSE and AVX (no AVX-512)" });
    match clean {
        Some(bits) => log::info!("fp: XINUSE reads {:#x} before any FP thread; threads without floating point check that they read no other bit", bits),
        None => log::info!("fp: the CPU does not report XINUSE (xgetbv with ECX = 1); not checked"),
    }
    fund(1);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(FP_ENDPOINT) });
    test_fp_flag();
    checked!("fp_flag", "new_thread, new_thread_with_endpoint and the four new_process syscalls start an FP thread in the initial configuration that keeps its content; every creation syscall refuses r15 bits other than bit 0");
    let (second, remote) = test_fp_nmi();
    checked!("fp_nmi", "an FP thread spinning in user mode on CPU {} kept its content across {} of {} unmaps of a page of its process on CPU {}, each flushing CPU {}'s TLB with an NMI",
        second, remote, NMI_ROUNDS, FP_CPU, second);

    let (image, pages) = image_range();
    let funding = FP_FUNDING + 2 * (4 + 3 * pages);
    prepare_container(funding);
    let ret = unsafe {
        sys_new_container_with_endpoint(image, pages, funding, CONTAINER_PROCESS_QUOTA, FP_CPU, FP_ENDPOINT, entry(fp_root), fp_stack(1), true)
    };
    ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
    let killed_root = ret.rsi;
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, FP_CPU) });
    wait_yield("the FP initial-state test", || STAGE.load(Ordering::SeqCst) >= 1);
    checked!("fp_initial_state", "the FP root of new_container_with_endpoint and three new FP threads start in the initial configuration, two of them switched in right after an FP thread dirtied CPU {}", FP_CPU);
    checked!("fp_exit", "two FP threads exited; the FP thread switched in next kept its content");
    wait_yield("the FP switch test", || STAGE.load(Ordering::SeqCst) >= 2);
    checked!("fp_switch", "two FP threads with different x87, SSE and AVX{} contents and a thread without floating point took turns on CPU {} by yields and timer preemption: {} preemptions seen",
        if avx512 { ", AVX-512" } else { "" }, FP_CPU, PREEMPTIONS.load(Ordering::SeqCst));
    wait_yield("the FP IPC test", || STAGE.load(Ordering::SeqCst) >= 3);
    checked!("fp_ipc", "{} blocking send / receive pairs and {} call / reply round trips between FP threads, {} calls from a thread without floating point to the FP server", IPC_ROUNDS, CALL_ROUNDS, PLAIN_CALLS);
    wait_yield("an FP thread to run before its CPU goes Off", || OFFLINE_READY.load(Ordering::SeqCst));
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    loop {
        let ret = unsafe { sys_cpu_offline_request_child(0, FP_CPU) };
        if error_name(ret) == "ErrorCpuAlreadyOff" {
            break;
        }
        if ret < 0 || unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            fail("waiting for the CPU of two FP threads to go Off", ret);
        }
        ok(NR_SCHEDULE, unsafe { sys_schedule() });
    }
    let ret = retry("cpu_online_child after the offline request", "ErrorCpuNotOff", || unsafe { sys_cpu_online_child(0, FP_CPU) });
    ok(NR_CPU_ONLINE_CHILD, ret);
    OFFLINE_BACK.store(true, Ordering::SeqCst);
    wait_yield("the FP offline test", || STAGE.load(Ordering::SeqCst) >= 4);
    checked!("fp_offline", "CPU {} went Off while it ran one of two yielding FP threads and came back online; both kept their contents", FP_CPU);
    wait_yield("the FP flag probes", || STAGE.load(Ordering::SeqCst) >= 5);
    checked!("fp_no_flag", "SSE, AVX, x87, xsave64{} instructions stop a thread created without floating point; an FP thread that raises #XM ends", if avx512 { " and AVX-512" } else { "" });
    wait_yield("the FP breakpoint test", || STAGE.load(Ordering::SeqCst) >= 6);
    checked!("fp_breakpoint", "an FP thread executed int3 {} times between yields to another FP thread: its general and extended registers were unchanged after each, and the extended ones after the next save and load; the kernel checked that its handler ran outside the thread's page", BREAKPOINTS);
    wait_yield("the FP kill of a parked thread", || STAGE.load(Ordering::SeqCst) >= 7);
    let (killed, next) = (KILLED_PAGE.load(Ordering::SeqCst), NEXT_PAGE.load(Ordering::SeqCst));
    checked!("fp_kill_parked", "an FP thread blocked in a child process killed; the next new FP thread, on page {:#x} ({} the killed thread's page {:#x}), started in the initial configuration",
        next, if next == killed { "reusing" } else { "not" }, killed);
    wait_yield("the FP page-fault tests", || STAGE.load(Ordering::SeqCst) >= 8);
    checked!("fp_page_fault", "page faults of FP threads {}, {}, {} and {}: each faulting thread resumed with its content, the FP pagers and the FP thread that ran while a fault was queued kept theirs, and the pagers without floating point saw no FP content",
        FAULT_CASE_NAMES[0], FAULT_CASE_NAMES[1], FAULT_CASE_NAMES[2], FAULT_CASE_NAMES[3]);
    wait_yield("the FP fault-exit tests", || STAGE.load(Ordering::SeqCst) >= 9);
    checked!("fp_fault_exit", "FP threads ended by {}, {}, {}, {} and {}; the thread without floating point that ran first after each saw no FP content, and a new FP thread started in the initial configuration",
        END_NAMES[0], END_NAMES[1], END_NAMES[2], END_NAMES[3], END_NAMES[4]);
    wait_yield("the FP block tests", || STAGE.load(Ordering::SeqCst) >= 10);
    checked!("fp_block", "an FP thread {} and an FP thread {}: the thread without floating point that ran next saw no FP content, and each FP thread, woken by a send or resumed by that thread as its pager, kept its content",
        BLOCK_NAMES[0], BLOCK_NAMES[1]);
    wait_yield("the FP threads to kill", || STAGE.load(Ordering::SeqCst) >= 11 && KILL_READY.load(Ordering::SeqCst) == 7 && KILL_BEATS.load(Ordering::SeqCst) >= 3);
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    let beats = KILL_BEATS.load(Ordering::SeqCst);
    for _ in 0..64 {
        ok(NR_SCHEDULE, unsafe { sys_schedule() });
    }
    if KILL_BEATS.load(Ordering::SeqCst) != beats {
        fail("the running FP thread ran on after its container was killed", beats as isize);
    }
    checked!("fp_kill", "a running, a scheduled and a blocked FP thread on CPU {} killed from CPU {}", FP_CPU, current_cpu());

    prepare_container(8);
    let ret = unsafe { sys_new_container(image, pages, 8, CONTAINER_PROCESS_QUOTA, FP_CPU, entry(probe_root), fp_stack(1), false) };
    ok(NR_NEW_CONTAINER, ret.rax);
    let probe_root_page = ret.rsi;
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, FP_CPU) });
    wait_yield("the tests on the CPU of the killed FP thread", || PROBE_ROOT_DONE.load(Ordering::SeqCst));
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });

    prepare_container(8);
    let ret = unsafe { sys_new_container(image, pages, 8, CONTAINER_PROCESS_QUOTA, FP_CPU, entry(fresh_root), fp_stack(1), true) };
    ok(NR_NEW_CONTAINER, ret.rax);
    let fresh_root_page = ret.rsi;
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, FP_CPU) });
    wait_yield("the FP root of a container created with the flag", || ROOT_DONE.load(Ordering::SeqCst));
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    checked!("fp_after_kill", "on CPU {} after the kill SSE stops a thread without floating point and new FP threads start in the initial configuration, the root of new_container with the flag among them; killed FP root's page {:#x}, next roots' pages {:#x} and {:#x}",
        FP_CPU, killed_root, probe_root_page, fresh_root_page);

    let attempts = test_fp_zombie();
    // After the zombie's container is gone: the first thread on the CPU, without floating point, sees no FP content and is stopped
    // by SSE, and a new FP thread starts in the initial configuration.
    PROBE_ROOT_DONE.store(false, Ordering::SeqCst);
    FRESH_DONE.store(false, Ordering::SeqCst);
    prepare_container(8);
    let ret = unsafe { sys_new_container(image, pages, 8, CONTAINER_PROCESS_QUOTA, FP_CPU, entry(probe_root), fp_stack(1), false) };
    ok(NR_NEW_CONTAINER, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, FP_CPU) });
    wait_yield("the tests on the CPU of the zombie FP thread", || PROBE_ROOT_DONE.load(Ordering::SeqCst));
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    checked!("fp_zombie", "attempt {}: on CPU {} an FP thread with dirty registers became a zombie while dom0 killed its container; the thread without floating point that ran next saw no FP content, an older FP thread switched in after it kept its content, and after the kill SSE stops a thread without floating point and a new FP thread starts in the initial configuration",
        attempts, FP_CPU);
}
