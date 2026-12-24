//! Data segment selector self-test: `ds`, `es`, `fs` and `gs` are not part of a thread's saved registers, and ring 3 can load each
//! of them with a null or user selector and read it back, so they must not carry what one thread loaded to the next thread on its
//! CPU. The root thread of a child container on `SELECTOR_CPU` loads four nonzero user selectors and spins in ring 3, reloading them,
//! until dom0 kills its container; the root thread of the next container on that CPU then reads all four as 0 before it executes any
//! syscall, and again after each return from a syscall (`sysretq` and `iretq`) that followed its own loads. With the four selectors
//! 0, an `fs`- or `gs`-relative read hits the address itself: the FS base and the user GS base are 0.

use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use super::*;

/// The CPU of the two test containers: `EXIT_CPU`, which `fp_test::test_fp` left with dom0.
const SELECTOR_CPU: usize = EXIT_CPU;
/// What the writer loads into ds, es, fs and gs: the user data selector with RPL 3 and RPL 0, the user code selector (a readable code
/// segment) with RPL 3, and the user data selector with RPL 2. Ring 3 may load each of them (DPL 3).
const WRITER_SELECTORS: [u16; 4] = [0x1b, 0x18, 0x23, 0x1a];
const NAMES: &str = "ds/es/fs/gs";

static mut WRITER_STACK: [u8; 16384] = [0; 16384];
static mut READER_STACK: [u8; 16384] = [0; 16384];
/// Set by the writer once its loads read back.
static WRITER_LOADED: AtomicBool = AtomicBool::new(false);
/// The reader's readings, four selectors packed per word: at its entry, after `sysretq`, after `iretq`; then its done flag.
static READER_SEEN: [AtomicU64; 3] = [AtomicU64::new(u64::MAX), AtomicU64::new(u64::MAX), AtomicU64::new(u64::MAX)];
static READER_BASES_ZERO: AtomicBool = AtomicBool::new(false);
static READER_DONE: AtomicBool = AtomicBool::new(false);
/// A word the reader reads through `fs` and `gs`.
static BASE_PROBE: AtomicU64 = AtomicU64::new(0x5e1e_c7a5);

fn load(s: [u16; 4]) {
    unsafe {
        asm!("mov ds, {0:e}", "mov es, {1:e}", "mov fs, {2:e}", "mov gs, {3:e}",
            in(reg) s[0] as u32, in(reg) s[1] as u32, in(reg) s[2] as u32, in(reg) s[3] as u32, options(nostack, preserves_flags));
    }
}

fn read() -> [u16; 4] {
    let (ds, es, fs, gs): (u32, u32, u32, u32);
    unsafe {
        asm!("mov {0:e}, ds", "mov {1:e}, es", "mov {2:e}, fs", "mov {3:e}, gs",
            out(reg) ds, out(reg) es, out(reg) fs, out(reg) gs, options(nomem, nostack, preserves_flags));
    }
    [ds as u16, es as u16, fs as u16, gs as u16]
}

fn pack(s: [u16; 4]) -> u64 {
    s.iter().rev().fold(0, |w, &v| w << 16 | v as u64)
}

fn unpack(w: u64) -> [u16; 4] {
    [w as u16, (w >> 16) as u16, (w >> 32) as u16, (w >> 48) as u16]
}

/// The root thread of the first container: loads `WRITER_SELECTORS`, checks they read back, and spins in ring 3 without a syscall,
/// reloading them (a timer tick's return to ring 3 resets them), until dom0 kills its container.
extern "C" fn selector_writer() -> ! {
    load(WRITER_SELECTORS);
    let back = read();
    if back != WRITER_SELECTORS {
        log::error!("self-test: the selector writer loaded {} = {:x?} and read back {:x?}", NAMES, WRITER_SELECTORS, back);
        unsafe { sys_debug_exit(1) };
    }
    WRITER_LOADED.store(true, Ordering::SeqCst);
    loop {
        load(WRITER_SELECTORS);
        core::hint::spin_loop();
    }
}

/// The root thread of the second container, the first thread on `SELECTOR_CPU` after the writer's kill: reads the selectors before
/// anything else, then loads `WRITER_SELECTORS` and reads them after a syscall returning with `sysretq` and after one returning with
/// `iretq`, and reads a word through `fs` and `gs`.
extern "C" fn selector_reader() -> ! {
    READER_SEEN[0].store(pack(read()), Ordering::SeqCst);
    for (i, force_iret) in [(1, false), (2, true)] {
        load(WRITER_SELECTORS);
        unsafe { sys_debug_null(force_iret) };
        READER_SEEN[i].store(pack(read()), Ordering::SeqCst);
    }
    let (via_fs, via_gs): (u64, u64);
    let probe = (&raw const BASE_PROBE) as usize;
    unsafe {
        asm!("mov {0}, fs:[{2}]", "mov {1}, gs:[{2}]", out(reg) via_fs, out(reg) via_gs, in(reg) probe, options(readonly, nostack, preserves_flags));
    }
    let expected = BASE_PROBE.load(Ordering::SeqCst);
    READER_BASES_ZERO.store(via_fs == expected && via_gs == expected, Ordering::SeqCst);
    READER_DONE.store(true, Ordering::SeqCst);
    yield_forever()
}

/// Moves `SELECTOR_CPU` Off and funds a child container on it.
fn prepare_container() {
    let (_, pages) = image_range();
    fund(9 + CONTAINER_FUNDING + 3 * pages);
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
    wait_off(SELECTOR_CPU);
}

/// Runs a child container with root thread `root` on `SELECTOR_CPU` until `done`, then kills it.
fn run_container(root: extern "C" fn() -> !, stack: usize, what: &str, done: &AtomicBool) {
    let (image, pages) = image_range();
    prepare_container();
    let ret = unsafe { sys_new_container(image, pages, CONTAINER_FUNDING, CONTAINER_PROCESS_QUOTA, SELECTOR_CPU, entry(root), stack, false) };
    ok(NR_NEW_CONTAINER, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, SELECTOR_CPU) });
    wait_yield(what, || done.load(Ordering::SeqCst));
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
}

/// The selector test; logs `self-test: segment_selectors ok`. Needs SMP 4 or more (`SELECTOR_CPU`).
pub(crate) fn test_selectors() {
    run_container(selector_writer, stack_top(&raw const WRITER_STACK), "the selector writer to load its selectors", &WRITER_LOADED);
    run_container(selector_reader, stack_top(&raw const READER_STACK), "the selector reader", &READER_DONE);
    let entry_seen = unpack(READER_SEEN[0].load(Ordering::SeqCst));
    if entry_seen != [0; 4] {
        let source = if entry_seen == WRITER_SELECTORS { ", what the killed container's thread loaded there" } else { "" };
        log::error!("self-test: the first thread of a new container on CPU {} reads {} = {:x?}{}; expected all 0", SELECTOR_CPU, NAMES, entry_seen, source);
        unsafe { sys_debug_exit(1) };
    }
    for (i, exit) in [(1, "sysretq"), (2, "iretq")] {
        let seen = unpack(READER_SEEN[i].load(Ordering::SeqCst));
        if seen != [0; 4] {
            log::error!("self-test: a thread that loaded {} = {:x?} reads {:x?} after a syscall returned with {}; expected all 0", NAMES, WRITER_SELECTORS, seen, exit);
            unsafe { sys_debug_exit(1) };
        }
    }
    if !READER_BASES_ZERO.load(Ordering::SeqCst) {
        log::error!("self-test: a read through fs or gs with null selectors does not hit the address itself: a nonzero FS or user GS base");
        unsafe { sys_debug_exit(1) };
    }
    log::info!("self-test: segment_selectors ok (a thread of a new container on CPU {} reads {} = 0 after a killed container's thread had loaded {:x?} there; every return to ring 3, by sysretq or iretq, resets them; FS and user GS base 0)",
        SELECTOR_CPU, NAMES, WRITER_SELECTORS);
}
