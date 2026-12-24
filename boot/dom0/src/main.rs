//! dom0: says hello, then calls every VeriFlat syscall at least once on a success path and checks
//! its result, logging `self-test: <name> ok` the first time each one succeeds. It exits with
//! `sys_debug_exit(0)` once every syscall passed and with a nonzero code at the first failure.
//!
//! PCI functions: every function starts unowned; dom0, the root process, claims the DMA test device before attaching or
//! sending it, and claims it again once the child it sent the device to is killed.
//!
//! Device memory: nothing is mapped at boot. dom0 finds the BAR slot of a function it owns with `sys_pci_bar`, maps a
//! BAR page with `map_pci_bar_4k` (a 2M chunk of a large BAR with `map_pci_bar_2m`) and reads a register through it;
//! the IO checks (`io_*`, `iommu_io`, `pci_bar_*`) check that an IO page can be neither IOMMU-mapped, sent to a child
//! process, nor removed by the generic unmap, that a function is not sent while one of its BAR pages is mapped, and that
//! a killed child that mapped a BAR of its function leaves the function claimable again.
//!
//! Nothing here waits for a timer tick, so the same binary passes on a `no-timer` kernel: threads
//! that share a CPU take turns at blocking IPC and `sys_schedule`, and every CPU that has to run a
//! thread is woken by the IPI of `cpu_online` and kept busy by a thread that only yields, since a
//! halted idle CPU without the timer wakes at an IPI only. The one tick-driven check, the orphan pull
//! of a busy CPU, first probes for ticks and is skipped without them.
//!
//! The plan: dom0 first logs every name it will report, in `self-test plan:` lines: the syscalls of `SYSCALLS` and the named checks
//! of `CHECKS`. Each syscall logs `self-test: <name> ok` the first time it succeeds and each check once when it passed
//! ([`checked!`]); a check or syscall that this boot cannot run logs `self-test: <name> skipped: <reason>` instead. At the end dom0
//! fails unless every planned name passed or was skipped, and boot/run.sh checks the same against the log, together with which
//! skips the boot's configuration allows.

#![no_std]
#![no_main]

use core::panic::PanicInfo;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use vsys::*;

/// Logs `self-test: <name> ok`, with the formatted details in parentheses when given, once per check of `CHECKS`.
macro_rules! checked {
    ($name:expr) => {
        $crate::check_passed($name, format_args!(""))
    };
    ($name:expr, $($arg:tt)+) => {
        $crate::check_passed($name, format_args!(" ({})", format_args!($($arg)+)))
    };
}

mod fp_test;
mod selector_test;

/// The verified syscalls (SystemCalls.md section 14) with the names the log uses.
const SYSCALLS: [(usize, &str); 68] = [
    (NR_ALLOC_QUOTA_4K, "alloc_quota_4k"), (NR_ALLOC_THREAD_QUOTA_4K, "alloc_thread_quota_4k"),
    (NR_ALLOC_QUOTA_2M, "alloc_quota_2m"), (NR_ALLOC_THREAD_QUOTA_2M, "alloc_thread_quota_2m"),
    (NR_ALLOC_QUOTA_1G, "alloc_quota_1g"), (NR_ALLOC_THREAD_QUOTA_1G, "alloc_thread_quota_1g"),
    (NR_RETURN_QUOTA_4K, "return_quota_4k"), (NR_RETURN_THREAD_QUOTA_4K, "return_thread_quota_4k"),
    (NR_RETURN_QUOTA_2M, "return_quota_2m"), (NR_RETURN_THREAD_QUOTA_2M, "return_thread_quota_2m"),
    (NR_RETURN_QUOTA_1G, "return_quota_1g"), (NR_RETURN_THREAD_QUOTA_1G, "return_thread_quota_1g"),
    (NR_SCHEDULE, "schedule"), (NR_MMAP_4K, "mmap_4k"), (NR_UNMAP_4K, "unmap_4k"), (NR_MMAP_2M, "mmap_2m"),
    (NR_UNMAP_2M, "unmap_2m"), (NR_SPLIT_2M, "split_2m"), (NR_MERGE_2M, "merge_2m"), (NR_MMAP_1G, "mmap_1g"),
    (NR_UNMAP_1G, "unmap_1g"), (NR_PCI_CLAIM, "pci_claim"), (NR_PCI_ATTACH_DMA, "pci_attach_dma"), (NR_IOMMU_MAP_4K, "iommu_map_4k"),
    (NR_IOMMU_UNMAP_4K, "iommu_unmap_4k"), (NR_NEW_ENDPOINT, "new_endpoint"), (NR_NEW_THREAD, "new_thread"),
    (NR_NEW_THREAD_WITH_ENDPOINT, "new_thread_with_endpoint"), (NR_SEND_EMPTY, "send_empty"),
    (NR_RECEIVE_EMPTY, "receive_empty"), (NR_SEND_EMPTY_NO_BLOCK, "send_empty_no_block"),
    (NR_RECEIVE_EMPTY_NO_BLOCK, "receive_empty_no_block"), (NR_CALL, "call"), (NR_CALL_USIZE, "call_usize"),
    (NR_RECEIVE_CALL, "receive_call"), (NR_REPLY_AND_RECEIVE, "reply_and_receive"),
    (NR_REPLY_AND_RECEIVE_USIZE, "reply_and_receive_usize"), (NR_REPLY, "reply"), (NR_REPLY_USIZE, "reply_usize"), (NR_THREAD_EXIT, "thread_exit"),
    (NR_NEW_PROCESS_SHARE_PCID, "new_process_share_pcid"), (NR_NEW_PROCESS, "new_process"), (NR_NEW_PROCESS_WITH_ENDPOINT, "new_process_with_endpoint"),
    (NR_NEW_PROCESS_WITH_IOMMU_AND_ENDPOINT, "new_process_with_iommu_and_endpoint"),
    (NR_SEND_ENDPOINT, "send_endpoint"), (NR_RECEIVE_ENDPOINT, "receive_endpoint"), (NR_SEND_PAGES, "send_pages"),
    (NR_RECEIVE_PAGES, "receive_pages"), (NR_SEND_PCI, "send_pci"), (NR_RECEIVE_PCI, "receive_pci"),
    (NR_KILL_PROCESS, "kill_process"), (NR_CPU_ONLINE, "cpu_online"), (NR_CPU_OFFLINE_REQUEST, "cpu_offline_request"),
    (NR_NEW_CONTAINER, "new_container"), (NR_NEW_CONTAINER_WITH_ENDPOINT, "new_container_with_endpoint"),
    (NR_CPU_ONLINE_CHILD, "cpu_online_child"), (NR_CPU_OFFLINE_REQUEST_CHILD, "cpu_offline_request_child"),
    (NR_SEND_CPU, "send_cpu"), (NR_RECEIVE_CPU, "receive_cpu"), (NR_KILL_CONTAINER, "kill_container"),
    (NR_MAP_PCI_BAR_4K, "map_pci_bar_4k"), (NR_UNMAP_PCI_BAR_4K, "unmap_pci_bar_4k"), (NR_MAP_PCI_BAR_2M, "map_pci_bar_2m"),
    (NR_UNMAP_PCI_BAR_2M, "unmap_pci_bar_2m"), (NR_SET_PAGER, "set_pager"), (NR_SHARE_CALLER_4K, "share_caller_4k"),
    (NR_UNMAP_CALLER_4K, "unmap_caller_4k"), (NR_CALLER_PCID, "caller_pcid"),
];
/// The 1G syscalls, left untested when the boot found no free 1G block (no CPUID pdpe1gb).
const SYSCALLS_1G: [usize; 6] = [NR_ALLOC_QUOTA_1G, NR_ALLOC_THREAD_QUOTA_1G, NR_RETURN_QUOTA_1G, NR_RETURN_THREAD_QUOTA_1G, NR_MMAP_1G, NR_UNMAP_1G];
/// The 2M BAR syscalls, left untested when no BAR holds a whole 2M chunk (the default boot; the high-BAR boot has one).
const SYSCALLS_BAR_2M: [usize; 2] = [NR_MAP_PCI_BAR_2M, NR_UNMAP_PCI_BAR_2M];

/// The named checks besides the syscalls, in the order they run, each logged once by [`checked!`] or [`check_skipped`].
/// `io_high_bar` is skipped without an ivshmem BAR above 4 GiB, `orphan_pull` without timer ticks.
const CHECKS: [&str; 45] = [
    "debug_null", "pci_info", "pci_attach_unowned", "pci_bar_unowned", "pci_claim_twice", "pci_bar_bad_slot", "io_read", "iommu_io",
    "unmap_4k_io", "unmap_pci_bar_ram", "io_unmap", "io_high_bar", "page_fault_case0", "page_fault_case1", "page_fault_case2",
    "page_fault_case3", "page_fault_case4", "page_fault_case5", "pager", "ring3_exception", "exit_process", "io_send",
    "pci_bar_send_mapped", "pci_claim_child", "share_pcid_isolation", "pci_claim_after_kill", "orphan_pull", "exit_container",
    "zombie_stress", "fp_flag", "fp_nmi", "fp_initial_state", "fp_exit", "fp_switch", "fp_ipc", "fp_offline", "fp_no_flag",
    "fp_kill_parked", "fp_page_fault", "fp_fault_exit", "fp_block", "fp_kill", "fp_after_kill", "fp_zombie", "kill_process_refund",
];
/// The check name of each `test_page_fault` case.
const PAGE_FAULT_CHECKS: [&str; FAULT_CASES] =
    ["page_fault_case0", "page_fault_case1", "page_fault_case2", "page_fault_case3", "page_fault_case4", "page_fault_case5"];

/// Bit `nr % 64` of word `nr / 64` is set once syscall `nr` succeeded; dom0's child processes and containers share dom0's
/// image, so its statics too.
static PASSED: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
/// Bit `i % 64` of word `i / 64` is set once `CHECKS[i]` passed, or was skipped.
static CHECK_PASSED: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
static CHECK_SKIPPED: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
/// Bit `n` is set once a dom0 thread ran on CPU `n`.
static SEEN_CPUS: AtomicUsize = AtomicUsize::new(0);
/// TSC cycles a wait may take before the test fails.
const WAIT_LIMIT: u64 = 20_000_000_000;

/// Free in dom0's user half (L4 index 1); each test maps its own GiB.
const VA_4K: usize = 0xc0_0000_0000;
const VA_2M: usize = 0xc1_0000_0000;
const VA_1G: usize = 0xc2_0000_0000;
const VA_DMA: usize = 0xc3_0000_0000;
const VA_PAGES: usize = 0xc4_0000_0000;
/// Where the peer child receives the IO page dom0 sends it.
const VA_IO: usize = 0xc5_0000_0000;
/// Where dom0 maps edu's BAR0 pages, the IOMMU child maps its edu page, and dom0 maps the ivshmem 2M chunks.
const VA_BAR: usize = 0xc6_0000_0000;
const VA_CHILD_BAR: usize = 0xc7_0000_0000;
const VA_BAR_2M: usize = 0xc8_0000_0000;
/// A BAR slot index past every slot the loader can report (`MAX_BAR_SLOTS`).
const BAD_SLOT: usize = 1 << 20;
const SIZE_2M: usize = 1 << 21;
const SIZE_1G: usize = 1 << 30;
const MAGIC: u64 = 0x5afe_9a9e;
/// The IOVA the kernel's DMA probe reads (`PROBE_IOVA` in boot/kernel/src/iommu.rs).
const PROBE_IOVA: usize = 0x80_0010_0000;
/// QEMU's `edu` device.
const EDU_VENDOR_DEVICE: usize = 0x1234_11e8;
/// QEMU's `ivshmem-plain`, whose BAR2 (shared memory) the extra high-BAR boot places above 4 GiB.
const IVSHMEM_VENDOR_DEVICE: usize = 0x1af4_1110;

/// Descriptor 0 holds dom0's root endpoint; dom0 creates a second endpoint at descriptor 1.
const ROOT_ENDPOINT: usize = 0;
const NEW_ENDPOINT: usize = 1;
/// dom0's descriptor for the endpoint of `test_reply`.
const REPLY_ENDPOINT: usize = 2;
/// dom0's descriptor for the endpoint of `test_page_fault`: the workers' pager endpoint, on which dom0 calls them and the pagers wait.
const PAGER_ENDPOINT: usize = 3;
/// The pages the workers of `test_page_fault` read, one per case; unmapped in dom0's user half (L4 index 1).
const VA_FAULT: usize = 0xc9_0000_0000;
/// The cases of `test_page_fault`, in order.
const FAULT_RESUME_HANDOFF: usize = 0;
const FAULT_RESUME_QUEUED: usize = 1;
const FAULT_NO_ENDPOINT: usize = 2;
const FAULT_REPLY_USIZE: usize = 3;
const FAULT_REPLY_AND_RECEIVE_USIZE: usize = 4;
const FAULT_PAGER_EXITS: usize = 5;
const FAULT_CASES: usize = 6;
/// dom0's descriptor for the endpoint of `test_pager`, descriptor 0 of the pager process and of both lazy processes.
const PAGER_PROCESS_ENDPOINT: usize = 4;
/// Indices of the lazy processes A and B in `LAZY_VERIFIED` and `LAZY_PCID`.
const LAZY_A: usize = 0;
const LAZY_B: usize = 1;
/// The lazy window of `test_pager` (L4 index 1, outside dom0's image, unmapped in every child): 513 pages. Each lazy process reads
/// the first four; A's far thread reads page 512, the first page of the next 2M region; B's escaping thread reads page 513, past the
/// window. The pager keeps two pages of the window mapped in each process and fills them through its page at `VA_STAGING`.
const VA_LAZY: usize = 0xca_0000_0000;
const LAZY_WINDOW_PAGES: usize = 513;
const LAZY_PAGES: usize = 4;
const LAZY_FAR_PAGE: usize = 512;
const LAZY_RESIDENT: usize = 2;
const VA_STAGING: usize = 0xcb_0000_0000;
/// The 4K funding of each child container, of which its root process gets `CONTAINER_PROCESS_QUOTA`.
const CONTAINER_FUNDING: usize = 8;
const CONTAINER_PROCESS_QUOTA: usize = 4;
/// A CPU id with no processor behind it under QEMU (`NUM_CPUS` is 28): it stays Off, so the container
/// it is given to never runs.
const ABSENT_CPU: usize = 27;
/// The CPU that the containers of `test_exit_container` and `test_zombie_stress` run on: back with dom0, normally Off, once
/// `test_containers` killed the container it took Off.
const EXIT_CPU: usize = 3;
/// dom0's descriptor for the endpoint the children of `test_kill_refund` block on, their descriptor 0.
const REFUND_ENDPOINT: usize = 5;
/// The 4K quota the refund child of `test_kill_refund` moves from the container into its own process.
const REFUND_QUOTA: usize = 7;

/// One page of dom0's image that the peer child sends back to dom0.
#[repr(C, align(4096))]
struct PageBuffer([u64; 512]);
static mut SHARED_PAGE: PageBuffer = PageBuffer([0; 512]);

static mut IPC_STACK: [u8; 16384] = [0; 16384];
static mut YIELD_STACK: [u8; 16384] = [0; 16384];
static mut IOMMU_CHILD_STACK: [u8; 16384] = [0; 16384];
static mut PEER_STACK: [u8; 16384] = [0; 16384];
static mut PLAIN_STACK: [u8; 16384] = [0; 16384];
static mut SHARE_PCID_STACK: [u8; 16384] = [0; 16384];
static SHARE_PCID_RAN: AtomicBool = AtomicBool::new(false);
static SHARE_PCID_PHASE: AtomicUsize = AtomicUsize::new(0);
/// The cpu on which the shared-PCID child last checked its private word.
static SHARE_PCID_CHILD_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
const VA_SHARED_PCID_PRIVATE: usize = 0xcc_0000_0000;
const SHARED_PCID_CHILD_WORD: u64 = 0x7400_cafe;
const SHARED_PCID_PARENT_WORD: u64 = 0x7400_beef;
static mut CONTAINER_STACK: [u8; 16384] = [0; 16384];
static mut CONTAINER_YIELD_STACK: [u8; 16384] = [0; 16384];
static mut TICK_PROBE_STACK: [u8; 16384] = [0; 16384];
static mut REPLY_SERVER_STACK: [u8; 16384] = [0; 16384];
static mut REPLY_CLIENT_STACK: [u8; 16384] = [0; 16384];
static mut FAULT_WORKER_STACK: [u8; 16384] = [0; 16384];
static mut FAULT_PAGER_STACK: [u8; 16384] = [0; 16384];
static mut UD2_WORKER_STACK: [u8; 16384] = [0; 16384];
static mut PAGER_CHILD_STACK: [u8; 16384] = [0; 16384];
static mut LAZY_A_STACK: [u8; 16384] = [0; 16384];
static mut LAZY_B_STACK: [u8; 16384] = [0; 16384];
static mut LAZY_FAR_STACK: [u8; 16384] = [0; 16384];
static mut LAZY_ESCAPE_STACK: [u8; 16384] = [0; 16384];
static mut EXIT_CHILD_STACKS: [[u8; 16384]; 2] = [[0; 16384]; 2];
/// Stacks of the two twins and the refund child of `test_kill_refund`, and how many of them reached their receive.
static mut REFUND_STACKS: [[u8; 16384]; 3] = [[0; 16384]; 3];
static REFUND_BLOCKED: AtomicUsize = AtomicUsize::new(0);
static mut EXIT_ROOT_STACK: [u8; 16384] = [0; 16384];
static mut STRESS_ROOT_STACK: [u8; 16384] = [0; 16384];
static mut STRESS_PROCESS_STACKS: [[u8; 16384]; 3] = [[0; 16384]; 3];
static DMA_BDF: AtomicUsize = AtomicUsize::new(0);
/// The BAR-table slot of edu's BAR0, the offset of its identification register in BAR0's first page, and the value dom0
/// read there.
static EDU_SLOT: AtomicUsize = AtomicUsize::new(0);
static IO_ID_OFFSET: AtomicUsize = AtomicUsize::new(0);
static IO_ID: AtomicUsize = AtomicUsize::new(0);
/// Set once the IOMMU child refused a PCI transfer because dom0 still mapped a BAR page of the function.
static CHILD_SAW_BAR_MAPPED: AtomicBool = AtomicBool::new(false);
static IOMMU_CHILD_ATTACHED: AtomicBool = AtomicBool::new(false);
static PEER_DONE: AtomicBool = AtomicBool::new(false);
static CONTAINER_CPU_ONLINED: AtomicBool = AtomicBool::new(false);
/// Set once the reply server holds dom0's call; then once the server and the second client are done.
static REPLY_SERVER_HOLDS_CALL: AtomicBool = AtomicBool::new(false);
static REPLY_SERVER_DONE: AtomicBool = AtomicBool::new(false);
static REPLY_CLIENT_DONE: AtomicBool = AtomicBool::new(false);
/// The case the current worker and pager of `test_page_fault` run.
static FAULT_CASE: AtomicUsize = AtomicUsize::new(0);
/// Set by a worker that came back from its page fault, with the value it read.
static FAULT_RESUMED: AtomicBool = AtomicBool::new(false);
static FAULT_VALUE: AtomicU64 = AtomicU64::new(0);
/// Per lazy process of `test_pager`: the pages it read back correctly, and the PCID it learned from its first page.
static LAZY_VERIFIED: [AtomicUsize; 2] = [AtomicUsize::new(0), AtomicUsize::new(0)];
static LAZY_PCID: [AtomicUsize; 2] = [AtomicUsize::new(0), AtomicUsize::new(0)];
/// Per PCID the pager served, in the order of first faults, written by the pager's thread only: the PCID (0 for a free entry; user
/// PCIDs are never 0) and the pages shared into its process.
static PAGER_PCIDS: [AtomicUsize; 2] = [AtomicUsize::new(0), AtomicUsize::new(0)];
static PAGER_FAULTS: [AtomicUsize; 2] = [AtomicUsize::new(0), AtomicUsize::new(0)];
/// The PCID whose far page the pager refused for lack of quota (0 before), whether it ended a fault past the window, and whether a
/// thread it ended came back.
static PAGER_NO_QUOTA_PCID: AtomicUsize = AtomicUsize::new(0);
static PAGER_SAW_END: AtomicBool = AtomicBool::new(false);
static LAZY_ESCAPED: AtomicBool = AtomicBool::new(false);
/// The pager of `test_pager`.
static PAGER_CONFIG: vsys::pager::Config = vsys::pager::Config {
    start: VA_LAZY, pages: LAZY_WINDOW_PAGES, resident: LAZY_RESIDENT, staging: VA_STAGING, fill: fill_lazy_page, report: report_lazy,
};
/// Set by the root thread of `test_exit_container` right before it asks for its CPU to go Off and exits.
static EXIT_ROOT_EXITING: AtomicBool = AtomicBool::new(false);
/// Set by the root thread of `test_zombie_stress` once its child process runs its threads and it starts polling.
static STRESS_READY: AtomicBool = AtomicBool::new(false);
/// Runs of the child container's root thread (0) and of the thread it starts (1).
static CHILD_RUNS: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
/// The CPU dom0 spins on while probing for timer ticks, and the probe thread's runs there.
static TICK_PROBE_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
static TICK_PROBE_RUNS: AtomicU64 = AtomicU64::new(0);
/// TSC cycles dom0 spins without a syscall while probing for timer ticks (ticks come every 10 ms).
const TICK_PROBE_SPIN: u64 = 2_000_000_000;

extern "C" {
    /// The first and one-past-last bytes of dom0's loaded image (linker-defined).
    static __ehdr_start: u8;
    static _end: u8;
}

fn fail(what: &str, ret: isize) -> ! {
    log::error!("self-test: {} failed: {} ({})", what, ret, error_name(ret));
    unsafe { sys_debug_exit(1) }
}

fn name(nr: usize) -> &'static str {
    SYSCALLS.iter().find(|s| s.0 == nr).map_or("?", |s| s.1)
}

/// Records that syscall `nr` passed, logging it the first time.
fn pass(nr: usize) {
    if PASSED[nr / 64].fetch_or(1 << (nr % 64), Ordering::SeqCst) & (1 << (nr % 64)) == 0 {
        log::info!("self-test: {} ok", name(nr));
    }
}

fn check_index(name: &str) -> usize {
    match CHECKS.iter().position(|c| *c == name) {
        Some(i) => i,
        None => {
            log::error!("self-test: {} is not a check of CHECKS", name);
            unsafe { sys_debug_exit(1) }
        }
    }
}

/// Marks check `i` in `bits`, failing when it already passed or was skipped.
fn mark_check(i: usize, bits: &[AtomicU64; 2]) {
    if check_done(i) {
        log::error!("self-test: {} reported twice", CHECKS[i]);
        unsafe { sys_debug_exit(1) };
    }
    bits[i / 64].fetch_or(1 << (i % 64), Ordering::SeqCst);
}

/// [`checked!`]: logs that check `name` passed.
fn check_passed(name: &str, details: core::fmt::Arguments) {
    mark_check(check_index(name), &CHECK_PASSED);
    log::info!("self-test: {} ok{}", name, details);
}

/// Logs that check `name` cannot run in this boot, and why.
fn check_skipped(name: &str, reason: &str) {
    mark_check(check_index(name), &CHECK_SKIPPED);
    log::info!("self-test: {} skipped: {}", name, reason);
}

fn check_done(i: usize) -> bool {
    (CHECK_PASSED[i / 64].load(Ordering::SeqCst) | CHECK_SKIPPED[i / 64].load(Ordering::SeqCst)) & (1 << (i % 64)) != 0
}

/// Logs the plan: every syscall name of `SYSCALLS`, then every check of `CHECKS`, in `self-test plan:` lines of a few names
/// each, and a last line with their number.
fn log_plan() {
    let mut line = [0u8; 160];
    let mut len = 0;
    let names = SYSCALLS.iter().map(|s| s.1).chain(CHECKS.iter().copied());
    let flush = |line: &[u8]| log::info!("self-test plan: {}", core::str::from_utf8(line).unwrap_or("?"));
    for name in names {
        if len > 0 && len + 1 + name.len() > line.len() {
            flush(&line[..len]);
            len = 0;
        }
        if len > 0 {
            line[len] = b' ';
            len += 1;
        }
        line[len..len + name.len()].copy_from_slice(name.as_bytes());
        len += name.len();
    }
    flush(&line[..len]);
    log::info!("self-test plan: end ({} names)", SYSCALLS.len() + CHECKS.len());
}

/// dom0's logger: the kernel prints every `debug_print` line at its INFO level, so error and warning records carry their level in
/// the text (`ERROR: `, `WARN: `), which boot/run.sh looks for.
struct Logger;

/// The formatted text of one record, cut at the buffer's end.
struct LineBuffer {
    bytes: [u8; 1024],
    len: usize,
}

impl core::fmt::Write for LineBuffer {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let n = s.len().min(self.bytes.len() - self.len);
        self.bytes[self.len..self.len + n].copy_from_slice(&s.as_bytes()[..n]);
        self.len += n;
        Ok(())
    }
}

impl log::Log for Logger {
    fn enabled(&self, _metadata: &log::Metadata) -> bool {
        true
    }

    fn log(&self, record: &log::Record) {
        let mut line = LineBuffer { bytes: [0; 1024], len: 0 };
        let level = match record.level() {
            log::Level::Error => "ERROR: ",
            log::Level::Warn => "WARN: ",
            _ => "",
        };
        let _ = core::fmt::write(&mut line, format_args!("{}{}", level, record.args()));
        unsafe { sys_debug_print(line.bytes.as_ptr(), line.len) };
    }

    fn flush(&self) {}
}

static LOGGER: Logger = Logger;

/// Fails unless syscall `nr` returned success; returns its value.
fn ok(nr: usize, ret: isize) -> usize {
    if ret < 0 {
        fail(name(nr), ret);
    }
    pass(nr);
    ret as usize
}

fn ok_eq(nr: usize, ret: isize, expected: usize) {
    if ok(nr, ret) != expected {
        log::error!("self-test: {} returned {}, expected {}", name(nr), ret, expected);
        unsafe { sys_debug_exit(1) };
    }
}

/// Fails unless `ret` is the model error `expected`.
fn expect_error(what: &str, ret: isize, expected: &str) {
    if ret >= 0 || error_name(ret) != expected {
        log::error!("self-test: {} returned {} ({}), expected {}", what, ret, error_name(ret), expected);
        unsafe { sys_debug_exit(1) };
    }
}

fn expect_word(what: &str, va: usize, expected: u64) {
    let v = unsafe { (va as *const u64).read_volatile() };
    if v != expected {
        log::error!("self-test: {} at {:#x} reads {:#x}, expected {:#x}", what, va, v, expected);
        unsafe { sys_debug_exit(1) };
    }
}

fn current_cpu() -> usize {
    let mut aux = 0u32;
    unsafe { core::arch::x86_64::__rdtscp(&mut aux) };
    aux as usize
}

/// Yields until `done` holds, recording where this thread runs.
fn wait_yield(what: &str, done: impl Fn() -> bool) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while !done() {
        if unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            log::error!("self-test: timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
        SEEN_CPUS.fetch_or(1 << current_cpu(), Ordering::SeqCst);
        ok(NR_SCHEDULE, unsafe { sys_schedule() });
    }
}

/// Repeats `syscall`, yielding in between, while it fails with `retry_on`.
fn retry(what: &str, retry_on: &str, syscall: impl Fn() -> isize) -> isize {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    loop {
        let ret = syscall();
        if ret >= 0 || error_name(ret) != retry_on || unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            return ret;
        }
        if unsafe { sys_schedule() } < 0 {
            fail(what, ret);
        }
    }
}

/// Asks for dom0's CPU `cpu` to go Off and yields until it is.
fn wait_off(cpu: usize) {
    wait_yield("a CPU of dom0 to go Off", || error_name(unsafe { sys_cpu_offline_request(cpu) }) == "ErrorCpuAlreadyOff");
}

/// Moves `amount` 4K quota from the container through the calling process to the calling thread.
fn fund(amount: usize) {
    ok(NR_ALLOC_QUOTA_4K, unsafe { sys_alloc_quota_4k(amount) });
    ok(NR_ALLOC_THREAD_QUOTA_4K, unsafe { sys_alloc_thread_quota_4k(amount) });
}

/// dom0's loaded image as `(start, pages)`; every child process and container shares it.
fn image_range() -> (usize, usize) {
    let image = (&raw const __ehdr_start) as usize;
    (image, ((&raw const _end) as usize - image).div_ceil(4096))
}

/// The entry stack pointer on `stack`: the entry sees the stack as if just called.
fn stack_top<const N: usize>(stack: *const [u8; N]) -> usize {
    stack as usize + N - 8
}

fn entry(f: extern "C" fn() -> !) -> usize {
    f as *const () as usize
}

fn dma_bdf() -> (usize, usize, usize) {
    let bdf = DMA_BDF.load(Ordering::SeqCst);
    (bdf >> 8, (bdf >> 3) & 0x1f, bdf & 0x7)
}

/// The BAR-table slot of BAR `bar` of PCI function `bdf` (`bus << 8 | device << 3 | function`) with its physical base
/// and size, found through `sys_pci_bar`, whose slot index is the kernel's BAR-table index.
fn find_bar_slot(bdf: usize, bar: usize) -> Option<(usize, usize, usize)> {
    let mut i = 0;
    loop {
        let (key, base, size) = unsafe { sys_pci_bar(i) };
        if key < 0 {
            return None;
        }
        if (key as usize >> 8) & 0xffff == bdf && key as usize & 0xff == bar {
            return Some((i, base, size));
        }
        i += 1;
    }
}

/// Fails unless edu's identification register, in the IO page mapped at `page`, reads what dom0 read first.
fn expect_io_id(what: &str, page: usize) {
    let id = unsafe { ((page + IO_ID_OFFSET.load(Ordering::SeqCst)) as *const u32).read_volatile() } as usize;
    if id != IO_ID.load(Ordering::SeqCst) {
        log::error!("self-test: {}: edu identification reads {:#x}, expected {:#x}", what, id, IO_ID.load(Ordering::SeqCst));
        unsafe { sys_debug_exit(1) };
    }
}

/// Uses a private mapping at the same VA as its parent while sharing its PCID.
extern "C" fn shared_pcid_child() -> ! {
    fund(4);
    ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_SHARED_PCID_PRIVATE, 1) });
    unsafe { (VA_SHARED_PCID_PRIVATE as *mut u64).write_volatile(SHARED_PCID_CHILD_WORD) };
    SHARE_PCID_RAN.store(true, Ordering::SeqCst);
    for round in 1..=8 {
        wait_yield("the parent's shared-PCID turn", || SHARE_PCID_PHASE.load(Ordering::SeqCst) == 2 * round - 1);
        expect_word("the child's private mapping with a shared PCID", VA_SHARED_PCID_PRIVATE, SHARED_PCID_CHILD_WORD);
        SHARE_PCID_CHILD_CPU.store(current_cpu(), Ordering::SeqCst);
        SHARE_PCID_PHASE.store(2 * round, Ordering::SeqCst);
    }
    yield_forever()
}

extern "C" fn yield_forever() -> ! {
    loop {
        SEEN_CPUS.fetch_or(1 << current_cpu(), Ordering::SeqCst);
        unsafe { sys_schedule() };
    }
}

/// Counts its runs in `CHILD_RUNS[i]` and yields forever, recording where it runs.
fn count_forever(i: usize) -> ! {
    loop {
        CHILD_RUNS[i].fetch_add(1, Ordering::SeqCst);
        SEEN_CPUS.fetch_or(1 << current_cpu(), Ordering::SeqCst);
        unsafe { sys_schedule() };
    }
}

/// The second thread of the child container.
extern "C" fn child_counter() -> ! {
    count_forever(1)
}

/// Counts its runs on the CPU in `TICK_PROBE_CPU` and yields forever.
extern "C" fn tick_probe() -> ! {
    loop {
        if current_cpu() == TICK_PROBE_CPU.load(Ordering::SeqCst) {
            TICK_PROBE_RUNS.fetch_add(1, Ordering::SeqCst);
        }
        unsafe { sys_schedule() };
    }
}

/// dom0's second thread, holding the new endpoint in descriptor 0: the other side of every IPC test of
/// `test_ipc`, then exits while serving dom0's last call.
extern "C" fn ipc_thread() -> ! {
    ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(0) });
    ok(NR_SEND_EMPTY, unsafe { sys_send_empty(0) });
    ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(0) });
    ok(NR_SEND_EMPTY, unsafe { sys_send_empty(0) });
    let value = ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    ok_eq(NR_REPLY_AND_RECEIVE_USIZE, unsafe { sys_reply_and_receive_usize(0, value + 1) }, 0);
    ok_eq(NR_REPLY_AND_RECEIVE, unsafe { sys_reply_and_receive(0) }, 0);
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// The reply server, holding the endpoint of `test_reply` in descriptor 0: takes dom0's call, waits until the second client's call
/// queues behind it, which `reply_and_receive` refuses, replies to dom0 and keeps running to take and answer the queued call, then exits.
extern "C" fn reply_server() -> ! {
    let value = ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    REPLY_SERVER_HOLDS_CALL.store(true, Ordering::SeqCst);
    let ret = retry("the second reply client to queue its call", "ErrorIpcNoPeer", || unsafe { sys_send_empty_no_block(0) });
    expect_error("send_empty_no_block on a queued call", ret, "ErrorIpcSameDirection");
    expect_error("reply_and_receive with a queued call", unsafe { sys_reply_and_receive_usize(0, value + 1) }, "ErrorIpcSameDirection");
    ok_eq(NR_REPLY_USIZE, unsafe { sys_reply_usize(value + 1) }, 0);
    ok_eq(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) }, 0);
    ok_eq(NR_REPLY, unsafe { sys_reply() }, 0);
    REPLY_SERVER_DONE.store(true, Ordering::SeqCst);
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// The second reply client, holding the endpoint of `test_reply` in descriptor 0: calls once the server holds dom0's call, so its call
/// queues behind it, then exits.
extern "C" fn reply_client() -> ! {
    wait_yield("the reply server to hold dom0's call", || REPLY_SERVER_HOLDS_CALL.load(Ordering::SeqCst));
    ok_eq(NR_CALL, unsafe { sys_call(0) }, 0);
    REPLY_CLIENT_DONE.store(true, Ordering::SeqCst);
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// A worker of `test_page_fault`, holding the pager endpoint in descriptor 0: takes dom0's call; outside the no-endpoint case starts the
/// case's pager and names the endpoint as its pager endpoint, and when the case wants the fault handed off waits until the pager waits;
/// then reads its unmapped page. Coming back means the pager resumed it: it records the value and exits while still serving dom0's call,
/// which dom0 sees as ErrorIpcCalleeExited, as when its page fault ends it.
extern "C" fn fault_worker() -> ! {
    let case = FAULT_CASE.load(Ordering::SeqCst);
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    if case == FAULT_NO_ENDPOINT {
        ok(NR_SET_PAGER, unsafe { sys_set_pager(NO_PAGER) });
    } else {
        fund(1);
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(fault_pager), stack_top(&raw const FAULT_PAGER_STACK), false) });
        ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
        if case != FAULT_RESUME_QUEUED {
            let ret = retry("the pager to wait for a call", "ErrorIpcNoPeer", || unsafe { sys_receive_empty_no_block(0) });
            expect_error("receive_empty_no_block on a waiting pager", ret, "ErrorIpcSameDirection");
        }
    }
    let value = unsafe { ((VA_FAULT + case * 4096) as *const u64).read_volatile() };
    FAULT_VALUE.store(value, Ordering::SeqCst);
    FAULT_RESUMED.store(true, Ordering::SeqCst);
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// The worker of `test_exception`, holding the pager endpoint in descriptor 0: takes dom0's call and executes `ud2`, whose #UD in
/// ring 3 ends it while it still serves the call.
extern "C" fn ud2_worker() -> ! {
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    unsafe { core::arch::asm!("ud2") };
    fail("ud2 returned", 0)
}

/// The first thread of `test_exit_process`'s child process, holding the pager endpoint in descriptor 0: starts the second thread,
/// then serves one of dom0's calls and exits while serving it.
extern "C" fn exit_child_first() -> ! {
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(exit_child_serve), stack_top(&raw const EXIT_CHILD_STACKS[1]), false) });
    exit_child_serve()
}

/// Takes one of dom0's calls on descriptor 0 and exits while serving it.
extern "C" fn exit_child_serve() -> ! {
    ok(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) });
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// A twin of `test_kill_refund`: holds only what its creation charged and blocks on its descriptor 0 until it is killed.
extern "C" fn refund_twin() -> ! {
    REFUND_BLOCKED.fetch_add(1, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    fail("receive_empty of a child of test_kill_refund returned", ret)
}

/// The refund child of `test_kill_refund`: moves `REFUND_QUOTA` from the container into its own process, then blocks like its twins.
extern "C" fn refund_child() -> ! {
    ok(NR_ALLOC_QUOTA_4K, unsafe { sys_alloc_quota_4k(REFUND_QUOTA) });
    refund_twin()
}

/// The only thread of `test_exit_container`'s child container: asks for its CPU to go Off, which it does at the offline check of
/// the idle loop after the exit, and exits.
extern "C" fn exit_container_root() -> ! {
    EXIT_ROOT_EXITING.store(true, Ordering::SeqCst);
    ok(NR_CPU_OFFLINE_REQUEST, unsafe { sys_cpu_offline_request(EXIT_CPU) });
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// The root thread of `test_zombie_stress`'s child container, holding the pager endpoint in descriptor 0: starts a child process with
/// three yielding threads, then polls `new_endpoint` into its occupied descriptor until the kill makes it return ErrorContainerKilled,
/// and exits, which the kernel refuses. A thread the killer marked first is taken by the killer's running-to-idle IPI while it polls.
extern "C" fn stress_root() -> ! {
    let (image, pages) = image_range();
    ok(NR_ALLOC_QUOTA_4K, unsafe { sys_alloc_quota_4k(6 + 3 * pages + CONTAINER_FUNDING - CONTAINER_PROCESS_QUOTA) });
    ok(NR_ALLOC_THREAD_QUOTA_4K, unsafe { sys_alloc_thread_quota_4k(6 + 3 * pages + CONTAINER_FUNDING) });
    ok(NR_NEW_PROCESS, unsafe { sys_new_process(image, pages, entry(stress_process), stack_top(&raw const STRESS_PROCESS_STACKS[0]), false) });
    STRESS_READY.store(true, Ordering::SeqCst);
    loop {
        let ret = unsafe { sys_new_endpoint(0) };
        if error_name(ret) == "ErrorContainerKilled" {
            break;
        }
        if error_name(ret) != "ErrorIpcEndpointTargetInUse" && error_name(ret) != "ErrorThreadKilled" {
            fail("new_endpoint into an occupied descriptor", ret);
        }
        unsafe { sys_schedule() };
    }
    unsafe { syscall0(NR_THREAD_EXIT) };
    yield_forever()
}

/// The first thread of `test_zombie_stress`'s child process: starts two more threads, and all three yield until the kill.
extern "C" fn stress_process() -> ! {
    fund(2);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(yield_forever), stack_top(&raw const STRESS_PROCESS_STACKS[1]), false) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(yield_forever), stack_top(&raw const STRESS_PROCESS_STACKS[2]), false) });
    yield_forever()
}

/// The pager of a `test_page_fault` case, holding the pager endpoint in descriptor 0. In the queued case it first waits until the
/// worker's fault call is queued, so it accepts the call instead of being handed it. It checks the message (a user read of a page that
/// is not present, at the worker's page, from a lower-half instruction), then by case: maps the page, writes a value and resumes the
/// worker with a bare reply or with reply_and_receive; ends it with a usize reply of either kind; or exits holding the fault. A pager
/// that still waits afterwards exits when dom0's cleanup call reaches it.
extern "C" fn fault_pager() -> ! {
    let case = FAULT_CASE.load(Ordering::SeqCst);
    let va = VA_FAULT + case * 4096;
    if case == FAULT_RESUME_QUEUED {
        let ret = retry("the worker's page-fault call to queue", "ErrorIpcNoPeer", || unsafe { sys_send_empty_no_block(0) });
        expect_error("send_empty_no_block on a queued page-fault call", ret, "ErrorIpcSameDirection");
    }
    let fault = unsafe { syscall1(NR_RECEIVE_CALL, 0) };
    let error_code = ok(NR_RECEIVE_CALL, fault.rax);
    if error_code & 0b101 != 0b100 || fault.rdx != va || fault.rsi >> 47 != 0 {
        log::error!("self-test: page fault message: error code {:#x}, address {:#x}, rip {:#x}; expected a user read of {:#x}", error_code, fault.rdx, fault.rsi, va);
        unsafe { sys_debug_exit(1) };
    }
    if case == FAULT_RESUME_HANDOFF || case == FAULT_RESUME_QUEUED {
        fund(4);
        ok(NR_MMAP_4K, unsafe { sys_mmap_4k(va, 1) });
        unsafe { (va as *mut u64).write_volatile(MAGIC ^ case as u64) };
    }
    match case {
        FAULT_RESUME_HANDOFF => {
            ok_eq(NR_REPLY, unsafe { sys_reply() }, 0);
            ok_eq(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) }, 0);
        }
        FAULT_RESUME_QUEUED => ok_eq(NR_REPLY_AND_RECEIVE, unsafe { sys_reply_and_receive(0) }, 0),
        FAULT_REPLY_USIZE => {
            ok_eq(NR_REPLY_USIZE, unsafe { sys_reply_usize(1) }, 0);
            ok_eq(NR_RECEIVE_CALL, unsafe { sys_receive_call(0) }, 0);
        }
        FAULT_REPLY_AND_RECEIVE_USIZE => ok_eq(NR_REPLY_AND_RECEIVE_USIZE, unsafe { sys_reply_and_receive_usize(0, 1) }, 0),
        _ => {}
    }
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// The word the pager writes at the start of page `index` for the process with PCID `pcid`.
fn lazy_word(pcid: usize, index: usize) -> u64 {
    MAGIC ^ ((pcid as u64) << 32) ^ index as u64
}

fn fill_lazy_page(pcid: usize, index: usize, page: *mut u64) {
    unsafe { page.write_volatile(lazy_word(pcid, index)) };
}

/// The entry of `pcid` in `PAGER_PCIDS`, taken by its first served fault; the pager's thread is the only writer.
fn pager_entry(pcid: usize) -> usize {
    for i in 0..2 {
        if PAGER_PCIDS[i].load(Ordering::SeqCst) == 0 {
            PAGER_PCIDS[i].store(pcid, Ordering::SeqCst);
        }
        if PAGER_PCIDS[i].load(Ordering::SeqCst) == pcid {
            return i;
        }
    }
    fail("a third process faulted on the lazy window", pcid as isize)
}

/// The pages the pager has shared into the process with PCID `pcid` so far.
fn faults_of(pcid: usize) -> usize {
    (0..2).find(|&i| PAGER_PCIDS[i].load(Ordering::SeqCst) == pcid).map_or(0, |i| PAGER_FAULTS[i].load(Ordering::SeqCst))
}

/// The pager's report, made before it answers: counts the pages shared per PCID, records the PCID whose far page was refused for lack
/// of quota and the fault past the window, and fails on anything else.
fn report_lazy(served: vsys::pager::Served) {
    use vsys::pager::Served;
    match served {
        Served::Shared { pcid, evicted, .. } => {
            pass(NR_CALLER_PCID);
            pass(NR_SHARE_CALLER_4K);
            if evicted.is_some() {
                pass(NR_UNMAP_CALLER_4K);
            }
            PAGER_FAULTS[pager_entry(pcid)].fetch_add(1, Ordering::SeqCst);
        }
        Served::Refused { pcid, index, ret } if index == LAZY_FAR_PAGE && error_name(ret) == "ErrorNoQuota" => PAGER_NO_QUOTA_PCID.store(pcid, Ordering::SeqCst),
        Served::Ended { addr, .. } if addr == VA_LAZY + LAZY_WINDOW_PAGES * 4096 => PAGER_SAW_END.store(true, Ordering::SeqCst),
        Served::Ended { addr, .. } => fail("a lazy fault outside the window", addr as isize),
        Served::Refused { ret, .. } => fail("share_caller_4k", ret),
        Served::Unidentified { ret, .. } => fail("caller_pcid", ret),
        Served::AlreadyMapped { pcid, .. } => fail("a lazy page mapped twice", pcid as isize),
        Served::Forgotten { pcid, .. } => fail("the pager forgot a lazy process", pcid as isize),
        Served::Failed { what, ret } => fail(what, ret),
    }
}

/// The pager process of `test_pager`: one thread serving both lazy processes on descriptor 0, with records for two processes.
extern "C" fn pager_child() -> ! {
    vsys::pager::serve::<2>(0, &PAGER_CONFIG)
}

/// Lazy process `who` names descriptor 0 as its pager and learns, from the first word of its first page, the PCID by which the pager
/// keyed it. It then reads its four pages of the window, which carry that PCID, and page 0 again, which the pager unmapped from it
/// meanwhile and must map again. Its three 4K quota pay the L3, L2 and L1 pages of its first fault; every later fault finds them and
/// is served while the thread has no quota left.
fn read_lazy_pages(who: usize) -> usize {
    ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
    fund(3);
    let pcid = (unsafe { (VA_LAZY as *const u64).read_volatile() } >> 32) as usize;
    LAZY_PCID[who].store(pcid, Ordering::SeqCst);
    for i in 0..LAZY_PAGES {
        expect_word("a lazy page", VA_LAZY + i * 4096, lazy_word(pcid, i));
        LAZY_VERIFIED[who].fetch_add(1, Ordering::SeqCst);
    }
    let served = faults_of(pcid);
    expect_word("a lazy page the pager evicted", VA_LAZY, lazy_word(pcid, 0));
    if faults_of(pcid) != served + 1 {
        fail("the evicted lazy page did not fault again", who as isize);
    }
    LAZY_VERIFIED[who].fetch_add(1, Ordering::SeqCst);
    pcid
}

/// Lazy process A: reads its pages, then starts a thread that faults on the far page, waits until the pager refused it for this
/// process, and yields forever.
extern "C" fn lazy_a() -> ! {
    let pcid = read_lazy_pages(LAZY_A);
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(lazy_far), stack_top(&raw const LAZY_FAR_STACK), false) });
    wait_yield("the pager to refuse the far page", || PAGER_NO_QUOTA_PCID.load(Ordering::SeqCst) == pcid);
    yield_forever()
}

/// Lazy process B: reads its pages, then starts a thread that faults past the window, and yields forever.
extern "C" fn lazy_b() -> ! {
    read_lazy_pages(LAZY_B);
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(lazy_escape), stack_top(&raw const LAZY_ESCAPE_STACK), false) });
    yield_forever()
}

/// A thread of A, with no 4K quota of its own, that faults on the far page: its 2M window exists (A's first fault built the L2 page)
/// but its L1 page does not, so the pager's share checks this thread's quota and is refused with ErrorNoQuota, and the pager ends the
/// thread.
extern "C" fn lazy_far() -> ! {
    ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
    let _ = unsafe { ((VA_LAZY + LAZY_FAR_PAGE * 4096) as *const u64).read_volatile() };
    LAZY_ESCAPED.store(true, Ordering::SeqCst);
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// A thread of B that faults past the window: the pager ends it.
extern "C" fn lazy_escape() -> ! {
    ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
    let _ = unsafe { ((VA_LAZY + LAZY_WINDOW_PAGES * 4096) as *const u64).read_volatile() };
    LAZY_ESCAPED.store(true, Ordering::SeqCst);
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("thread_exit returned", ret)
}

/// First thread of the IOMMU child process: takes the DMA test device over the root endpoint and
/// attaches it to its own IOMMU table. Only the root process may claim a function.
extern "C" fn iommu_child() -> ! {
    let (bus, dev, fun) = dma_bdf();
    // dom0 first sends the device while it still maps a BAR page of it: both sides get ErrorIpcPciBarMapped.
    expect_error("receive_pci while the sender maps a BAR page", unsafe { sys_receive_pci(ROOT_ENDPOINT, bus, dev, fun) }, "ErrorIpcPciBarMapped");
    CHILD_SAW_BAR_MAPPED.store(true, Ordering::SeqCst);
    ok(NR_RECEIVE_PCI, unsafe { sys_receive_pci(ROOT_ENDPOINT, bus, dev, fun) });
    // The new owner maps a BAR page of the device and reads it; the kill later reclaims that mapping.
    fund(4);
    ok(NR_MAP_PCI_BAR_4K, unsafe { sys_map_pci_bar_4k(EDU_SLOT.load(Ordering::SeqCst), 0, VA_CHILD_BAR) });
    expect_io_id("the IOMMU child's BAR page", VA_CHILD_BAR);
    ok(NR_PCI_ATTACH_DMA, unsafe { sys_pci_attach_dma(bus, dev, fun) });
    expect_error("pci_claim by a child process", unsafe { sys_pci_claim(bus, dev, fun) }, "ErrorPciNotRootProcess");
    checked!("pci_claim_child", "refused");
    IOMMU_CHILD_ATTACHED.store(true, Ordering::SeqCst);
    yield_forever()
}

/// First thread of the peer child process, holding the root endpoint: receives that endpoint again
/// into descriptor 1 and sends on it, then sends dom0 a page of the shared image.
extern "C" fn peer_child() -> ! {
    ok(NR_RECEIVE_ENDPOINT, unsafe { sys_receive_endpoint(ROOT_ENDPOINT, 1) });
    ok(NR_SEND_EMPTY, unsafe { sys_send_empty(1) });
    ok(NR_SEND_PAGES, unsafe { sys_send_pages(ROOT_ENDPOINT, (&raw const SHARED_PAGE) as usize, 1) });
    // The IO page dom0 sends: device memory is never shared, so the rendezvous fails its owner check on both sides.
    fund(4);
    expect_error("receive_pages of an IO page", unsafe { sys_receive_pages(ROOT_ENDPOINT, VA_IO, 1) }, "ErrorIpcPageOwnerMismatch");
    checked!("io_send", "refused");
    PEER_DONE.store(true, Ordering::SeqCst);
    yield_forever()
}

/// Root thread of the child container, holding dom0's root endpoint: moves its funding to itself,
/// starts a thread that keeps its CPU busy, receives a CPU from dom0, and brings it online.
extern "C" fn container_child() -> ! {
    ok(NR_ALLOC_QUOTA_4K, unsafe { sys_alloc_quota_4k(CONTAINER_FUNDING - CONTAINER_PROCESS_QUOTA) });
    ok(NR_ALLOC_THREAD_QUOTA_4K, unsafe { sys_alloc_thread_quota_4k(CONTAINER_FUNDING) });
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(child_counter), stack_top(&raw const CONTAINER_YIELD_STACK), false) });
    let cpu = ok(NR_RECEIVE_CPU, unsafe { sys_receive_cpu(ROOT_ENDPOINT) });
    if cpu != 3 {
        log::error!("self-test: receive_cpu returned CPU {}, expected 3", cpu);
        unsafe { sys_debug_exit(1) };
    }
    ok(NR_CPU_ONLINE, unsafe { sys_cpu_online(cpu) });
    CONTAINER_CPU_ONLINED.store(true, Ordering::SeqCst);
    count_forever(0)
}

/// Root thread of a child container that never runs: its only CPU has no processor.
extern "C" fn never_runs() -> ! {
    log::error!("self-test: the container on an absent CPU ran");
    unsafe { sys_debug_exit(1) }
}

/// 4K, 2M, and 1G pages: fresh pages read as zero and hold what is written; 2M blocks split and merge.
/// Returns false when the boot found no free 1G block.
fn test_memory() -> bool {
    fund(256);
    // Quota goes back from the thread to the process and from the process to the container; neither holds more than it has.
    ok(NR_RETURN_THREAD_QUOTA_4K, unsafe { sys_return_thread_quota_4k(1) });
    ok(NR_RETURN_QUOTA_4K, unsafe { sys_return_quota_4k(1) });
    expect_error("return_quota_4k beyond the process quota", unsafe { sys_return_quota_4k(usize::MAX) }, "ErrorNoQuota");
    ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_4K, 4) });
    for i in 0..4 {
        expect_word("a fresh 4K page", VA_4K + i * 4096, 0);
        unsafe { ((VA_4K + i * 4096) as *mut u64).write_volatile(MAGIC ^ i as u64) };
        expect_word("a written 4K page", VA_4K + i * 4096, MAGIC ^ i as u64);
    }
    ok(NR_UNMAP_4K, unsafe { sys_unmap_4k(VA_4K, 4) });

    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(1) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(1) });
    ok(NR_RETURN_THREAD_QUOTA_2M, unsafe { sys_return_thread_quota_2m(1) });
    ok(NR_RETURN_QUOTA_2M, unsafe { sys_return_quota_2m(1) });
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(1) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(1) });
    ok(NR_MMAP_2M, unsafe { sys_mmap_2m(VA_2M, 1) });
    for off in [0, SIZE_2M / 2, SIZE_2M - 8] {
        expect_word("a fresh 2M page", VA_2M + off, 0);
        unsafe { ((VA_2M + off) as *mut u64).write_volatile(MAGIC ^ off as u64) };
        expect_word("a written 2M page", VA_2M + off, MAGIC ^ off as u64);
    }
    // The unmap refunds the 2M quota to the thread, which splits it into 512 4K quota and merges back.
    ok(NR_UNMAP_2M, unsafe { sys_unmap_2m(VA_2M, 1) });
    ok_eq(NR_SPLIT_2M, unsafe { sys_split_2m(1) }, 1);
    ok_eq(NR_MERGE_2M, unsafe { sys_merge_2m(1) }, 1);

    let ret = unsafe { sys_alloc_quota_1g(1) };
    if error_name(ret) == "ErrorContainerQuotaInsufficient" {
        // The 1G syscalls log their skip lines at the end.
        return false;
    }
    ok(NR_ALLOC_QUOTA_1G, ret);
    ok(NR_ALLOC_THREAD_QUOTA_1G, unsafe { sys_alloc_thread_quota_1g(1) });
    ok(NR_RETURN_THREAD_QUOTA_1G, unsafe { sys_return_thread_quota_1g(1) });
    ok(NR_RETURN_QUOTA_1G, unsafe { sys_return_quota_1g(1) });
    ok(NR_ALLOC_QUOTA_1G, unsafe { sys_alloc_quota_1g(1) });
    ok(NR_ALLOC_THREAD_QUOTA_1G, unsafe { sys_alloc_thread_quota_1g(1) });
    ok(NR_MMAP_1G, unsafe { sys_mmap_1g(VA_1G, 1) });
    for off in [0, SIZE_1G / 2, SIZE_1G - 8] {
        expect_word("a fresh 1G page", VA_1G + off, 0);
        unsafe { ((VA_1G + off) as *mut u64).write_volatile(MAGIC ^ off as u64) };
        expect_word("a written 1G page", VA_1G + off, MAGIC ^ off as u64);
    }
    ok(NR_UNMAP_1G, unsafe { sys_unmap_1g(VA_1G, 1) });
    true
}

/// VT-d with QEMU's `edu`: dom0 cannot attach the unowned device; once claimed, it cannot claim it again; once attached
/// to dom0's IOMMU table, the device reads a page dom0 maps at the probe IOVA and faults again once it is unmapped.
fn test_iommu() {
    let bdf = unsafe { sys_debug_dma_device() };
    if bdf < 0 {
        fail("finding the DMA test device (QEMU edu)", bdf);
    }
    DMA_BDF.store(bdf as usize, Ordering::SeqCst);
    let (bus, dev, fun) = dma_bdf();
    let (id, _, bar_pages) = unsafe { sys_pci_info(bus, dev, fun) };
    if id < 0 || id as usize & 0xffff_ffff != EDU_VENDOR_DEVICE || bar_pages == 0 {
        log::error!("self-test: pci_info of {:02x}:{:02x}.{} returned {:#x} with {} BAR0 pages", bus, dev, fun, id, bar_pages);
        unsafe { sys_debug_exit(1) };
    }
    checked!("pci_info");
    let Some((slot, _, _)) = find_bar_slot(bdf as usize, 0) else { fail("finding edu's BAR0 slot", -1) };
    EDU_SLOT.store(slot, Ordering::SeqCst);
    expect_error("pci_attach_dma of an unowned function", unsafe { sys_pci_attach_dma(bus, dev, fun) }, "ErrorPciOwnerMismatch");
    checked!("pci_attach_unowned", "refused");
    expect_error("map_pci_bar_4k of an unowned function", unsafe { sys_map_pci_bar_4k(slot, 0, VA_BAR) }, "ErrorPciOwnerMismatch");
    checked!("pci_bar_unowned", "refused");
    ok(NR_PCI_CLAIM, unsafe { sys_pci_claim(bus, dev, fun) });
    expect_error("pci_claim of an owned function", unsafe { sys_pci_claim(bus, dev, fun) }, "ErrorPciAlreadyOwned");
    checked!("pci_claim_twice", "refused");
    ok(NR_PCI_ATTACH_DMA, unsafe { sys_pci_attach_dma(bus, dev, fun) });
    ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_DMA, 1) });
    unsafe { (VA_DMA as *mut u64).write_volatile(MAGIC) };
    ok(NR_IOMMU_MAP_4K, unsafe { sys_iommu_map_4k(VA_DMA, PROBE_IOVA, 1) });
    let reason = unsafe { sys_debug_dma_probe() };
    if reason != 0 {
        fail("DMA read of the IOMMU-mapped page", reason);
    }
    ok(NR_IOMMU_UNMAP_4K, unsafe { sys_iommu_unmap_4k(PROBE_IOVA, 1) });
    let reason = unsafe { sys_debug_dma_probe() };
    if reason <= 0 {
        fail("DMA read after iommu_unmap_4k (expected a fault)", reason);
    }
    ok(NR_UNMAP_4K, unsafe { sys_unmap_4k(VA_DMA, 1) });
}

/// Device memory through edu's BAR0, which dom0 owns and has attached: bad slot and page indices are refused; dom0 maps
/// BAR0's first page and reads the identification register; an IO page can be neither IOMMU-mapped nor removed by the
/// generic `unmap_4k`; `unmap_pci_bar_4k` refuses a RAM page; and a second BAR page is mapped, unmapped for good, and
/// leaves the first one readable. The first page stays mapped for `test_processes`.
fn test_io() {
    let (bus, dev, fun) = dma_bdf();
    let slot = EDU_SLOT.load(Ordering::SeqCst);
    let (_, bar0, bar_pages) = unsafe { sys_pci_info(bus, dev, fun) };
    expect_error("map_pci_bar_4k of a bad slot", unsafe { sys_map_pci_bar_4k(BAD_SLOT, 0, VA_BAR) }, "ErrorPciBarSlotInvalid");
    expect_error("map_pci_bar_4k of a page past the BAR", unsafe { sys_map_pci_bar_4k(slot, bar_pages, VA_BAR) }, "ErrorPciBarSlotInvalid");
    expect_error("map_pci_bar_2m of a 1 MiB BAR", unsafe { sys_map_pci_bar_2m(slot, 0, VA_BAR_2M) }, "ErrorPciBarSlotInvalid");
    checked!("pci_bar_bad_slot", "refused");

    fund(16);
    ok(NR_MAP_PCI_BAR_4K, unsafe { sys_map_pci_bar_4k(slot, 0, VA_BAR) });
    IO_ID_OFFSET.store(bar0 & 0xfff, Ordering::SeqCst);
    let id = unsafe { ((VA_BAR + (bar0 & 0xfff)) as *const u32).read_volatile() } as usize;
    if id & 0xff != 0xed {
        log::error!("self-test: edu identification at {:#x} reads {:#x}", VA_BAR + (bar0 & 0xfff), id);
        unsafe { sys_debug_exit(1) };
    }
    IO_ID.store(id, Ordering::SeqCst);
    checked!("io_read");
    expect_error("map_pci_bar_4k over a mapped VA", unsafe { sys_map_pci_bar_4k(slot, 0, VA_BAR) }, "ErrorVaInUse");

    expect_error("iommu_map_4k of an IO page", unsafe { sys_iommu_map_4k(VA_BAR, PROBE_IOVA, 1) }, "ErrorIommuVaNotMapped");
    checked!("iommu_io", "refused");
    expect_error("unmap_4k of an IO page", unsafe { sys_unmap_4k(VA_BAR, 1) }, "Error");
    expect_io_id("the IO page after a refused unmap_4k", VA_BAR);
    checked!("unmap_4k_io", "refused");

    ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_4K, 1) });
    expect_error("unmap_pci_bar_4k of a RAM page", unsafe { sys_unmap_pci_bar_4k(VA_4K) }, "ErrorPciBarNotMapped");
    ok(NR_UNMAP_4K, unsafe { sys_unmap_4k(VA_4K, 1) });
    checked!("unmap_pci_bar_ram", "refused");

    let last = VA_BAR + 4096;
    ok(NR_MAP_PCI_BAR_4K, unsafe { sys_map_pci_bar_4k(slot, bar_pages - 1, last) });
    ok(NR_UNMAP_PCI_BAR_4K, unsafe { sys_unmap_pci_bar_4k(last) });
    expect_error("unmap_pci_bar_4k of an unmapped page", unsafe { sys_unmap_pci_bar_4k(last) }, "ErrorPciBarNotMapped");
    let ret = unsafe { sys_iommu_map_4k(last, PROBE_IOVA, 1) };
    if ret >= 0 {
        fail("iommu_map_4k of an unmapped IO page (expected an error)", ret);
    }
    expect_io_id("the IO page next to an unmapped one", VA_BAR);
    checked!("io_unmap");
}

/// A BAR above 4 GiB, when the boot has one (QEMU ivshmem's BAR2 in the extra high-BAR boot): dom0 claims ivshmem, maps
/// the first and the last 2M chunk of BAR2 with `map_pci_bar_2m`, writes and reads both ends of each, checks that the
/// generic `unmap_2m` refuses an IO page, and unmaps both. Returns whether it ran.
fn test_high_bar() -> bool {
    let mut i = 0;
    loop {
        let (key, base, size) = unsafe { sys_pci_bar(i) };
        if key < 0 {
            check_skipped("io_high_bar", "no ivshmem BAR above 4 GiB");
            return false;
        }
        let key = key as usize;
        if key >> 24 == IVSHMEM_VENDOR_DEVICE && key & 0xff == 2 && base >= 1 << 32 && size >= SIZE_2M {
            let bdf = (key >> 8) & 0xffff;
            ok(NR_PCI_CLAIM, unsafe { sys_pci_claim(bdf >> 8, (bdf >> 3) & 0x1f, bdf & 7) });
            fund(4);
            let chunks = [(0, VA_BAR_2M), (size / SIZE_2M - 1, VA_BAR_2M + SIZE_2M)];
            for (index, va) in chunks {
                ok(NR_MAP_PCI_BAR_2M, unsafe { sys_map_pci_bar_2m(i, index, va) });
                for off in [0, SIZE_2M - 8] {
                    unsafe { ((va + off) as *mut u64).write_volatile(MAGIC ^ (va + off) as u64) };
                    expect_word("an ivshmem word above 4 GiB", va + off, MAGIC ^ (va + off) as u64);
                }
            }
            expect_error("unmap_2m of a 2M IO page", unsafe { sys_unmap_2m(VA_BAR_2M, 1) }, "Error");
            for (_, va) in chunks {
                ok(NR_UNMAP_PCI_BAR_2M, unsafe { sys_unmap_pci_bar_2m(va) });
            }
            expect_error("unmap_pci_bar_2m of an unmapped chunk", unsafe { sys_unmap_pci_bar_2m(VA_BAR_2M) }, "ErrorPciBarNotMapped");
            checked!("io_high_bar", "BAR2 at {:#x}, {:#x} bytes", base, size);
            return true;
        }
        i += 1;
    }
}

/// Threads and IPC on dom0's CPU: a new endpoint, a second thread on it that answers every IPC kind
/// and exits, which fails dom0's last call with ErrorIpcCalleeExited.
fn test_ipc() {
    fund(4);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(NEW_ENDPOINT) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(NEW_ENDPOINT, entry(ipc_thread), stack_top(&raw const IPC_STACK), false) });
    let ret = retry("send_empty_no_block", "ErrorIpcNoPeer", || unsafe { sys_send_empty_no_block(NEW_ENDPOINT) });
    ok(NR_SEND_EMPTY_NO_BLOCK, ret);
    let ret = retry("receive_empty_no_block", "ErrorIpcNoPeer", || unsafe { sys_receive_empty_no_block(NEW_ENDPOINT) });
    ok(NR_RECEIVE_EMPTY_NO_BLOCK, ret);
    ok(NR_SEND_EMPTY, unsafe { sys_send_empty(NEW_ENDPOINT) });
    ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(NEW_ENDPOINT) });
    ok_eq(NR_CALL_USIZE, unsafe { sys_call_usize(NEW_ENDPOINT, 41) }, 42);
    ok_eq(NR_CALL, unsafe { sys_call(NEW_ENDPOINT) }, 0);
    expect_error("call to the exiting thread", unsafe { sys_call(NEW_ENDPOINT) }, "ErrorIpcCalleeExited");
    pass(NR_THREAD_EXIT);
}

/// Plain replies on dom0's CPU: a reply without a recorded caller fails; a server thread takes dom0's call, replies with a value and
/// keeps running, and serves a second client, whose call queued meanwhile, with `receive_call` and `reply`.
fn test_reply() {
    expect_error("reply without a recorded caller", unsafe { sys_reply() }, "ErrorReplyOutOfPhase");
    fund(3);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(REPLY_ENDPOINT) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(REPLY_ENDPOINT, entry(reply_server), stack_top(&raw const REPLY_SERVER_STACK), false) });
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(REPLY_ENDPOINT, entry(reply_client), stack_top(&raw const REPLY_CLIENT_STACK), false) });
    ok_eq(NR_CALL_USIZE, unsafe { sys_call_usize(REPLY_ENDPOINT, 41) }, 42);
    wait_yield("the reply server and the second client to finish", || REPLY_SERVER_DONE.load(Ordering::SeqCst) && REPLY_CLIENT_DONE.load(Ordering::SeqCst));
}

/// Page faults forwarded to a pager thread (a thread of dom0 standing in for a pager process): resumed after the pager maps the page,
/// through a bare reply and through reply_and_receive, with the fault handed to a waiting pager or queued until it accepts; ended
/// without a pager endpoint, by a usize reply of either kind, and when the pager exits holding the fault. Each worker serves a call of
/// dom0 while it faults, so its end reaches dom0 as ErrorIpcCalleeExited.
fn test_page_fault() {
    expect_error("set_pager past the descriptors", unsafe { sys_set_pager(1 << 20) }, "InvalidArgument");
    fund(1);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(PAGER_ENDPOINT) });
    for case in 0..FAULT_CASES {
        let resumed = case == FAULT_RESUME_HANDOFF || case == FAULT_RESUME_QUEUED;
        FAULT_CASE.store(case, Ordering::SeqCst);
        FAULT_RESUMED.store(false, Ordering::SeqCst);
        fund(1);
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(PAGER_ENDPOINT, entry(fault_worker), stack_top(&raw const FAULT_WORKER_STACK), false) });
        expect_error("call to a faulting worker", unsafe { sys_call(PAGER_ENDPOINT) }, "ErrorIpcCalleeExited");
        if FAULT_RESUMED.load(Ordering::SeqCst) != resumed || (resumed && FAULT_VALUE.load(Ordering::SeqCst) != MAGIC ^ case as u64) {
            log::error!("self-test: page fault case {}: resumed {}, read {:#x}", case, FAULT_RESUMED.load(Ordering::SeqCst), FAULT_VALUE.load(Ordering::SeqCst));
            unsafe { sys_debug_exit(1) };
        }
        if case != FAULT_NO_ENDPOINT && case != FAULT_PAGER_EXITS {
            expect_error("call to the pager of the page fault", unsafe { sys_call(PAGER_ENDPOINT) }, "ErrorIpcCalleeExited");
        }
        checked!(PAGE_FAULT_CHECKS[case]);
    }
}

/// Demand paging by one pager thread for two lazy processes on one endpoint, told apart by caller_pcid: share_caller_4k,
/// unmap_caller_4k and caller_pcid refused without a page-fault caller; each lazy process's four pages filled on demand under its own
/// PCID, its first fault paying three page-table pages and the later ones served at zero quota; page 0 of each evicted by
/// unmap_caller_4k from that process and mapped again at its next fault; a zero-quota thread of A refused with ErrorNoQuota on a page
/// whose L1 page is missing; a fault of B past the window ending the faulting thread. The lazy processes are killed before the
/// pager, which outlives them with their pages recorded.
fn test_pager() {
    expect_error("share_caller_4k without a caller", unsafe { sys_share_caller_4k(VA_4K, VA_LAZY, 1) }, "ErrorNoPageFaultCaller");
    expect_error("unmap_caller_4k without a caller", unsafe { sys_unmap_caller_4k(VA_LAZY, 1) }, "ErrorNoPageFaultCaller");
    expect_error("caller_pcid without a caller", unsafe { sys_caller_pcid() }, "ErrorNoPageFaultCaller");
    let (image, pages) = image_range();
    fund(3 * (6 + 3 * pages) + 1);
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(PAGER_PROCESS_ENDPOINT) });
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, unsafe { sys_new_process_with_endpoint(image, pages, PAGER_PROCESS_ENDPOINT, entry(pager_child), stack_top(&raw const PAGER_CHILD_STACK), false) });
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, unsafe { sys_new_process_with_endpoint(image, pages, PAGER_PROCESS_ENDPOINT, entry(lazy_a), stack_top(&raw const LAZY_A_STACK), false) });
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, unsafe { sys_new_process_with_endpoint(image, pages, PAGER_PROCESS_ENDPOINT, entry(lazy_b), stack_top(&raw const LAZY_B_STACK), false) });
    wait_yield("both lazy processes and their pager", || {
        LAZY_VERIFIED.iter().all(|v| v.load(Ordering::SeqCst) == LAZY_PAGES + 1)
            && PAGER_NO_QUOTA_PCID.load(Ordering::SeqCst) != 0 && PAGER_SAW_END.load(Ordering::SeqCst)
    });
    if LAZY_ESCAPED.load(Ordering::SeqCst) {
        fail("a fault the pager ended came back", 0);
    }
    let (a, b) = (LAZY_PCID[LAZY_A].load(Ordering::SeqCst), LAZY_PCID[LAZY_B].load(Ordering::SeqCst));
    if a == 0 || b == 0 || a == b || PAGER_NO_QUOTA_PCID.load(Ordering::SeqCst) != a {
        fail("the pager did not tell the lazy processes apart", a as isize);
    }
    if faults_of(a) != LAZY_PAGES + 1 || faults_of(b) != LAZY_PAGES + 1 {
        fail("the pager served a lazy process's faults other than as its own", b as isize);
    }
    // Children are numbered in creation order: the pager process, A, B. A and B go first, so the pager outlives its clients with
    // their pages recorded; then the pager, whose thread waits in receive_call.
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(1) });
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(1) });
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    checked!("pager");
}

/// A ring-3 exception other than a page fault ends the faulting thread: a worker serving dom0's call executes `ud2`, so dom0's call
/// fails with ErrorIpcCalleeExited.
fn test_exception() {
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(PAGER_ENDPOINT, entry(ud2_worker), stack_top(&raw const UD2_WORKER_STACK), false) });
    expect_error("call to a worker that executes ud2", unsafe { sys_call(PAGER_ENDPOINT) }, "ErrorIpcCalleeExited");
    checked!("ring3_exception");
}

/// A child process whose two threads both exit, each while serving a call of dom0: the first takes the non-root, non-last exit, the
/// second the last, which leaves the process a zombie without its container's lock; dom0 then kills the zombie.
fn test_exit_process() {
    let (image, pages) = image_range();
    fund(6 + 3 * pages);
    let ret = unsafe { sys_new_process_with_endpoint(image, pages, PAGER_ENDPOINT, entry(exit_child_first), stack_top(&raw const EXIT_CHILD_STACKS[0]), false) };
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, ret);
    expect_error("call to the first exiting thread of a child process", unsafe { sys_call(PAGER_ENDPOINT) }, "ErrorIpcCalleeExited");
    expect_error("call to the last exiting thread of a child process", unsafe { sys_call(PAGER_ENDPOINT) }, "ErrorIpcCalleeExited");
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    checked!("exit_process", "both threads exited, the zombie process killed");
}

/// A child container whose only thread exits: the root exit, which leaves the container a zombie. The thread asks for its CPU to go
/// Off first, so the CPU is Off only once the exit is done; dom0 waits for that and kills the zombie container.
fn test_exit_container() {
    let (image, pages) = image_range();
    fund(9 + CONTAINER_FUNDING + 3 * pages);
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
    wait_off(EXIT_CPU);
    let ret = unsafe { sys_new_container(image, pages, CONTAINER_FUNDING, CONTAINER_PROCESS_QUOTA, EXIT_CPU, entry(exit_container_root), stack_top(&raw const EXIT_ROOT_STACK), false) };
    ok(NR_NEW_CONTAINER, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, EXIT_CPU) });
    wait_yield("the exiting container thread to start", || EXIT_ROOT_EXITING.load(Ordering::SeqCst));
    wait_yield("the exited container's CPU to go Off", || error_name(unsafe { sys_cpu_offline_request_child(0, EXIT_CPU) }) == "ErrorCpuAlreadyOff");
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    checked!("exit_container", "the root thread exited, the zombie container killed");
}

/// Almost always a zombie: a child container's root thread polls a container-locking syscall until the kill of its container makes
/// it fail, then exits while the killer still reclaims the container's child process, whose threads the walk kills before the root's.
/// The kill must succeed whether or not the root thread became a zombie first; the kernel's exit log counts zombie threads.
fn test_zombie_stress() {
    let (image, pages) = image_range();
    let funding = 6 + 3 * pages + CONTAINER_FUNDING + 2;
    fund(9 + funding + 3 * pages);
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
    wait_off(EXIT_CPU);
    let ret = unsafe {
        sys_new_container_with_endpoint(image, pages, funding, CONTAINER_PROCESS_QUOTA, EXIT_CPU, PAGER_ENDPOINT, entry(stress_root), stack_top(&raw const STRESS_ROOT_STACK), false)
    };
    ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, EXIT_CPU) });
    wait_yield("the stress container to start its child process", || STRESS_READY.load(Ordering::SeqCst));
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    checked!("zombie_stress", "the container killed while its root thread exits");
}

/// Moves the whole 4K quota that `alloc`, syscall `nr`, takes from (dom0's container pool or dom0's process) one level down, the
/// largest power of two first, and returns the amount; every refused move must fail with `short`.
fn drain(alloc: unsafe fn(usize) -> isize, nr: usize, short: &str) -> usize {
    let mut moved = 0;
    for bit in (0..48).rev() {
        let ret = unsafe { alloc(1 << bit) };
        if ret >= 0 {
            pass(nr);
            moved += 1 << bit;
        } else if error_name(ret) != short {
            fail(name(nr), ret);
        }
    }
    moved
}

/// A killed child of dom0's own container returns what it held, the pages its creation charged and its process quota, to dom0's
/// process and nothing to the container. dom0 moves its container's 4K pool into its process and that into its thread, then kills
/// two twins and a refund child that moved `REFUND_QUOTA` into its own process, all blocked receivers; after each kill the pool is
/// still empty, and the process quota regained is the same for the second twin and `REFUND_QUOTA` more for the refund child. The
/// first kill may also reclaim killed threads that earlier tests left in dom0's container. Runs last: the pool stays empty.
fn test_kill_refund() {
    let (image, pages) = image_range();
    fund(1 + 3 * (6 + 3 * pages));
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(REFUND_ENDPOINT) });
    let children: [extern "C" fn() -> !; 3] = [refund_twin, refund_twin, refund_child];
    for (i, child) in children.into_iter().enumerate() {
        let ret = unsafe { sys_new_process_with_endpoint(image, pages, REFUND_ENDPOINT, entry(child), stack_top(&raw const REFUND_STACKS[i]), false) };
        ok(NR_NEW_PROCESS_WITH_ENDPOINT, ret);
    }
    wait_yield("the children of test_kill_refund to block", || REFUND_BLOCKED.load(Ordering::SeqCst) == 3);
    drain(sys_alloc_quota_4k, NR_ALLOC_QUOTA_4K, "ErrorContainerQuotaInsufficient");
    drain(sys_alloc_thread_quota_4k, NR_ALLOC_THREAD_QUOTA_4K, "ErrorNoQuota");
    // dom0's children: the plain child of `test_processes`, then these three in creation order.
    let mut regained = [0usize; 3];
    for got in regained.iter_mut() {
        ok(NR_KILL_PROCESS, unsafe { sys_kill_process(1) });
        expect_error("alloc_quota_4k after a kill in dom0's container", unsafe { sys_alloc_quota_4k(1) }, "ErrorContainerQuotaInsufficient");
        *got = drain(sys_alloc_thread_quota_4k, NR_ALLOC_THREAD_QUOTA_4K, "ErrorNoQuota");
    }
    if regained[1] == 0 || regained[0] < regained[1] || regained[2] != regained[1] + REFUND_QUOTA {
        log::error!("self-test: the killer's process regained {:?} 4K quota, expected [>= n, n > 0, n + {}]", regained, REFUND_QUOTA);
        unsafe { sys_debug_exit(1) };
    }
    checked!("kill_process_refund", "the killer's process regained {:?} 4K quota, the container pool nothing", regained);
}

/// Child processes sharing dom0's image: one that receives the root endpoint and sends a page back (an IO page dom0
/// sends it is refused), one with an IOMMU table that takes the DMA device, maps a BAR page of it and attaches it, and a
/// plain one that keeps yielding. The device is refused while dom0 still maps a BAR page of it and sent once dom0 unmaps
/// it. The first two are killed, which leaves the DMA device unowned although the child mapped its BAR, so dom0 claims it
/// again; the plain one and a yielding thread of dom0 keep CPUs busy for `test_cpus`.
fn test_processes() {
    let (image, pages) = image_range();
    let (bus, dev, fun) = dma_bdf();
    fund(4 * (6 + 3 * pages) + 2);
    let ret = unsafe { sys_new_process_with_endpoint(image, pages, ROOT_ENDPOINT, entry(peer_child), stack_top(&raw const PEER_STACK), false) };
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, ret);
    ok(NR_SEND_ENDPOINT, unsafe { sys_send_endpoint(ROOT_ENDPOINT, ROOT_ENDPOINT) });
    ok(NR_RECEIVE_EMPTY, unsafe { sys_receive_empty(ROOT_ENDPOINT) });
    ok(NR_RECEIVE_PAGES, unsafe { sys_receive_pages(ROOT_ENDPOINT, VA_PAGES, 1) });
    unsafe { (VA_PAGES as *mut u64).write_volatile(MAGIC) };
    expect_word("the page sent by the peer child, through its own mapping", (&raw const SHARED_PAGE) as usize, MAGIC);
    expect_error("send_pages of an IO page", unsafe { sys_send_pages(ROOT_ENDPOINT, VA_BAR, 1) }, "ErrorIpcPageOwnerMismatch");
    wait_yield("the peer child", || PEER_DONE.load(Ordering::SeqCst));

    let ret = unsafe { sys_new_process_with_iommu_and_endpoint(image, pages, ROOT_ENDPOINT, entry(iommu_child), stack_top(&raw const IOMMU_CHILD_STACK), false) };
    ok(NR_NEW_PROCESS_WITH_IOMMU_AND_ENDPOINT, ret);
    expect_error("send_pci while a BAR page is mapped", unsafe { sys_send_pci(ROOT_ENDPOINT, bus, dev, fun) }, "ErrorIpcPciBarMapped");
    ok(NR_UNMAP_PCI_BAR_4K, unsafe { sys_unmap_pci_bar_4k(VA_BAR) });
    wait_yield("the IOMMU child to see the refused transfer", || CHILD_SAW_BAR_MAPPED.load(Ordering::SeqCst));
    ok(NR_SEND_PCI, unsafe { sys_send_pci(ROOT_ENDPOINT, bus, dev, fun) });
    checked!("pci_bar_send_mapped", "refused, then sent after unmap_pci_bar_4k");
    wait_yield("the IOMMU child to attach the device", || IOMMU_CHILD_ATTACHED.load(Ordering::SeqCst));

    ok(NR_NEW_PROCESS, unsafe { sys_new_process(image, pages, entry(yield_forever), stack_top(&raw const PLAIN_STACK), false) });
    fund(4);
    ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_SHARED_PCID_PRIVATE, 1) });
    unsafe { (VA_SHARED_PCID_PRIVATE as *mut u64).write_volatile(SHARED_PCID_PARENT_WORD) };
    ok(NR_NEW_PROCESS_SHARE_PCID, unsafe { sys_new_process_share_pcid(image, pages, entry(shared_pcid_child), stack_top(&raw const SHARE_PCID_STACK), false) });
    wait_yield("the child sharing dom0's PCID", || SHARE_PCID_RAN.load(Ordering::SeqCst));
    // A round in which the child and then dom0 check their words on one cpu switched that cpu between two address spaces
    // with one PCID: dom0 reading its own word there shows the switch flushed the child's entry.
    let mut same_cpu_rounds = 0;
    for round in 1..=8 {
        SHARE_PCID_PHASE.store(2 * round - 1, Ordering::SeqCst);
        wait_yield("the child's shared-PCID turn", || SHARE_PCID_PHASE.load(Ordering::SeqCst) == 2 * round);
        expect_word("the parent's private mapping with a shared PCID", VA_SHARED_PCID_PRIVATE, SHARED_PCID_PARENT_WORD);
        if current_cpu() == SHARE_PCID_CHILD_CPU.load(Ordering::SeqCst) {
            same_cpu_rounds += 1;
        }
    }
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(3) });
    expect_word("the parent's mapping after killing the shared-PCID child", VA_SHARED_PCID_PRIVATE, SHARED_PCID_PARENT_WORD);
    ok(NR_UNMAP_4K, unsafe { sys_unmap_4k(VA_SHARED_PCID_PRIVATE, 1) });
    checked!("share_pcid_isolation", "8 handshakes, {} with the child and dom0 on one cpu, distinct mappings at the same VA, child killed", same_cpu_rounds);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(yield_forever), stack_top(&raw const YIELD_STACK), false) });
    // Children are numbered in creation order: the peer child, then the IOMMU child, which maps a BAR page of the device.
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    ok(NR_PCI_CLAIM, unsafe { sys_pci_claim(bus, dev, fun) });
    checked!("pci_claim_after_kill", "the killed owner had mapped a BAR page");
}

/// CPU 1 comes online and pulls a yielding thread (or dom0's). Then whichever of CPUs 0 and 1 dom0 does
/// not run on goes Off at its yielding thread's next yield and comes back online: dom0 must not take
/// its own CPU Off, since a thread left on an Off CPU waits there until the CPU is online again.
fn test_cpus() {
    ok(NR_CPU_ONLINE, unsafe { sys_cpu_online(1) });
    wait_yield("a dom0 thread on CPU 1", || SEEN_CPUS.load(Ordering::SeqCst) & 0b10 != 0);
    let target = match current_cpu() {
        0 => 1,
        1 => 0,
        cpu => fail("dom0 runs on neither CPU 0 nor CPU 1", -(cpu as isize)),
    };
    ok(NR_CPU_OFFLINE_REQUEST, unsafe { sys_cpu_offline_request(target) });
    let ret = retry("cpu_online after cpu_offline_request", "ErrorCpuNotOff", || unsafe { sys_cpu_online(target) });
    ok(NR_CPU_ONLINE, ret);
}

/// Whether timer ticks preempt a thread: dom0 queues a probe thread on its own CPU and spins there without a syscall, so
/// only a tick runs the probe on that CPU. False on a `no-timer` kernel, and also when another CPU took the probe first.
fn timer_ticks() -> bool {
    TICK_PROBE_CPU.store(current_cpu(), Ordering::SeqCst);
    fund(1);
    ok(NR_NEW_THREAD, unsafe { sys_new_thread(entry(tick_probe), stack_top(&raw const TICK_PROBE_STACK), false) });
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while unsafe { core::arch::x86_64::_rdtsc() } - start < TICK_PROBE_SPIN {
        if TICK_PROBE_RUNS.load(Ordering::SeqCst) > 0 {
            return true;
        }
        core::hint::spin_loop();
    }
    false
}

/// With timer ticks: CPU 3 of the child container goes Off while one of the container's two threads runs there, which
/// leaves that thread on CPU 3's run queue; CPU 2 stays busy with the other thread, so only its periodic orphan pull
/// takes the stranded thread over, and both threads must run again.
fn test_orphan_pull() {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    loop {
        let ret = unsafe { sys_cpu_offline_request_child(0, 3) };
        if error_name(ret) == "ErrorCpuAlreadyOff" {
            break;
        }
        if ret < 0 || unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            fail("waiting for CPU 3 to go Off", ret);
        }
        ok(NR_SCHEDULE, unsafe { sys_schedule() });
    }
    let runs = [CHILD_RUNS[0].load(Ordering::SeqCst), CHILD_RUNS[1].load(Ordering::SeqCst)];
    wait_yield("both child container threads to run with CPU 3 Off", || {
        CHILD_RUNS[0].load(Ordering::SeqCst) > runs[0] && CHILD_RUNS[1].load(Ordering::SeqCst) > runs[1]
    });
    checked!("orphan_pull", "a thread left on an Off CPU ran again");
}

/// Two child containers: one gets CPU 2 and the root endpoint, runs once dom0 brings CPU 2 online,
/// receives CPU 3 from dom0 and brings it online; the other gets an absent CPU and never runs. With timer ticks, CPU 3
/// goes Off while a thread of the first one runs there (`test_orphan_pull`). Both are killed.
fn test_containers() {
    let ticks = timer_ticks();
    let (image, pages) = image_range();
    // Each container takes 2 of the thread's 2M quota: the one merge_2m left plus 3 of the boot's 4.
    fund(2 * (9 + CONTAINER_FUNDING + 3 * pages));
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(3) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(3) });
    let ret = unsafe {
        sys_new_container_with_endpoint(image, pages, CONTAINER_FUNDING, CONTAINER_PROCESS_QUOTA, 2, ROOT_ENDPOINT, entry(container_child), stack_top(&raw const CONTAINER_STACK), false)
    };
    ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, 2) });
    ok(NR_SEND_CPU, unsafe { sys_send_cpu(ROOT_ENDPOINT, 3) });
    wait_yield("the child container to bring CPU 3 online", || CONTAINER_CPU_ONLINED.load(Ordering::SeqCst));
    if ticks {
        wait_yield("a child container thread on CPU 3", || SEEN_CPUS.load(Ordering::SeqCst) & 0b1000 != 0);
    }
    ok(NR_CPU_OFFLINE_REQUEST_CHILD, unsafe { sys_cpu_offline_request_child(0, 3) });
    if ticks {
        test_orphan_pull();
    } else {
        check_skipped("orphan_pull", "no timer tick preempted a spinning thread");
    }

    let ret = unsafe { sys_new_container(image, pages, CONTAINER_FUNDING, CONTAINER_PROCESS_QUOTA, ABSENT_CPU, entry(never_runs), stack_top(&raw const IOMMU_CHILD_STACK), false) };
    ok(NR_NEW_CONTAINER, ret.rax);
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(1) });
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    expect_error("kill_container without children", unsafe { sys_kill_container(0) }, "ErrorInvalidChild");
}

#[no_mangle]
pub extern "C" fn _start() -> ! {
    if log::set_logger(&LOGGER).is_ok() {
        log::set_max_level(log::LevelFilter::Info);
    }
    log::info!("Hello from dom0!");
    log_plan();
    ok(NR_SCHEDULE, unsafe { sys_schedule() });
    if unsafe { sys_debug_null(false) } != 0 || unsafe { sys_debug_null(true) } != 0 {
        log::error!("self-test: debug_null failed");
        unsafe { sys_debug_exit(1) };
    }
    checked!("debug_null");
    let has_1g = test_memory();
    test_iommu();
    test_io();
    let has_bar_2m = test_high_bar();
    test_ipc();
    test_reply();
    test_page_fault();
    test_pager();
    test_exception();
    test_exit_process();
    test_processes();
    test_cpus();
    test_containers();
    test_exit_container();
    test_zombie_stress();
    fp_test::test_fp();
    selector_test::test_selectors();
    test_kill_refund();
    // The plain child, the last child process.
    ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
    expect_error("kill_process without children", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");

    let mut missing = false;
    for (nr, name) in SYSCALLS {
        if PASSED[nr / 64].load(Ordering::SeqCst) & (1 << (nr % 64)) != 0 {
            continue;
        }
        if !has_1g && SYSCALLS_1G.contains(&nr) {
            log::info!("self-test: {} skipped: the boot found no free 1G block (no CPUID pdpe1gb)", name);
        } else if !has_bar_2m && SYSCALLS_BAR_2M.contains(&nr) {
            log::info!("self-test: {} skipped: no BAR holds a whole 2M chunk (no ivshmem BAR above 4 GiB)", name);
        } else {
            log::error!("self-test: {} was not exercised", name);
            missing = true;
        }
    }
    for (i, name) in CHECKS.iter().enumerate() {
        if !check_done(i) {
            log::error!("self-test: check {} neither passed nor was skipped", name);
            missing = true;
        }
    }
    if missing {
        unsafe { sys_debug_exit(1) };
    }
    log::info!("dom0 self-test passed");
    unsafe { sys_debug_exit(0) };
}

#[panic_handler]
pub fn panic(info: &PanicInfo) -> ! {
    log::error!("dom0 panic: {}", info);
    unsafe { sys_debug_exit(1) };
}
