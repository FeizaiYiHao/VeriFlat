//! Dom0 test program: exercises the VeriFlat syscalls over the trap layer.

#![no_std]
#![no_main]

extern crate alloc;

mod bar;
#[cfg(feature = "payload-path")]
mod courier;
mod fp_bench;
#[cfg(feature = "payload-path")]
mod handoff;
mod ice_bench;
mod ice_direct;
// The default `ice_chan` runs the zero-copy shapes only; feature `payload-path` swaps in the one with the copy and map
// data paths, payload touch and jumbo frames (ice_chan_payload.rs), see `payload_gate` below.
#[cfg(not(feature = "payload-path"))]
mod ice_chan;
#[cfg(feature = "payload-path")]
#[path = "ice_chan_payload.rs"]
mod ice_chan;
mod ice_xproc;
mod nvme;
mod slab_alloc;
mod unmap_cpus;

use core::panic::PanicInfo;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, AtomicUsize, Ordering};

use vsys::*;

/// A mapping target inside dom0's user half (L4 index 1): 32 GiB above the base.
const TEST_VA: usize = 0x80_0000_0000 + 0x8_0000_0000;
const TEST_PAGES: usize = 4;

/// Endpoint descriptor 0 is the root endpoint given to dom0's first thread.
const ENDPOINT: usize = 0;

static mut THREAD_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
static mut WORKER_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
static PINGS: AtomicUsize = AtomicUsize::new(0);

/// Bit `n` is set once a dom0 thread ran on CPU `n`.
static SEEN_CPUS: AtomicUsize = AtomicUsize::new(0);
static STOP_WORKER: AtomicBool = AtomicBool::new(false);
static WORKER_STOPPED: AtomicBool = AtomicBool::new(false);
/// While set, the worker spins without touching its page, so the page's TLB entry stays cached
/// on the worker's CPU; `WORKER_PAUSED` acknowledges it and `WORKER_CPU` is where it spins.
static PAUSE_WORKER: AtomicBool = AtomicBool::new(false);
static WORKER_PAUSED: AtomicBool = AtomicBool::new(false);
static WORKER_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Build variable VERIFLAT_SHOOTDOWN_CYCLE: the TLB shootdown check of section 2 starts with the worker and dom0's thread both on
/// CPU 0, so its CPU Off / On cycling branch runs (the default boot reaches that branch only when CPU 1 pulled neither thread,
/// which it never did in 23 bench boots). A sitter thread keeps CPU 1 busy, so that CPU 1 pulls nothing, until the branch has
/// asked for CPU 1 to go Off; then it blocks for good, CPU 1 goes Off at its idle loop's offline check, and once online again
/// pulls one of the two threads.
const SHOOTDOWN_CYCLE: bool = option_env!("VERIFLAT_SHOOTDOWN_CYCLE").is_some();
static SITTER_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
static SITTER_STOP: AtomicBool = AtomicBool::new(false);
static mut SITTER_STACK: [u8; 16384] = [0; 16384];

/// TSC cycles a wait loop may spin before the test fails.
const WAIT_LIMIT: u64 = 20_000_000_000;

static mut CHILD_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
/// `bus << 8 | device << 3 | function` of the kernel's DMA test device.
static DMA_BDF: AtomicUsize = AtomicUsize::new(0);
/// Whether the kernel has a DMA test device (QEMU's `edu`); without one the DMA tests are skipped.
static HAS_DMA_DEVICE: AtomicBool = AtomicBool::new(false);
static CHILD_MAY_ATTACH: AtomicBool = AtomicBool::new(false);
static CHILD_ATTACHED: AtomicBool = AtomicBool::new(false);

/// VT-d fault reasons the DMA probe reports.
const FAULT_CONTEXT_NOT_PRESENT: isize = 2;
const FAULT_READ_NOT_PRESENT: isize = 6;

static mut PLAIN_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
static mut PEER_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
static PLAIN_CHILD_RAN: AtomicBool = AtomicBool::new(false);
static PEER_DONE: AtomicBool = AtomicBool::new(false);

static mut CONTAINER_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
/// One plus the CPU the child container's root thread first ran on; 0 until it runs.
static CONTAINER_CHILD_CPU: AtomicUsize = AtomicUsize::new(0);
static CONTAINER_CHILD_ONLINED: AtomicBool = AtomicBool::new(false);
/// The child container keeps `CONTAINER_FUNDING - CONTAINER_PROCESS_QUOTA` of its 4K funding and
/// its root process gets `CONTAINER_PROCESS_QUOTA`.
const CONTAINER_FUNDING: usize = 8;
const CONTAINER_PROCESS_QUOTA: usize = 4;

static mut ENDPOINT_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
static NEW_ENDPOINT_USED: AtomicBool = AtomicBool::new(false);
/// The empty descriptor where dom0 creates a new endpoint.
const NEW_ENDPOINT: usize = 2;
/// Endpoint nobody sends on: the worker blocks on it once done, so its CPU goes idle again.
const PARK_ENDPOINT: usize = 3;
/// The user data segment (GDT index 3, RPL 3): a selector ring 3 may load into fs/gs.
const USER_DATA_SELECTOR: u16 = 0x1b;

/// Interleaved rounds of the syscall return timing, and null syscalls per path in each round.
const RETURN_ROUNDS: usize = 5;
const RETURN_CALLS: u64 = 100_000;

static mut SPINNER_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
/// The register spinner spins in phase 0, then in phase 1, and stops at 2.
static SPINNER_PHASE: AtomicU8 = AtomicU8::new(0);
/// 0 while the register spinner runs, then `SPINNER_OK` or `SPINNER_FAILED`.
static SPINNER_RESULT: AtomicUsize = AtomicUsize::new(0);
const SPINNER_OK: usize = 1;
const SPINNER_FAILED: usize = 2;
/// The spinner's r11 in phase 0: IF and DF set, which no rflags of dom0 has (Rust code keeps DF clear).
const SPINNER_R11: u64 = 0x602;
/// dom0 yields this many times in each spinner phase, so the spinner is preempted and resumed repeatedly.
const SPINNER_ROUNDS: usize = 10;
/// Threads created back to back to time `new_thread`.
const TIMED_THREADS: usize = 32;
/// Ping-pong round trips over the root endpoint to time IPC.
const IPC_ROUNDS: u64 = 1000;
/// Fresh 4K pages mapped, touched, and unmapped per round, and the timed rounds, to time `mmap_4k`
/// and `unmap_4k`.
const MMAP_PAGES: usize = 64;
const MMAP_ROUNDS: u64 = 1000;
/// Fresh 4K pages mapped and touched by each variant of the mmap-only timing, and the region of each
/// variant: a separate GiB of dom0's user half that nothing mapped before, so every variant builds its
/// own page tables.
const MMAP_ONLY_PAGES: usize = 16384;
const MMAP_ONLY_VA: [usize; 2] = [0xc0_0000_0000, 0xc0_4000_0000];
static mut PONG_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
static mut CALL_SERVER_STACK: [u8; 64 * 1024] = [0; 64 * 1024];
/// Untimed call round trips before the timed ones of the cross-process call timing.
const CROSS_CALL_WARMUP: usize = 100;
static mut CROSS_CALL_SERVER_STACK: [u8; 64 * 1024] = [0; 64 * 1024];

/// One page of dom0's image that a child process sends back to dom0 over IPC.
#[repr(C, align(4096))]
struct PageBuffer([u64; 512]);
static mut SHARED_PAGE: PageBuffer = PageBuffer([0; 512]);
/// Where dom0 receives that page: free in dom0's user half.
const PAGES_VA: usize = TEST_VA + 0x10_0000;
const PAGE_MAGIC: u64 = 0x5afe_9a9e;

/// The heap of each process running dom0's image; only the NVMe benchmark allocates.
#[global_allocator]
static HEAP: slab_alloc::Heap = slab_alloc::Heap;

extern "C" {
    /// The first and one-past-last bytes of dom0's loaded image (linker-defined).
    static __ehdr_start: u8;
    static _end: u8;
}

/// The CPU this thread runs on: the kernel stores the CPU ID in `IA32_TSC_AUX`.
fn current_cpu() -> usize {
    let mut aux = 0u32;
    unsafe { core::arch::x86_64::__rdtscp(&mut aux) };
    aux as usize
}

fn note_cpu() {
    SEEN_CPUS.fetch_or(1 << current_cpu(), Ordering::SeqCst);
}

/// Spins until `done` holds, recording the CPUs this thread runs on.
fn wait_for(what: &str, done: impl Fn() -> bool) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while !done() {
        note_cpu();
        if unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            log::error!("timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
        core::hint::spin_loop();
    }
}

/// `check` without the success log: for timed loops, where a serial line costs more than the call.
fn quiet(name: &str, ret: isize) {
    if ret < 0 {
        log::error!("{} failed: {} ({})", name, ret, error_name(ret));
        unsafe { sys_debug_exit(1) };
    }
}

/// `quiet` returning the value of a successful call.
fn quiet_value(name: &str, ret: isize) -> usize {
    quiet(name, ret);
    ret as usize
}

fn check(name: &str, ret: isize) -> usize {
    if ret < 0 {
        log::error!("{} failed: {} ({})", name, ret, error_name(ret));
        unsafe { sys_debug_exit(1) };
    }
    log::info!("{} -> {}", name, ret);
    ret as usize
}

/// Logs a syscall result without failing the test.
/// Fails the test unless the syscall returned the model error `expected`.
fn expect_error(name: &str, ret: isize, expected: &str) {
    log::info!("{} -> {} ({})", name, ret, if ret < 0 { error_name(ret) } else { "ok" });
    if ret >= 0 || error_name(ret) != expected {
        log::error!("{}: expected {}", name, expected);
        unsafe { sys_debug_exit(1) };
    }
}

fn dma_bdf() -> (usize, usize, usize) {
    let bdf = DMA_BDF.load(Ordering::SeqCst);
    (bdf >> 8, (bdf >> 3) & 0x1f, bdf & 0x7)
}

/// Has the DMA test device read through the IOMMU and fails unless it faulted with `reason`.
fn expect_dma_fault(when: &str, reason: isize) {
    let ret = unsafe { sys_debug_dma_probe() };
    log::info!("DMA {} -> fault reason {}", when, ret);
    if ret != reason {
        log::error!("DMA {}: expected fault reason {}", when, reason);
        unsafe { sys_debug_exit(1) };
    }
}

/// First thread of the child process, which shares dom0's image: takes the DMA test device over
/// the root endpoint and attaches it to its own IOMMU table. Without the device it only yields.
extern "C" fn child_process() -> ! {
    if HAS_DMA_DEVICE.load(Ordering::SeqCst) {
        let (bus, dev, fun) = dma_bdf();
        check("child receive_pci", unsafe { sys_receive_pci(ENDPOINT, bus, dev, fun) });
        // dom0 first checks that the transfer detached the function.
        while !CHILD_MAY_ATTACH.load(Ordering::SeqCst) {
            unsafe { sys_schedule() };
        }
        check("child pci_attach_dma", unsafe { sys_pci_attach_dma(bus, dev, fun) });
        CHILD_ATTACHED.store(true, Ordering::SeqCst);
    }
    loop {
        unsafe { sys_schedule() };
    }
}

/// Second thread: answers two empty messages on the root endpoint and sends one, then yields until
/// retired.
extern "C" fn second_thread() -> ! {
    log::info!("second thread running");
    for _ in 0..2 {
        check("receive_empty", unsafe { sys_receive_empty(ENDPOINT) });
        PINGS.fetch_add(1, Ordering::SeqCst);
    }
    log::info!("second thread done, pings = {}", PINGS.load(Ordering::SeqCst));
    check("send_empty", unsafe { sys_send_empty(ENDPOINT) });
    // An idle CPU that comes online pulls this thread, so it records where it runs.
    retire_when_asked()
}

/// Worker thread: keeps a mapped page in its TLB on whatever CPU it runs, until told to stop.
extern "C" fn worker_thread() -> ! {
    let p = TEST_VA as *mut u64;
    while !STOP_WORKER.load(Ordering::SeqCst) {
        note_cpu();
        if PAUSE_WORKER.load(Ordering::SeqCst) {
            WORKER_CPU.store(current_cpu(), Ordering::SeqCst);
            WORKER_PAUSED.store(true, Ordering::SeqCst);
            core::hint::spin_loop();
            continue;
        }
        WORKER_PAUSED.store(false, Ordering::SeqCst);
        unsafe { p.write_volatile(p.read_volatile() + 1) };
    }
    WORKER_STOPPED.store(true, Ordering::SeqCst);
    // Descriptor 0 of this thread is `PARK_ENDPOINT`.
    check("worker receive_empty on the park endpoint", unsafe { sys_receive_empty(0) });
    loop {
        unsafe { sys_schedule() };
    }
}

/// The sitter of VERIFLAT_SHOOTDOWN_CYCLE, holding the park endpoint in descriptor 0: spins on CPU 1 without a syscall (CPU 1 is
/// busy, so it pulls no thread) until the cycling branch asked for CPU 1 to go Off, then blocks on the park endpoint for good.
extern "C" fn sitter_thread() -> ! {
    while !SITTER_STOP.load(Ordering::SeqCst) {
        note_cpu();
        SITTER_CPU.store(current_cpu(), Ordering::SeqCst);
        core::hint::spin_loop();
    }
    check("sitter receive_empty on the park endpoint", unsafe { sys_receive_empty(0) });
    loop {
        unsafe { sys_schedule() };
    }
}

/// First thread of a child process created without an endpoint.
extern "C" fn plain_child() -> ! {
    PLAIN_CHILD_RAN.store(true, Ordering::SeqCst);
    loop {
        unsafe { sys_schedule() };
    }
}

/// First thread of a child process sharing the root endpoint: receives that endpoint again into
/// slot 1 and uses it, sends a page of the shared image to dom0, and tries to take a CPU from dom0.
extern "C" fn peer_child() -> ! {
    check("peer receive_endpoint", unsafe { sys_receive_endpoint(ENDPOINT, 1) });
    check("peer send_empty on slot 1", unsafe { sys_send_empty(1) });
    check("peer send_pages", unsafe { sys_send_pages(ENDPOINT, (&raw const SHARED_PAGE) as usize, 1) });
    expect_error("peer receive_cpu", unsafe { sys_receive_cpu(ENDPOINT) }, "ErrorIpcSameContainer");
    PEER_DONE.store(true, Ordering::SeqCst);
    loop {
        unsafe { sys_schedule() };
    }
}

/// Root thread of the child container, which shares dom0's image and holds the root endpoint in
/// descriptor 0: spends its funding, receives a CPU from dom0 over the endpoint, and brings it online.
extern "C" fn container_child() -> ! {
    CONTAINER_CHILD_CPU.store(current_cpu() + 1, Ordering::SeqCst);
    check("container child alloc_quota_4k", unsafe { sys_alloc_quota_4k(CONTAINER_FUNDING - CONTAINER_PROCESS_QUOTA) });
    check("container child alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(CONTAINER_FUNDING) });
    expect_error("container child alloc_quota_2m", unsafe { sys_alloc_quota_2m(1) }, "ErrorContainerQuotaInsufficient");
    let cpu = check("container child receive_cpu", unsafe { sys_receive_cpu(ENDPOINT) });
    check("container child cpu_online", unsafe { sys_cpu_online(cpu) });
    CONTAINER_CHILD_ONLINED.store(true, Ordering::SeqCst);
    loop {
        unsafe { sys_schedule() };
    }
}

/// Thread holding dom0's new endpoint in descriptor 0: without thread quota it cannot create an
/// endpoint of its own, and it receives one empty message on the new endpoint, then yields until
/// retired.
extern "C" fn endpoint_thread() -> ! {
    expect_error("endpoint thread new_endpoint without quota", unsafe { sys_new_endpoint(1) }, "ErrorNoQuota");
    check("endpoint thread receive_empty", unsafe { sys_receive_empty(ENDPOINT) });
    NEW_ENDPOINT_USED.store(true, Ordering::SeqCst);
    retire_when_asked()
}

/// Spins in two phases while dom0 resumes it from preempted frames, then checks its registers and
/// yields until retired.
/// Phase 0 keeps rcx at the loop head and r11 = `SPINNER_R11`: a resume through `sysretq` at the loop
/// head would load r11 into rflags, setting DF. Phase 1 keeps rcx = 0 and r11 = the loop's own
/// rflags: a resume through `sysretq` would jump to address 0.
extern "C" fn register_spinner() -> ! {
    let ok: u32;
    unsafe {
        core::arch::asm!(
            "lea rcx, [rip + 2f]",
            "mov r11, {magic}",
            "2:",
            "cmp byte ptr [{phase}], 0",
            "je 2b",
            "xor {ok:e}, {ok:e}",
            "lea {tmp}, [rip + 2b]",
            "cmp rcx, {tmp}",
            "jne 4f",
            "cmp r11, {magic}",
            "jne 4f",
            "pushfq",
            "pop {tmp}",
            "test {tmp}, {df}",
            "jnz 4f",
            "xor ecx, ecx",
            "cmp byte ptr [{phase}], 1",
            "pushfq",
            "pop {tmp}",
            "mov r11, {tmp}",
            "3:",
            "cmp byte ptr [{phase}], 1",
            "je 3b",
            "test rcx, rcx",
            "jnz 4f",
            "cmp r11, {tmp}",
            "jne 4f",
            "mov {ok:e}, 1",
            "4:",
            "cld",
            phase = in(reg) SPINNER_PHASE.as_ptr(),
            magic = const SPINNER_R11,
            df = const 1 << 10,
            ok = out(reg) ok,
            tmp = out(reg) _,
            out("rcx") _,
            out("r11") _,
        );
    }
    SPINNER_RESULT.store(if ok == 1 { SPINNER_OK } else { SPINNER_FAILED }, Ordering::SeqCst);
    retire_when_asked()
}

/// Answers `IPC_ROUNDS` pings on the root endpoint, then yields until retired.
extern "C" fn pong_thread() -> ! {
    for _ in 0..IPC_ROUNDS {
        quiet("pong receive_empty", unsafe { sys_receive_empty(ENDPOINT) });
        quiet("pong send_empty", unsafe { sys_send_empty(ENDPOINT) });
    }
    retire_when_asked()
}

/// Serves calls on the root endpoint, replying each value plus one, until a plain `send_empty` from
/// dom0 meets its receive-call wait and fails the rendezvous with ErrorIpcTypeMismatch; then yields
/// until retired. It runs as a dom0 thread, and as the first thread of the cross-process timing's
/// child, which holds the root endpoint in descriptor 0 too.
extern "C" fn call_server_thread() -> ! {
    let mut value = quiet_value("server receive_call", unsafe { sys_receive_call(ENDPOINT) });
    loop {
        let ret = unsafe { sys_reply_and_receive_usize(ENDPOINT, value + 1) };
        if ret < 0 {
            expect_error("server reply_and_receive_usize after the last call", ret, "ErrorIpcTypeMismatch");
            break;
        }
        value = ret as usize;
    }
    retire_when_asked()
}

/// The FP timings of `fp_bench` first, which leave no thread behind, then the plain IPC and call round trips; logs both side by side.
fn time_round_trips() {
    let (fp_ipc, fp_call) = fp_bench::time_fp_round_trips();
    let (ipc, call) = (time_ipc_round_trip(), time_call_round_trip());
    log::info!("round trips without / with floating point: IPC {} / {} TSC cycles, call {} / {} TSC cycles", ipc, fp_ipc, call, fp_call);
}

/// Times one call round trip (call_usize, answered by `call_server_thread`'s reply_and_receive_usize,
/// each a direct switch to the other thread) while only these threads are runnable on this CPU, and
/// checks that each reply is the sent value plus one. Returns the TSC cycles of one round trip.
fn time_call_round_trip() -> u64 {
    expect_error("reply_and_receive without a caller", unsafe { sys_reply_and_receive(ENDPOINT) }, "ErrorReplyOutOfPhase");
    let sp = (&raw const CALL_SERVER_STACK) as usize + 64 * 1024 - 8;
    check("new_thread_with_endpoint (call server)", unsafe { sys_new_thread_with_endpoint(ENDPOINT, call_server_thread as *const () as usize, sp, false) });
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    for i in 0..IPC_ROUNDS as usize {
        let reply = quiet_value("call_usize", unsafe { sys_call_usize(ENDPOINT, i) });
        if reply != i + 1 {
            log::error!("call_usize({}) replied {}", i, reply);
            unsafe { sys_debug_exit(1) };
        }
    }
    let cycles = (unsafe { core::arch::x86_64::_rdtsc() } - start) / IPC_ROUNDS;
    log::info!("call round trip: {} TSC cycles (2 syscalls, 2 direct switches) over {} rounds", cycles, IPC_ROUNDS);
    expect_error("send_empty to a receive_call waiter", unsafe { sys_send_empty(ENDPOINT) }, "ErrorIpcTypeMismatch");
    cycles
}

/// Times one call round trip as `time_call_round_trip` does, but against `call_server_thread` as the
/// first thread of a child process that shares dom0's image and holds the root endpoint: each direct
/// switch also loads the other process's cr3 (its own page table and PCID). The timed rounds follow
/// `CROSS_CALL_WARMUP` untimed ones, the first of which lets the child start. The child, waiting for
/// the next call, is killed afterwards, which returns its quota to dom0's process.
fn time_call_round_trip_cross_process() {
    let (image, pages) = image_range();
    fund("cross-process call server funding", 4 + 3 * pages);
    let sp = stack_top(&raw const CROSS_CALL_SERVER_STACK);
    check("new_process_with_endpoint (call server)", unsafe { sys_new_process_with_endpoint(image, pages, ENDPOINT, entry(call_server_thread), sp, false) });
    let call = |i: usize| {
        let reply = quiet_value("cross-process call_usize", unsafe { sys_call_usize(ENDPOINT, i) });
        if reply != i + 1 {
            log::error!("cross-process call_usize({}) replied {}", i, reply);
            unsafe { sys_debug_exit(1) };
        }
    };
    for i in 0..CROSS_CALL_WARMUP {
        call(i);
    }
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    for i in 0..IPC_ROUNDS as usize {
        call(i);
    }
    let cycles = (unsafe { core::arch::x86_64::_rdtsc() } - start) / IPC_ROUNDS;
    log::info!("call round trip cross process: {} TSC cycles (2 syscalls, 2 direct switches with cr3 loads) over {} rounds", cycles, IPC_ROUNDS);
    check("kill_process(0) (call server child)", unsafe { sys_kill_process(0) });
}

/// Times one IPC round trip (send_empty, then receive_empty, each a rendezvous with `pong_thread`
/// and a thread switch) while only the two threads are runnable on this CPU. Returns the TSC cycles of one round trip.
fn time_ipc_round_trip() -> u64 {
    let sp = (&raw const PONG_STACK) as usize + 64 * 1024 - 8;
    check("new_thread_with_endpoint (pong)", unsafe { sys_new_thread_with_endpoint(ENDPOINT, pong_thread as *const () as usize, sp, false) });
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    for _ in 0..IPC_ROUNDS {
        quiet("ping send_empty", unsafe { sys_send_empty(ENDPOINT) });
        quiet("ping receive_empty", unsafe { sys_receive_empty(ENDPOINT) });
    }
    let cycles = (unsafe { core::arch::x86_64::_rdtsc() } - start) / IPC_ROUNDS;
    log::info!("IPC round trip: {} TSC cycles (4 syscalls, 2 thread switches) over {} rounds", cycles, IPC_ROUNDS);
    cycles
}

/// A thread that only yields. It never touches its stack, so every timed thread shares one.
#[unsafe(naked)]
extern "C" fn yield_forever() -> ! {
    core::arch::naked_asm!("2:", "mov eax, {nr}", "syscall", "jmp 2b", nr = const NR_SCHEDULE);
}

/// Times `new_thread` over `TIMED_THREADS` creations and logs the best and the mean in TSC cycles.
fn time_new_thread() {
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(TIMED_THREADS) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(TIMED_THREADS) });
    let sp = (&raw const SPINNER_STACK) as usize + 64 * 1024 - 8;
    let (mut best, mut total) = (u64::MAX, 0);
    for _ in 0..TIMED_THREADS {
        let start = unsafe { core::arch::x86_64::_rdtsc() };
        let ret = unsafe { sys_new_thread(yield_forever as *const () as usize, sp, false) };
        let cycles = unsafe { core::arch::x86_64::_rdtsc() } - start;
        quiet("new_thread (timed)", ret);
        best = best.min(cycles);
        total += cycles;
    }
    log::info!("new_thread: best {} TSC cycles, mean {} over {} threads", best, total / TIMED_THREADS as u64, TIMED_THREADS);
}

/// Times a null syscall returning through `sysretq` and one forced through `iretq`, interleaved, and
/// logs the best round of each in TSC cycles per call.
fn time_syscall_returns() {
    let mut best = [u64::MAX; 2];
    for _ in 0..RETURN_ROUNDS {
        for (path, force_iret) in [false, true].into_iter().enumerate() {
            let start = unsafe { core::arch::x86_64::_rdtsc() };
            for _ in 0..RETURN_CALLS {
                unsafe { sys_debug_null(force_iret) };
            }
            let cycles = (unsafe { core::arch::x86_64::_rdtsc() } - start) / RETURN_CALLS;
            best[path] = best[path].min(cycles);
        }
    }
    log::info!("null syscall: {} TSC cycles returning through sysretq, {} through iretq", best[0], best[1]);
}

/// Times `MMAP_ROUNDS` rounds that map and touch `MMAP_PAGES` fresh 4K pages at `KILL_VA` and unmap
/// them, after one untimed round that builds the page tables, and logs the mean TSC cycles per page.
fn time_mmap_unmap() {
    // mmap_4k needs four 4K quota per page at hand and takes one per page, plus the page tables of
    // the first round, from the thread; unmap_4k refunds the pages to the thread, which stays below
    // THREAD_QUOTA_4K_REFUND_CAP (4096), so the quota funded once lasts every round.
    fund("mmap timer funding", 4 * MMAP_PAGES + 3);
    let mut total = 0;
    for round in 0..=MMAP_ROUNDS {
        let start = unsafe { core::arch::x86_64::_rdtsc() };
        map_and_touch("mmap_4k (timed)", MMAP_PAGES);
        quiet("unmap_4k (timed)", unsafe { sys_unmap_4k(KILL_VA, MMAP_PAGES) });
        if round > 0 {
            total += unsafe { core::arch::x86_64::_rdtsc() } - start;
        }
    }
    let cycles = total / (MMAP_ROUNDS * MMAP_PAGES as u64);
    log::info!("mmap+unmap 4K: {} TSC cycles per page over {} rounds", cycles, MMAP_ROUNDS);
}

/// Times mapping and touching `MMAP_ONLY_PAGES` fresh 4K pages without unmapping them, once with
/// `MMAP_PAGES` pages per mmap_4k and once with one page per call, and logs the mean TSC cycles per
/// page of each. The pages are unmapped afterwards, untimed.
fn time_mmap_only() {
    for (va, per_call) in [(MMAP_ONLY_VA[0], MMAP_PAGES), (MMAP_ONLY_VA[1], 1)] {
        // As in `time_mmap_unmap`: three extra quota per page of a call keep four at hand, plus one per
        // page and the page tables (an L1 per 512 pages, an L2, and slack), all moved to the thread
        // before the timed loop.
        fund("mmap-only timer funding", 3 * per_call + MMAP_ONLY_PAGES + MMAP_ONLY_PAGES / 512 + 3);
        let start = unsafe { core::arch::x86_64::_rdtsc() };
        for call in 0..MMAP_ONLY_PAGES / per_call {
            let base = va + call * per_call * 4096;
            quiet("mmap_4k (mmap-only)", unsafe { sys_mmap_4k(base, per_call) });
            for i in 0..per_call {
                let p = (base + i * 4096) as *mut u64;
                unsafe { p.write_volatile(PAGE_MAGIC ^ i as u64) };
                if unsafe { p.read_volatile() } != PAGE_MAGIC ^ i as u64 {
                    log::error!("mmap-only: page {} at {:#x} does not hold what was written", i, base);
                    unsafe { sys_debug_exit(1) };
                }
            }
        }
        let cycles = (unsafe { core::arch::x86_64::_rdtsc() } - start) / MMAP_ONLY_PAGES as u64;
        log::info!("mmap 4K: {} TSC cycles per page, {} pages per call, over {} pages", cycles, per_call, MMAP_ONLY_PAGES);
        quiet("unmap_4k (mmap-only)", unsafe { sys_unmap_4k(va, MMAP_ONLY_PAGES) });
    }
}

/// Client/server pairs of the parallel call timing: at most one per CPU. Each pair's client holds the pair's endpoint in
/// its own descriptor `PAIR_ENDPOINT` (`own_pair_endpoints`), so a build places up to `MAX_PAIRS` (one per CPU of
/// `NUM_CPUS` = 28). A build that runs `nvme_xproc`, whose clients take the benchmark's handoff endpoint from dom0 over
/// the pair's endpoint, keeps the earlier layout: dom0 holds pair k's endpoint in its descriptor `PAIR_ENDPOINT + k`,
/// which must stay below `MAX_NUM_ENDPOINT_DESCRIPTORS` (32), so at most `MAX_ENDPOINT_PAIRS` = 24 pairs. A build whose
/// only parallel timings are `nvme` and `nvme_xproc` uses the clients only as workers on their CPUs and makes no call
/// over the pair endpoints: it places up to `MAX_PAIRS`, creates no pair server at all, and client k >= 24 shares the
/// endpoint of pair k - 24, over which it only receives the `nvme_xproc` handoff endpoint (`nvme_workers_only`).
const MAX_PAIRS: usize = 28;
const MAX_ENDPOINT_PAIRS: usize = 24;

/// Whether this build's only parallel timings are `nvme` and `nvme_xproc`, whose workers need no pair server.
fn nvme_workers_only() -> bool {
    PARALLEL.split(',').all(|listed| matches!(listed.trim(), "nvme" | "nvme_xproc"))
}

/// Whether each pair's client creates the pair's endpoint itself, in its descriptor `PAIR_ENDPOINT`, and its server
/// holds it in descriptor 0; dom0, the client of pair 0, holds pair 0's in its descriptor `PAIR_ENDPOINT` too. Otherwise
/// (a build that runs `nvme_xproc`) dom0 creates every pair's endpoint and the client holds it in descriptor 0.
fn own_pair_endpoints() -> bool {
    !nvme_workers_only() && !runs_parallel("nvme_xproc")
}

/// The descriptor in which the client of a pair k >= 1 holds the pair's endpoint.
fn client_pair_endpoint() -> usize {
    if own_pair_endpoints() { PAIR_ENDPOINT } else { 0 }
}

/// The most pairs this build places: `MAX_PAIRS` when `nvme_workers_only` or `own_pair_endpoints`, else
/// `MAX_ENDPOINT_PAIRS`, and at most
/// `VERIFLAT_PARALLEL_PAIRS` when the build sets it (at least 1), so a run can place fewer workers than CPUs.
fn pair_limit() -> usize {
    let limit = if nvme_workers_only() || own_pair_endpoints() { MAX_PAIRS } else { MAX_ENDPOINT_PAIRS };
    let cap = ice_bench::env_num("VERIFLAT_PARALLEL_PAIRS", option_env!("VERIFLAT_PARALLEL_PAIRS"), limit as u64) as usize;
    limit.min(cap.max(1))
}
/// dom0's descriptor of pair 0's endpoint, and with `own_pair_endpoints` each client's of its pair's; otherwise dom0 holds
/// pair k's in `PAIR_ENDPOINT + k` and the pair's other threads hold it in descriptor 0.
const PAIR_ENDPOINT: usize = 8;
/// Untimed call round trips of each pair before its timed window in each phase.
const PAIR_WARMUP: usize = 2_000;
/// TSC cycles from a pair's release to the deadline that ends its timed window, about 45 ms at the
/// 2.2 GHz TSC of the test machine. A window of fixed length rather than of fixed round trips: the pairs
/// at once share one deadline, so they stop together and time side by side however late each started.
const PAIR_WINDOW: u64 = 100_000_000;
/// Timed round trips between two deadline checks, so reading the TSC adds little to a round trip.
const PAIR_BATCH: u64 = 64;
/// The least share, in hundredths, of the concurrent phase's span in which every pair must be timing.
const PAIR_MIN_OVERLAP: u64 = 50;
/// Rounds the concurrent phase's window leaves each pair room for even if the pairs took turns, so that
/// a round far slower than a call round trip still ends the window together with the others, up to a
/// window of `PAIR_MAX_WINDOW` cycles.
const PAIR_MIN_ROUNDS: u64 = 32;
const PAIR_MAX_WINDOW: u64 = 20 * PAIR_WINDOW;
/// The phases dom0 releases a pair's client into, in this order (dom0 may skip any of them): the call
/// timing alone and with all pairs at once, then in the cross-process mode the start of its child server
/// and the same two timing phases against it; the parallel mmap timing's map+unmap and mmap-only modes in
/// dom0, then the start of its mmap child, the same two modes in the child, and the child's mmap-only mode
/// within the per-CPU page cache; and stop.
const PHASE_ALONE: usize = 1;
const PHASE_CONCURRENT: usize = 2;
const PHASE_XPROC_SETUP: usize = 3;
const PHASE_XPROC_ALONE: usize = 4;
const PHASE_XPROC_CONCURRENT: usize = 5;
const PHASE_MMAP_ALONE: usize = 6;
const PHASE_MMAP_CONCURRENT: usize = 7;
const PHASE_MMAP_ONLY_ALONE: usize = 8;
const PHASE_MMAP_ONLY_CONCURRENT: usize = 9;
const PHASE_MMAP_XPROC_SETUP: usize = 10;
const PHASE_MMAP_XPROC_ALONE: usize = 11;
const PHASE_MMAP_XPROC_CONCURRENT: usize = 12;
const PHASE_MMAP_ONLY_XPROC_ALONE: usize = 13;
const PHASE_MMAP_ONLY_XPROC_CONCURRENT: usize = 14;
const PHASE_MMAP_CACHED_XPROC_ALONE: usize = 15;
const PHASE_MMAP_CACHED_XPROC_CONCURRENT: usize = 16;
const PHASE_STOP: usize = 17;
/// The parallel mmap_2m timing (`time_parallel_mmap_2m`): the start of its cross-process child, then per
/// variant of `MAP2M_VARIANTS`, in its order, four phases from `PHASE_MAP2M_FIRST`: alone and at once in
/// dom0, then alone and at once in the child.
const PHASE_MAP2M_XPROC_SETUP: usize = 18;
const PHASE_MAP2M_FIRST: usize = 19;
const PHASE_MAP2M_END: usize = PHASE_MAP2M_FIRST + 4 * MAP2M_VARIANTS.len();
/// The parallel NVMe benchmark's phases (`nvme::parallel`).
const PHASE_NVME_FIRST: usize = PHASE_MAP2M_END;
const PHASE_NVME_END: usize = PHASE_NVME_FIRST + nvme::parallel::PHASES;
/// The cross-process parallel NVMe benchmark's phases (`nvme::parallel_xproc`): worker k's setup, then the runs.
const PHASE_NVME_XPROC_SETUP: usize = PHASE_NVME_END;
const PHASE_NVME_XPROC_FIRST: usize = PHASE_NVME_XPROC_SETUP + 1;
const PHASE_NVME_XPROC_END: usize = PHASE_NVME_XPROC_FIRST + nvme::parallel_xproc::PHASES;
/// The parallel call timing with user work between kernel entries (`time_call_delays`): per delay of `CALL_DELAYS`, in
/// its order, two phases from `PHASE_DELAY_FIRST`: alone and at once.
const PHASE_DELAY_FIRST: usize = PHASE_NVME_XPROC_END;
const MAX_CALL_DELAYS: usize = 16;
const PHASE_DELAY_END: usize = PHASE_DELAY_FIRST + 2 * MAX_CALL_DELAYS;
/// The exit of the parallel mmap timing's cross-process children, and of the parallel mmap_2m timing's: each client
/// calls its child with the phase, and the child exits serving the call (`stop_mmap_children`).
const PHASE_MMAP_XPROC_EXIT: usize = PHASE_DELAY_END;
const PHASE_MAP2M_XPROC_EXIT: usize = PHASE_DELAY_END + 1;
/// `VERIFLAT_CALL_DELAYS` of the dom0 build, the delays of `time_call_delays` in TSC cycles, comma-separated; by default
/// the delays of sel4bench's `smp` benchmark (0, 500, 4000, 32000) filled in to powers of two from 500 on.
const CALL_DELAYS: &str = match option_env!("VERIFLAT_CALL_DELAYS") {
    Some(delays) => delays,
    None => "0,500,1000,2000,4000,8000,16000,32000",
};
/// The descriptor where each client of the cross-process mode, dom0 as client 0 included, creates the
/// endpoint of its child server, which holds it in descriptor 0. The pair's endpoint cannot serve: the
/// same-process server stays blocked in receive_call on it.
const XPROC_ENDPOINT: usize = 1;
/// The same for the child of the parallel mmap timing's cross-process modes: a descriptor no earlier
/// child used, since a killed child's endpoint stays in its client's descriptor.
const MMAP_XPROC_ENDPOINT: usize = 5;
/// The same for the child of the parallel mmap_2m timing.
const MAP2M_XPROC_ENDPOINT: usize = 6;
/// The parallel timings this build runs, from the build environment: a comma-separated list of `call`,
/// `mmap`, `mmap2m`, `unmapn`, `mmap1g`, `nvme`, `nvme_xproc`, and `calldelay` (`VERIFLAT_PARALLEL=call,mmap`); `call` when
/// unset. `calldelay` (`time_call_delays`) gives the pairs its own servers, so a build runs it without `call`.
/// `unmapcpus` instead runs only the timing of src/unmap_cpus.rs, first, and exits.
const PARALLEL: &str = match option_env!("VERIFLAT_PARALLEL") {
    Some(modes) => modes,
    None => "call",
};

/// Whether `PARALLEL` lists the parallel timing `name`.
fn runs_parallel(name: &str) -> bool {
    PARALLEL.split(',').any(|listed| listed.trim() == name)
}

/// Without feature `payload-path` the build has only the zero-copy `ice_chan` and no hand-off timings: a build that
/// asks for a copy or map data path, a payload touch, the map path's IOMMU setting, a jumbo frame or one of the
/// payload-path timings fails here instead of silently running zero copy.
#[cfg(not(feature = "payload-path"))]
mod payload_gate {
    /// Whether the comma-separated `list` has an item (spaces trimmed) that is not empty and not `allowed`.
    const fn has_other(list: &str, allowed: &[&str]) -> bool {
        let b = list.as_bytes();
        let mut i = 0;
        while i <= b.len() {
            let mut j = i;
            while j < b.len() && b[j] != b',' {
                j += 1;
            }
            let (mut s, mut e) = (i, j);
            while s < e && b[s] == b' ' {
                s += 1;
            }
            while e > s && b[e - 1] == b' ' {
                e -= 1;
            }
            if e > s && !is_one_of(b, s, e, allowed) {
                return true;
            }
            i = j + 1;
        }
        false
    }

    /// Whether `b[s..e]` is one of `words`.
    const fn is_one_of(b: &[u8], s: usize, e: usize, words: &[&str]) -> bool {
        let mut w = 0;
        while w < words.len() {
            let x = words[w].as_bytes();
            if x.len() == e - s {
                let mut k = 0;
                while k < x.len() && x[k] == b[s + k] {
                    k += 1;
                }
                if k == x.len() {
                    return true;
                }
            }
            w += 1;
        }
        false
    }

    /// Whether the comma-separated `list` names one of `words`.
    const fn lists_any(list: &str, words: &[&str]) -> bool {
        let mut w = 0;
        while w < words.len() {
            if names(list, words[w]) {
                return true;
            }
            w += 1;
        }
        false
    }

    /// Whether the comma-separated `list` has the item `word`.
    const fn names(list: &str, word: &str) -> bool {
        let b = list.as_bytes();
        let mut i = 0;
        while i <= b.len() {
            let mut j = i;
            while j < b.len() && b[j] != b',' {
                j += 1;
            }
            let (mut s, mut e) = (i, j);
            while s < e && b[s] == b' ' {
                s += 1;
            }
            while e > s && b[e - 1] == b' ' {
                e -= 1;
            }
            if is_one_of(b, s, e, &[word]) {
                return true;
            }
            i = j + 1;
        }
        false
    }

    /// A decimal number, or 0 when `s` is not one (the run then reports it).
    const fn decimal(s: &str) -> u64 {
        let b = s.as_bytes();
        let (mut i, mut v) = (0, 0u64);
        while i < b.len() {
            if !b[i].is_ascii_digit() || v > u64::MAX / 100 {
                return 0;
            }
            v = v * 10 + (b[i] - b'0') as u64;
            i += 1;
        }
        v
    }

    const fn opt(v: Option<&'static str>) -> &'static str {
        match v {
            Some(s) => s,
            None => "",
        }
    }

    const _: () = assert!(
        !has_other(opt(option_env!("VERIFLAT_ICE_PATH")), &["zero"]),
        "VERIFLAT_ICE_PATH copy or map needs feature dom0-bench/payload-path"
    );
    const _: () = assert!(
        !has_other(opt(option_env!("VERIFLAT_ICE_TOUCH")), &["off"]),
        "VERIFLAT_ICE_TOUCH read or write needs feature dom0-bench/payload-path"
    );
    const _: () = assert!(
        option_env!("VERIFLAT_ICE_MAP_IOMMU").is_none(),
        "VERIFLAT_ICE_MAP_IOMMU (map path) needs feature dom0-bench/payload-path"
    );
    const _: () = assert!(
        decimal(opt(option_env!("VERIFLAT_ICE_FRAME"))) <= 1518,
        "VERIFLAT_ICE_FRAME above 1518 (jumbo frames) needs feature dom0-bench/payload-path"
    );
    const _: () = assert!(
        !lists_any(super::PARALLEL, &["iommu", "handoff", "flushcpus"]),
        "VERIFLAT_PARALLEL iommu, handoff and flushcpus need feature dom0-bench/payload-path"
    );
}

/// One client/server pair of the parallel call timing, alone on its cache lines, so the pairs share
/// nothing but the kernel.
#[repr(C, align(64))]
struct Pair {
    /// One plus the CPU the client, and the server of the current mode, first ran on; 0 until it ran.
    client_cpu: AtomicUsize,
    server_cpu: AtomicUsize,
    /// Set once the client's server of the current mode blocks in receive_call.
    ready: AtomicBool,
    /// The phase dom0 released the client into, and the last phase the pair finished.
    go: AtomicUsize,
    done: AtomicUsize,
    /// The TSC that ends the timed window of the phase dom0 released the client into, published
    /// before the release.
    deadline: AtomicU64,
    /// The TSC before the first and after the last timed round trip of the last finished phase, its
    /// timed round trips, and the TSC cycles per round trip.
    begin: AtomicU64,
    end: AtomicU64,
    rounds: AtomicU64,
    cycles: AtomicU64,
    /// The TSC cycles per round of the last finished phase including the untimed work between rounds,
    /// when a timing records it (the parallel mmap_2m timing); 0 otherwise.
    span: AtomicU64,
    /// The parts of `cycles` spent in the syscalls and in the touch, when a timing records them (the map+unmap
    /// and mmap-only modes of the parallel mmap_2m timing); 0 otherwise.
    syscall: AtomicU64,
    touch: AtomicU64,
}

impl Pair {
    const fn new() -> Self {
        Pair {
            client_cpu: AtomicUsize::new(0), server_cpu: AtomicUsize::new(0), ready: AtomicBool::new(false), go: AtomicUsize::new(0),
            done: AtomicUsize::new(0), deadline: AtomicU64::new(0), begin: AtomicU64::new(0), end: AtomicU64::new(0),
            rounds: AtomicU64::new(0), cycles: AtomicU64::new(0), span: AtomicU64::new(0), syscall: AtomicU64::new(0),
            touch: AtomicU64::new(0),
        }
    }
}

static PAIRS: [Pair; MAX_PAIRS] = [const { Pair::new() }; MAX_PAIRS];
/// The pair whose threads dom0 is creating: each new thread of a pair reads it once it runs.
static NEXT_PAIR: AtomicUsize = AtomicUsize::new(0);
static mut PAIR_CLIENT_STACKS: [[u8; 16 * 1024]; MAX_PAIRS] = [[0; 16 * 1024]; MAX_PAIRS];
static mut PAIR_SERVER_STACKS: [[u8; 16 * 1024]; MAX_PAIRS] = [[0; 16 * 1024]; MAX_PAIRS];
/// Stacks of the cross-process mode's child servers, in dom0's image that every child shares.
static mut PAIR_CHILD_STACKS: [[u8; 16 * 1024]; MAX_PAIRS] = [[0; 16 * 1024]; MAX_PAIRS];

/// A fraction in hundredths, displayed with two decimals.
struct Hundredths(u64);

impl core::fmt::Display for Hundredths {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        write!(f, "{}.{:02}", self.0 / 100, self.0 % 100)
    }
}

/// `num / den` in hundredths, rounded.
fn hundredths(num: u64, den: u64) -> u64 {
    (200 * num + den) / (2 * den)
}

/// Server of a parallel call pair, holding the pair's endpoint in descriptor 0: a thread of dom0, or in
/// the cross-process mode the first thread of a child process that shares dom0's image. Records its CPU
/// at the first call and replies each value plus one, forever.
extern "C" fn pair_server() -> ! {
    let pair = &PAIRS[NEXT_PAIR.load(Ordering::SeqCst)];
    let mut value = quiet_value("pair server receive_call", unsafe { sys_receive_call(0) });
    pair.server_cpu.store(current_cpu() + 1, Ordering::SeqCst);
    loop {
        value = quiet_value("pair server reply_and_receive_usize", unsafe { sys_reply_and_receive_usize(0, value + 1) });
    }
}

/// The 4K quota a client of the cross-process mode needs at hand in its thread: one for its child's
/// endpoint and `4 + 3 * pages` for the child, which shares dom0's image of `pages` pages.
fn pair_child_quota() -> usize {
    1 + 4 + 3 * image_range().1
}

/// Per pair, the 4K quota its client last took for its child from dom0's process and from the container;
/// the latter is `usize::MAX` when the container could not cover the rest and the client started no child.
static PAIR_CHILD_FUNDING: [[AtomicUsize; 2]; MAX_PAIRS] = [const { [const { AtomicUsize::new(0) }; 2] }; MAX_PAIRS];

/// Starts a child of pair `k` from the pair's client on CPU `k`: tops up the client's thread to
/// `pair_child_quota()` (`top_up_thread_4k`) and records where the quota came from in
/// `PAIR_CHILD_FUNDING`; then, unless the container could not cover it, a fresh endpoint in the client's
/// descriptor `endpoint`, and a child process holding it in descriptor 0, whose first thread, `server`
/// queued on the creator's shard, runs until it blocks.
fn start_pair_child(k: usize, endpoint: usize, server: extern "C" fn() -> !) {
    let funding = &PAIR_CHILD_FUNDING[k];
    let Some((from_process, from_container)) = top_up_thread_4k(pair_child_quota()) else {
        funding[1].store(usize::MAX, Ordering::SeqCst);
        return;
    };
    funding[0].store(from_process, Ordering::SeqCst);
    funding[1].store(from_container, Ordering::SeqCst);
    quiet("pair child new_endpoint", unsafe { sys_new_endpoint(endpoint) });
    let (image, pages) = image_range();
    let sp = stack_top(unsafe { &raw const PAIR_CHILD_STACKS[k] });
    quiet("pair child new_process_with_endpoint", unsafe { sys_new_process_with_endpoint(image, pages, endpoint, entry(server), sp, false) });
    // The child's first thread, the only other thread of this CPU's shard, runs until it blocks.
    unsafe { sys_schedule() };
}

/// Client of parallel call pair k >= 1, holding the pair's endpoint in descriptor 0. Once CPU k pulled
/// it, it records that CPU, creates its server there, and lets the server block in receive_call; then
/// it serves each phase dom0 releases it into, spinning in between: it times the pair in the call
/// phases, starts its child server and times the pair against it in the cross-process ones, runs the
/// parallel mmap timing's worker k in dom0's mmap phases, and starts its mmap child and has it run
/// worker k in the cross-process mmap phases. dom0 skips the phases of the timings it does not run and
/// the cross-process ones of the pairs its quota does not cover. At the stop it yields until its CPU
/// goes Off. In a build that runs `nvme_xproc` it first takes the benchmark's handoff endpoint from dom0
/// over the pair's endpoint, still on CPU 0 (`nvme::parallel_xproc`).
extern "C" fn pair_client() -> ! {
    let k = NEXT_PAIR.load(Ordering::SeqCst);
    let pair = &PAIRS[k];
    if nvme::parallel_xproc::handoff() {
        // Still on CPU 0, before the pair's server waits on the pair's endpoint: dom0 sends the handoff endpoint over it.
        quiet("pair client receive_endpoint (nvme_xproc handoff)", unsafe {
            sys_receive_endpoint(0, nvme::parallel_xproc::HANDOFF_ENDPOINT)
        });
    }
    pair.client_cpu.store(current_cpu() + 1, Ordering::SeqCst);
    if own_pair_endpoints() {
        // The pair's endpoint and the server holding it in descriptor 0.
        fund("pair client funding", 2);
        quiet("pair client new_endpoint (pair)", unsafe { sys_new_endpoint(PAIR_ENDPOINT) });
        let sp = stack_top(unsafe { &raw const PAIR_SERVER_STACKS[k] });
        quiet("pair client new_thread_with_endpoint (server)", unsafe {
            sys_new_thread_with_endpoint(PAIR_ENDPOINT, entry(pair_server_entry()), sp, false)
        });
        // The server, the only other thread of this CPU's shard, runs until it blocks.
        unsafe { sys_schedule() };
    } else if k < MAX_ENDPOINT_PAIRS && !nvme_workers_only() {
        fund("pair client funding", 1);
        let sp = stack_top(unsafe { &raw const PAIR_SERVER_STACKS[k] });
        quiet("pair client new_thread_with_endpoint (server)", unsafe { sys_new_thread_with_endpoint(0, entry(pair_server_entry()), sp, false) });
        // The server, the only other thread of this CPU's shard, runs until it blocks.
        unsafe { sys_schedule() };
    }
    pair.ready.store(true, Ordering::SeqCst);
    // dom0 releases the next phase only once this client finished the last one, so none is missed.
    let mut last = 0;
    loop {
        let phase = loop {
            let go = pair.go.load(Ordering::SeqCst);
            if go != last {
                break go;
            }
            core::hint::spin_loop();
        };
        last = phase;
        match phase {
            PHASE_ALONE | PHASE_CONCURRENT => time_pair(k, client_pair_endpoint(), phase),
            PHASE_XPROC_SETUP => {
                start_pair_child(k, XPROC_ENDPOINT, pair_server);
                pair.ready.store(true, Ordering::SeqCst);
            }
            PHASE_XPROC_ALONE | PHASE_XPROC_CONCURRENT => time_pair(k, XPROC_ENDPOINT, phase),
            PHASE_MMAP_ALONE | PHASE_MMAP_CONCURRENT | PHASE_MMAP_ONLY_ALONE | PHASE_MMAP_ONLY_CONCURRENT => time_mmap(k, phase),
            PHASE_MMAP_XPROC_SETUP => {
                start_pair_child(k, MMAP_XPROC_ENDPOINT, mmap_server);
                pair.ready.store(true, Ordering::SeqCst);
            }
            PHASE_MMAP_XPROC_ALONE..=PHASE_MMAP_CACHED_XPROC_CONCURRENT => call_mmap_child(phase),
            PHASE_MAP2M_XPROC_SETUP => {
                start_pair_child(k, MAP2M_XPROC_ENDPOINT, mmap_server);
                pair.ready.store(true, Ordering::SeqCst);
            }
            PHASE_MMAP_XPROC_EXIT | PHASE_MAP2M_XPROC_EXIT => {
                stop_mmap_child(phase);
                pair.ready.store(true, Ordering::SeqCst);
            }
            PHASE_MAP2M_FIRST..PHASE_MAP2M_END if map2m_phase_in_child(phase) => call_mmap_child(phase),
            PHASE_MAP2M_FIRST..PHASE_MAP2M_END => time_map2m(k, phase),
            PHASE_NVME_FIRST..PHASE_NVME_END => nvme::parallel::worker(k, phase),
            PHASE_NVME_XPROC_SETUP => {
                nvme::parallel_xproc::worker_setup(k);
                pair.ready.store(true, Ordering::SeqCst);
            }
            PHASE_NVME_XPROC_FIRST..PHASE_NVME_XPROC_END => nvme::parallel_xproc::worker(k, phase),
            PHASE_DELAY_FIRST..PHASE_DELAY_END => time_delay_pair(k, client_pair_endpoint(), phase),
            PHASE_STOP => break,
            _ => {
                log::error!("pair {}: released into unknown phase {}", k, phase);
                unsafe { sys_debug_exit(1) };
            }
        }
    }
    // dom0 asked this CPU to go Off: the schedule check of a yield takes it Off and requeues this thread
    // on its shard.
    loop {
        unsafe { sys_schedule() };
    }
}

/// Times call round trips of pair `k` on `endpoint` after `PAIR_WARMUP` untimed ones, in batches of
/// `PAIR_BATCH` until the TSC reaches the pair's deadline (at least one batch), checks each reply and
/// that the pair is still on CPU `k`, and records the result of `phase`.
fn time_pair(k: usize, endpoint: usize, phase: usize) {
    let pair = &PAIRS[k];
    let deadline = pair.deadline.load(Ordering::SeqCst);
    let call = |i: usize| {
        let reply = quiet_value("pair call_usize", unsafe { sys_call_usize(endpoint, i) });
        if reply != i + 1 {
            log::error!("pair {}: call_usize({}) replied {}", k, i, reply);
            unsafe { sys_debug_exit(1) };
        }
    };
    for i in 0..PAIR_WARMUP {
        call(i);
    }
    let begin = unsafe { core::arch::x86_64::_rdtsc() };
    let mut rounds = 0;
    let end = loop {
        for i in 0..PAIR_BATCH as usize {
            call(i);
        }
        rounds += PAIR_BATCH;
        let now = unsafe { core::arch::x86_64::_rdtsc() };
        if now >= deadline {
            break now;
        }
    };
    if current_cpu() != k {
        log::error!("pair {} moved to CPU {}", k, current_cpu());
        unsafe { sys_debug_exit(1) };
    }
    pair.begin.store(begin, Ordering::SeqCst);
    pair.end.store(end, Ordering::SeqCst);
    pair.rounds.store(rounds, Ordering::SeqCst);
    pair.cycles.store((end - begin) / rounds, Ordering::SeqCst);
    pair.done.store(phase, Ordering::SeqCst);
}

/// The user work, in TSC cycles, that client and server of every pair do before each of their kernel entries in the
/// phases of `time_call_delays`; set by dom0 while no pair runs, read-only while they run, alone on its cache line.
#[repr(C, align(64))]
struct CallDelay(AtomicU64);
static CALL_DELAY: CallDelay = CallDelay(AtomicU64::new(0));

/// Spins on the TSC until `cycles` TSC cycles have passed: no syscall, no memory access. As sel4bench `smp`'s
/// `ipc_normal_delay`, which reads the cycle counter until it advanced by the delay.
#[inline(always)]
fn spin_tsc(cycles: u64) {
    if cycles != 0 {
        let start = unsafe { core::arch::x86_64::_rdtsc() };
        while unsafe { core::arch::x86_64::_rdtsc() }.wrapping_sub(start) < cycles {}
    }
}

/// The server entry of the parallel call pairs: `pair_delay_server` in a build that runs `calldelay`.
fn pair_server_entry() -> extern "C" fn() -> ! {
    if runs_parallel("calldelay") { pair_delay_server } else { pair_server }
}

/// `pair_server` with `CALL_DELAY` cycles of user work between receiving a call and replying, as sel4bench `smp`'s pong
/// spins between its `seL4_ReplyRecv`s.
extern "C" fn pair_delay_server() -> ! {
    let pair = &PAIRS[NEXT_PAIR.load(Ordering::SeqCst)];
    let mut value = quiet_value("pair server receive_call", unsafe { sys_receive_call(0) });
    pair.server_cpu.store(current_cpu() + 1, Ordering::SeqCst);
    loop {
        spin_tsc(CALL_DELAY.0.load(Ordering::Relaxed));
        value = quiet_value("pair server reply_and_receive_usize", unsafe { sys_reply_and_receive_usize(0, value + 1) });
    }
}

/// `time_pair` with `CALL_DELAY` cycles of user work before each call, as sel4bench `smp`'s ping spins before each
/// `seL4_Call`; the cycles per round include the client's and the server's delay.
fn time_delay_pair(k: usize, endpoint: usize, phase: usize) {
    let pair = &PAIRS[k];
    let deadline = pair.deadline.load(Ordering::SeqCst);
    let delay = CALL_DELAY.0.load(Ordering::Relaxed);
    let call = |i: usize| {
        spin_tsc(delay);
        let reply = quiet_value("pair call_usize", unsafe { sys_call_usize(endpoint, i) });
        if reply != i + 1 {
            log::error!("pair {}: call_usize({}) replied {}", k, i, reply);
            unsafe { sys_debug_exit(1) };
        }
    };
    // `PAIR_WARMUP` rounds, fewer with a long delay so that the warm-up stays below about 10M TSC cycles of the window.
    for i in 0..PAIR_WARMUP.min(4_000_000 / delay.max(1) as usize + 16) {
        call(i);
    }
    let begin = unsafe { core::arch::x86_64::_rdtsc() };
    let mut rounds = 0;
    let end = loop {
        for i in 0..PAIR_BATCH as usize {
            call(i);
        }
        rounds += PAIR_BATCH;
        let now = unsafe { core::arch::x86_64::_rdtsc() };
        if now >= deadline {
            break now;
        }
    };
    if current_cpu() != k {
        log::error!("pair {} moved to CPU {}", k, current_cpu());
        unsafe { sys_debug_exit(1) };
    }
    pair.begin.store(begin, Ordering::SeqCst);
    pair.end.store(end, Ordering::SeqCst);
    pair.rounds.store(rounds, Ordering::SeqCst);
    pair.cycles.store((end - begin) / rounds, Ordering::SeqCst);
    pair.done.store(phase, Ordering::SeqCst);
}

/// `v` in decimal, written at the end of `out`.
fn decimal(mut v: u64, out: &mut [u8; 20]) -> &str {
    let mut i = out.len();
    loop {
        i -= 1;
        out[i] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    core::str::from_utf8(&out[i..]).unwrap()
}

/// `VERIFLAT_PARALLEL=calldelay`: the parallel call timing (`time_pairs`, same pairs, alone and at once) once per delay
/// D of `CALL_DELAYS`, in its order, with D TSC cycles of user work before each call of the client and before each
/// reply of the server (`time_delay_pair`, `pair_delay_server`), the shape of sel4bench's `smp` benchmark. Logs the
/// lines of `time_pairs` with prefix `parallel_call_d<D>`, then `parallel_call_d<D> throughput delay=D n=.. round_trips=R
/// span=S rate_sum_per_gcycle=X span_rate_per_gcycle=Y`: R round trips of all pairs at once, S the TSC cycles from the
/// first pair's start to the last one's end, X the sum over the pairs of each pair's round trips per 10^9 TSC cycles of
/// its own window, Y = R per 10^9 cycles of S; then the same two per second when the TSC rate is known.
fn time_call_delays(n: usize) {
    let (mut buf, mut digits) = (Prefix::new(), [0; 20]);
    for (i, item) in CALL_DELAYS.split(',').enumerate() {
        let Ok(delay) = item.trim().parse::<u64>() else {
            log::error!("VERIFLAT_CALL_DELAYS: {:?} is not a decimal number", item);
            unsafe { sys_debug_exit(1) }
        };
        if i >= MAX_CALL_DELAYS {
            log::error!("VERIFLAT_CALL_DELAYS: more than {} delays", MAX_CALL_DELAYS);
            unsafe { sys_debug_exit(1) };
        }
        CALL_DELAY.0.store(delay, Ordering::SeqCst);
        let prefix = buf.with("parallel_call_d", decimal(delay, &mut digits));
        let phases = [PHASE_DELAY_FIRST + 2 * i, PHASE_DELAY_FIRST + 2 * i + 1];
        time_pairs(n, phases, prefix, true, &|phase| time_delay_pair(0, PAIR_ENDPOINT, phase));
        let (mut total, mut min_begin, mut max_end, mut rate_sum) = (0u64, u64::MAX, 0u64, 0u128);
        for pair in &PAIRS[..n] {
            let (begin, end, rounds) = (pair.begin.load(Ordering::SeqCst), pair.end.load(Ordering::SeqCst), pair.rounds.load(Ordering::SeqCst));
            (total, min_begin, max_end) = (total + rounds, min_begin.min(begin), max_end.max(end));
            rate_sum += rounds as u128 * 1_000_000_000 / (end - begin).max(1) as u128;
        }
        let span = (max_end - min_begin).max(1);
        let span_rate = total as u128 * 1_000_000_000 / span as u128;
        log::info!(
            "{} throughput delay={} n={} round_trips={} span={} rate_sum_per_gcycle={} span_rate_per_gcycle={}",
            prefix, delay, n, total, span, rate_sum, span_rate
        );
        if let Some((hz, source)) = nvme::time::tsc_rate() {
            log::info!(
                "{} per second delay={} n={} rate_sum={} span_rate={} (TSC {} Hz from {})",
                prefix, delay, n, rate_sum * hz as u128 / 1_000_000_000, span_rate * hz as u128 / 1_000_000_000, hz, source
            );
        }
    }
}

/// Times call round trips of one client/server pair per CPU in two modes (`time_pairs`): first with each
/// server a thread of dom0, then, in the cross-process mode, with each server the first thread of a child
/// process that shares dom0's image, so every round trip also loads both cr3s. Pair 0 is dom0 itself with
/// its server on CPU 0. The client of pair k comes to CPU k when dom0 brings that CPU online, which pulls
/// the only queued thread, and creates its server, and later its child, there; each round trip is a
/// direct switch between the pair's threads, so no pair leaves its CPU. The cross-process mode times as
/// many pairs as dom0's container quota funds children for. Afterwards the children are killed. Then,
/// when this build runs them (`PARALLEL`), the parallel mmap and mmap_2m timings (`time_parallel_mmap`,
/// `time_parallel_mmap_2m`) use the same clients as their workers; without `call` in `PARALLEL` the call timing is skipped and the pairs only
/// place the workers. Finally every CPU but 0 is Off again.
fn time_parallel_call() {
    // Every CPU but 0 is Off, so an offline request fails without effect until the first missing CPU.
    let mut n = 1;
    while n < pair_limit() {
        let ret = unsafe { sys_cpu_offline_request(n) };
        if error_name(ret) == "InvalidArgument" {
            break;
        }
        expect_quiet("cpu_offline_request to count the CPUs", ret, "ErrorCpuAlreadyOff");
        n += 1;
    }
    // The cross-process NVMe benchmark's handoff endpoint, which each client takes from dom0 before its server exists.
    let handoff = runs_parallel("nvme_xproc") && nvme::parallel_xproc::prepare_handoff();
    // The endpoints (with `own_pair_endpoints` only pair 0's), the n - 1 clients, and server 0; each client funds its
    // own server (and its endpoint).
    let own = own_pair_endpoints();
    fund("parallel call funding", if own { n + 1 } else { 2 * n });
    for k in 0..if own { 1 } else { n.min(MAX_ENDPOINT_PAIRS) } {
        quiet("new_endpoint (pair)", unsafe { sys_new_endpoint(PAIR_ENDPOINT + k) });
    }
    NEXT_PAIR.store(0, Ordering::SeqCst);
    if !nvme_workers_only() {
        let sp = stack_top(unsafe { &raw const PAIR_SERVER_STACKS[0] });
        quiet("new_thread_with_endpoint (pair server 0)", unsafe { sys_new_thread_with_endpoint(PAIR_ENDPOINT, entry(pair_server_entry()), sp, false) });
        // Server 0 runs until it blocks, which empties CPU 0's shard: a CPU coming online pulls the head
        // of the lowest-numbered other nonempty shard, which must be the next client.
        unsafe { sys_schedule() };
    }
    for k in 1..n {
        let pair = &PAIRS[k];
        NEXT_PAIR.store(k, Ordering::SeqCst);
        let sp = stack_top(unsafe { &raw const PAIR_CLIENT_STACKS[k] });
        quiet("new_thread_with_endpoint (pair client)", unsafe {
            // With `own_pair_endpoints` the client holds pair 0's endpoint in descriptor 0 and never uses it.
            sys_new_thread_with_endpoint(if own { PAIR_ENDPOINT } else { PAIR_ENDPOINT + k % MAX_ENDPOINT_PAIRS }, entry(pair_client), sp, false)
        });
        if handoff {
            // The client runs until it blocks for the handoff endpoint; sending it queues the client on CPU 0 again,
            // the only thread there besides this one, for CPU k to pull.
            unsafe { sys_schedule() };
            quiet("send_endpoint (nvme_xproc handoff)", unsafe { sys_send_endpoint(PAIR_ENDPOINT + k % MAX_ENDPOINT_PAIRS, nvme::parallel_xproc::HANDOFF_ENDPOINT) });
        }
        quiet("cpu_online (pair client)", unsafe { sys_cpu_online(k) });
        wait_for("a pair client", || pair.client_cpu.load(Ordering::SeqCst) != 0);
        let cpu = pair.client_cpu.load(Ordering::SeqCst) - 1;
        if cpu != k {
            log::error!("the client of pair {} ran on CPU {}", k, cpu);
            unsafe { sys_debug_exit(1) };
        }
        wait_for("a pair server to block", || pair.ready.load(Ordering::SeqCst));
    }
    if runs_parallel("call") {
        time_pairs(n, [PHASE_ALONE, PHASE_CONCURRENT], "parallel_call", true, &|phase| time_pair(0, PAIR_ENDPOINT, phase));
        let m = start_pair_children(n, XPROC_ENDPOINT, pair_server, PHASE_XPROC_SETUP, "parallel_call_xproc");
        time_pairs(m, [PHASE_XPROC_ALONE, PHASE_XPROC_CONCURRENT], "parallel_call_xproc", true, &|phase| time_pair(0, XPROC_ENDPOINT, phase));
        kill_pair_children(m);
    }
    if runs_parallel("calldelay") {
        time_call_delays(n);
    }
    if runs_parallel("mmap") {
        time_parallel_mmap(n);
    }
    if runs_parallel("mmap2m") {
        time_parallel_mmap_2m(n);
    }
    if runs_parallel("unmapn") {
        time_unmapn();
    }
    if runs_parallel("mmap1g") {
        time_mmap_1g();
    }
    if runs_parallel("nvme") {
        nvme::parallel::run(n);
    }
    if runs_parallel("nvme_xproc") {
        nvme::parallel_xproc::run(n);
    }

    // The clients take their CPUs Off, so the timings after this one run on CPU 0 alone.
    for k in 1..n {
        quiet("cpu_offline_request (pair client)", unsafe { sys_cpu_offline_request(k) });
        PAIRS[k].go.store(PHASE_STOP, Ordering::SeqCst);
    }
    for k in 1..n {
        let start = unsafe { core::arch::x86_64::_rdtsc() };
        loop {
            let ret = unsafe { sys_cpu_offline_request(k) };
            if error_name(ret) == "ErrorCpuAlreadyOff" {
                break;
            }
            if ret < 0 || unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
                expect_error("cpu_offline_request until a pair CPU is Off", ret, "ErrorCpuAlreadyOff");
            }
            core::hint::spin_loop();
        }
    }
}

/// Times the first `n` pairs in one mode, dom0 doing pair 0's share of a phase with `run0`: each pair
/// alone in the first of `phases` while the other clients spin, then all pairs at once in the second,
/// and logs with `prefix` per CPU the TSC cycles per round (a call round trip, or a round of the
/// parallel mmap timing) of both phases and their ratio, then a summary. Each pair alone times a window
/// of `PAIR_WINDOW` cycles from its release; the pairs at once share one deadline, at least as far.
/// Fails unless every server (or mmap worker) ran on its pair's CPU and, when `overlap_fatal`, every
/// pair was timing in at least `PAIR_MIN_OVERLAP` hundredths of the concurrent phase's span; otherwise a
/// shorter overlap is only logged as an error.
fn time_pairs(n: usize, [alone_phase, concurrent_phase]: [usize; 2], prefix: &str, overlap_fatal: bool, run0: &dyn Fn(usize)) {
    let (mut alone, mut alone_rounds, mut alone_span) = ([0; MAX_PAIRS], [0; MAX_PAIRS], [0; MAX_PAIRS]);
    let mut alone_parts = [[0; 2]; MAX_PAIRS];
    for k in 0..n {
        let pair = &PAIRS[k];
        pair.span.store(0, Ordering::SeqCst);
        pair.syscall.store(0, Ordering::SeqCst);
        pair.touch.store(0, Ordering::SeqCst);
        pair.deadline.store(unsafe { core::arch::x86_64::_rdtsc() } + PAIR_WINDOW, Ordering::SeqCst);
        if k == 0 {
            run0(alone_phase);
        } else {
            pair.go.store(alone_phase, Ordering::SeqCst);
            wait_for("a pair alone", || pair.done.load(Ordering::SeqCst) == alone_phase);
        }
        (alone[k], alone_rounds[k]) = (pair.cycles.load(Ordering::SeqCst), pair.rounds.load(Ordering::SeqCst));
        alone_span[k] = alone[k].max(pair.span.load(Ordering::SeqCst));
        alone_parts[k] = [pair.syscall.load(Ordering::SeqCst), pair.touch.load(Ordering::SeqCst)];
        let server_cpu = pair.server_cpu.load(Ordering::SeqCst);
        if server_cpu != k + 1 {
            log::error!("{}: the server of pair {} ran on CPU {}", prefix, k, server_cpu as isize - 1);
            unsafe { sys_debug_exit(1) };
        }
    }
    // One deadline for all pairs, published before any release: `PAIR_WINDOW` away, or further (up to
    // `PAIR_MAX_WINDOW`) when needed for `PAIR_MIN_ROUNDS` rounds of each pair even if the pairs took
    // turns at their alone pace (with the untimed work between rounds, when the timing records it).
    let window = (PAIR_MIN_ROUNDS * n as u64 * alone_span[..n].iter().max().unwrap()).clamp(PAIR_WINDOW, PAIR_MAX_WINDOW);
    let deadline = unsafe { core::arch::x86_64::_rdtsc() } + window;
    for pair in &PAIRS[..n] {
        pair.deadline.store(deadline, Ordering::SeqCst);
    }
    for pair in &PAIRS[1..n] {
        pair.go.store(concurrent_phase, Ordering::SeqCst);
    }
    run0(concurrent_phase);
    for pair in &PAIRS[1..n] {
        wait_for("the pairs at once", || pair.done.load(Ordering::SeqCst) == concurrent_phase);
    }

    let mut ratios = [0; MAX_PAIRS];
    let (mut min_begin, mut max_begin, mut min_end, mut max_end) = (u64::MAX, 0, u64::MAX, 0);
    let (mut min_conc_rounds, mut max_conc_rounds) = (u64::MAX, 0);
    for k in 0..n {
        let pair = &PAIRS[k];
        let (begin, end, conc) = (pair.begin.load(Ordering::SeqCst), pair.end.load(Ordering::SeqCst), pair.cycles.load(Ordering::SeqCst));
        (min_begin, max_begin, min_end, max_end) = (min_begin.min(begin), max_begin.max(begin), min_end.min(end), max_end.max(end));
        let rounds = pair.rounds.load(Ordering::SeqCst);
        (min_conc_rounds, max_conc_rounds) = (min_conc_rounds.min(rounds), max_conc_rounds.max(rounds));
        ratios[k] = hundredths(conc, alone[k]);
        log::info!("{} cpu={} alone={} conc={} ratio={}", prefix, k, alone[k], conc, Hundredths(ratios[k]));
    }
    // The share of the concurrent phase's span in which every pair was timing.
    let overlap = if max_begin < min_end { hundredths(min_end - max_begin, max_end - min_begin) } else { 0 };
    let ratios = &mut ratios[..n];
    ratios.sort_unstable();
    let median = (ratios[(n - 1) / 2] + ratios[n / 2]) / 2;
    let alone_rounds = &alone_rounds[..n];
    let (min_alone_rounds, max_alone_rounds) = (alone_rounds.iter().min().unwrap(), alone_rounds.iter().max().unwrap());
    log::info!(
        "{} summary n={} min_ratio={} max_ratio={} median_ratio={} overlap={} (rounds per pair: alone {}..{}, conc {}..{})",
        prefix, n, Hundredths(ratios[0]), Hundredths(ratios[n - 1]), Hundredths(median), Hundredths(overlap), min_alone_rounds,
        max_alone_rounds, min_conc_rounds, max_conc_rounds
    );
    if overlap < PAIR_MIN_OVERLAP {
        log::error!(
            "{}: the concurrent pairs overlapped in only {} of their span: last begin {}, first end {}",
            prefix, Hundredths(overlap), max_begin, min_end
        );
        if overlap_fatal {
            unsafe { sys_debug_exit(1) };
        }
    }
    // The syscall and touch parts, when the timing records them, as `<prefix>_syscall` and `<prefix>_touch`
    // lines of the same form, with the same overlap and rounds.
    if alone_parts[..n].iter().all(|parts| parts[0] > 0) {
        let mut buf = Prefix::new();
        for (i, part) in ["_syscall", "_touch"].into_iter().enumerate() {
            let part_prefix = buf.with(prefix, part);
            let mut part_ratios = [0; MAX_PAIRS];
            for k in 0..n {
                let conc = if i == 0 { PAIRS[k].syscall.load(Ordering::SeqCst) } else { PAIRS[k].touch.load(Ordering::SeqCst) };
                part_ratios[k] = hundredths(conc, alone_parts[k][i]);
                log::info!("{} cpu={} alone={} conc={} ratio={}", part_prefix, k, alone_parts[k][i], conc, Hundredths(part_ratios[k]));
            }
            let part_ratios = &mut part_ratios[..n];
            part_ratios.sort_unstable();
            log::info!(
                "{} summary n={} min_ratio={} max_ratio={} median_ratio={} overlap={} (rounds per pair: alone {}..{}, conc {}..{})",
                part_prefix, n, Hundredths(part_ratios[0]), Hundredths(part_ratios[n - 1]),
                Hundredths((part_ratios[(n - 1) / 2] + part_ratios[n / 2]) / 2), Hundredths(overlap), min_alone_rounds, max_alone_rounds,
                min_conc_rounds, max_conc_rounds
            );
        }
    }
}

/// Starts a child of each of the first pairs, at most `n`, from the pair's client, as `start_pair_child`
/// does with `endpoint` and `server`: dom0 starts pair 0's itself and releases each other client into
/// `setup_phase` in turn. Each client uses the 4K quota its thread and dom0's process already hold before
/// it draws the rest from the container; the first pair whose rest the container cannot cover ends the
/// starts. Logs with `prefix` how many pairs got one and the 4K quota the clients took from dom0's process
/// and drew from the container, and returns that number.
fn start_pair_children(n: usize, endpoint: usize, server: extern "C" fn() -> !, setup_phase: usize, prefix: &str) -> usize {
    // The pairs start their children in turn, as their servers, so each child finds its pair in
    // `NEXT_PAIR`. The same-process servers stay blocked on the pair endpoints.
    NEXT_PAIR.store(0, Ordering::SeqCst);
    PAIRS[0].server_cpu.store(0, Ordering::SeqCst);
    start_pair_child(0, endpoint, server);
    let mut m = 0;
    let (mut from_process, mut from_container) = (0, 0);
    loop {
        let funding = &PAIR_CHILD_FUNDING[m];
        if funding[1].load(Ordering::SeqCst) == usize::MAX {
            break;
        }
        from_process += funding[0].load(Ordering::SeqCst);
        from_container += funding[1].load(Ordering::SeqCst);
        m += 1;
        if m == n {
            break;
        }
        let pair = &PAIRS[m];
        pair.server_cpu.store(0, Ordering::SeqCst);
        pair.ready.store(false, Ordering::SeqCst);
        NEXT_PAIR.store(m, Ordering::SeqCst);
        pair.go.store(setup_phase, Ordering::SeqCst);
        wait_for("a pair child to block", || pair.ready.load(Ordering::SeqCst));
    }
    if m == 0 {
        log::error!("{}: the container holds less than the 4K quota of pair 0's child", prefix);
        unsafe { sys_debug_exit(1) };
    }
    log::info!(
        "{} funding: {} 4K quota per pair for {} of {} pairs, {} taken from dom0's process, {} drawn from the container",
        prefix, pair_child_quota(), m, n, from_process, from_container
    );
    m
}

/// Moves to the calling thread what it lacks of `amount` 4K quota at hand (`thread_quota_4k_at_least`):
/// first what its process holds, then the rest from the container through the process. Returns the quota
/// taken from the process and from the container, or None when the container holds less than the rest,
/// which then moves nothing from the container; what came from the process stays with the thread.
fn top_up_thread_4k(amount: usize) -> Option<(usize, usize)> {
    let missing = amount.saturating_sub(thread_quota_4k_at_least(amount));
    // Largest power of two first, each at most what is still missing: takes all the process holds, up to
    // `missing`.
    let mut from_process = 0;
    for bit in (0..usize::BITS - 1).rev() {
        let chunk = 1 << bit;
        if chunk <= missing - from_process {
            let ret = unsafe { sys_alloc_thread_quota_4k(chunk) };
            if ret >= 0 {
                from_process += chunk;
            } else {
                expect_quiet("alloc_thread_quota_4k (pair child)", ret, "ErrorNoQuota");
            }
        }
    }
    let rest = missing - from_process;
    if rest > 0 && !try_fund(rest) {
        return None;
    }
    Some((from_process, rest))
}

/// A lower bound of the calling thread's 4K quota, within three of it or of `cap`, whichever is less: mmap_4k
/// of `count` pages fails with ErrorNoQuota, before it looks at the pages, when the thread holds fewer than four
/// per page, and otherwise, at the first page of dom0's image, which every process sharing the image maps, with
/// ErrorVaInUse, changing nothing.
fn thread_quota_4k_at_least(cap: usize) -> usize {
    let image = image_range().0;
    // The thread holds at least four per page of `low` pages, and fewer than four per page of `high + 1`
    // pages or `high` covers `cap`.
    let (mut low, mut high) = (0, cap.div_ceil(4));
    while low < high {
        let count = (low + high + 1) / 2;
        let ret = unsafe { sys_mmap_4k(image, count) };
        if error_name(ret) == "ErrorNoQuota" {
            high = count - 1;
        } else {
            expect_quiet("mmap_4k (thread quota probe)", ret, "ErrorVaInUse");
            low = count;
        }
    }
    4 * low
}

/// Has each of the `m` children of the parallel mmap or mmap_2m timing exit, which returns its process's
/// and its thread's quota to the container: dom0 stops pair 0's child itself and releases each other client
/// into `exit_phase` (`PHASE_MMAP_XPROC_EXIT` or `PHASE_MAP2M_XPROC_EXIT`) in turn. Then reaps the zombie
/// children.
fn stop_mmap_children(m: usize, exit_phase: usize) {
    stop_mmap_child(exit_phase);
    for pair in &PAIRS[1..m] {
        pair.ready.store(false, Ordering::SeqCst);
        pair.go.store(exit_phase, Ordering::SeqCst);
        wait_for("an mmap child to exit", || pair.ready.load(Ordering::SeqCst));
    }
    kill_pair_children(m);
}

/// Asks the calling client's mmap child of `exit_phase`'s timing to exit, which it does serving the call,
/// so the call fails with ErrorIpcCalleeExited.
fn stop_mmap_child(exit_phase: usize) {
    let endpoint = if exit_phase == PHASE_MAP2M_XPROC_EXIT { MAP2M_XPROC_ENDPOINT } else { MMAP_XPROC_ENDPOINT };
    expect_quiet("call_usize (mmap child exit)", unsafe { sys_call_usize(endpoint, exit_phase) }, "ErrorIpcCalleeExited");
}

/// Kills the `m` pair children, each waiting for its next call or a zombie, which returns what they still
/// hold to dom0's process.
fn kill_pair_children(m: usize) {
    for _ in 0..m {
        quiet("kill_process(0) (pair child)", unsafe { sys_kill_process(0) });
    }
    expect_quiet("kill_process(0) after the pair children", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");
}

/// The parallel mmap timing's regions. In the map+unmap modes worker k maps, touches, and unmaps one 4K
/// page at `PAR_MMAP_VA + k * PAR_MMAP_STRIDE`, alone in its 2M window (its own L2 entry and L1 table);
/// the windows of neighbouring workers are 16M apart, so each worker's L2 entry has its own cache line.
const PAR_MMAP_VA: usize = 0xc0_8000_0000;
const PAR_MMAP_STRIDE: usize = 1 << 24;
/// In the mmap-only modes worker k maps and touches a fresh 4K page each round, upwards from
/// `PAR_ONLY_VA + k * PAR_ONLY_STRIDE` (four 2M windows, their L2 entries in a cache line of their own),
/// and unmaps the whole region, untimed, once it is full or the container runs out of quota.
/// The region is `VERIFLAT_MMAP_ONLY_PAGES` pages of the build (decimal), 2048 when unset; regions start
/// 16M apart, or the region rounded up to 2M apart when it is larger.
const PAR_ONLY_VA: usize = 0xc0_c000_0000;
const PAR_ONLY_PAGES: usize = env_decimal(option_env!("VERIFLAT_MMAP_ONLY_PAGES"), 2048);
const PAR_ONLY_STRIDE: usize = if PAR_ONLY_PAGES * 4096 > 1 << 24 { (PAR_ONLY_PAGES * 4096).div_ceil(1 << 21) << 21 } else { 1 << 24 };
const _: () = assert!(PAR_ONLY_PAGES > 0 && PAR_ONLY_STRIDE * MAX_PAIRS <= 1 << 30, "VERIFLAT_MMAP_ONLY_PAGES: the regions must fit one GiB");
/// Whether a round of the mmap-only modes (cached mode included) writes and reads back its page:
/// `VERIFLAT_MMAP_ONLY_TOUCH=off` of the build leaves the page untouched from user space (the kernel
/// still zeroes it in mmap_4k). The map+unmap modes always touch it.
const PAR_ONLY_TOUCH: bool = match option_env!("VERIFLAT_MMAP_ONLY_TOUCH") {
    Some(v) => !matches!(v.as_bytes(), b"off"),
    None => true,
};

/// The decimal number `v` of a build variable, `default` when unset; a build with another value fails.
const fn env_decimal(v: Option<&str>, default: usize) -> usize {
    let b = match v {
        Some(s) => s.as_bytes(),
        None => return default,
    };
    let (mut i, mut n) = (0, 0usize);
    while i < b.len() {
        assert!(b[i].is_ascii_digit() && n < usize::MAX / 100, "not a decimal number");
        n = n * 10 + (b[i] - b'0') as usize;
        i += 1;
    }
    n
}
/// The cross-process cached mode is the mmap-only mode with a region small enough that, after the first
/// region unmap, the pages it maps and unmaps stay in the per-CPU page cache: the cache gives pages to the
/// global pool only once it holds `ALLOCATOR_MAX_WATERMARK` (4096) and takes them from it only when empty,
/// so a region of this size never touches the global pool, which the mmap-only mode visits every 64 pages
/// until its first region unmap.
const PAR_CACHED_PAGES: usize = 128;
/// 4K quota a worker moves to its thread at a time, untimed.
const PAR_FUND: usize = 512;
/// The kernel's `THREAD_QUOTA_4K_REFUND_CAP`: an unmap of n 4K pages refunds them to the calling thread
/// when n is not 0, n is at most this cap, and the thread's 4K quota stays at most the cap afterwards;
/// otherwise it refunds them to the container, under the container's quota lock.
const THREAD_QUOTA_4K_REFUND_CAP: usize = 4096;
/// Thread quota a worker keeps on top of the four one mmap_4k of a page needs at hand: it does not count
/// the page tables its mappings build, fewer than this many over the whole timing.
const PAR_TABLE_SLACK: usize = 16;
/// Untimed rounds before the timed window of each alone phase, cut short after an eighth of the window.
const PAR_WARMUP: usize = 16;
/// Timed rounds a worker alone runs past its deadline if needed, for rounds slower than the window.
const PAR_MIN_ALONE_ROUNDS: u64 = 8;
/// Per worker, the 4K quota the worker's thread holds by its own count (funding and the unmaps the kernel
/// refunds to the thread in, mmap_4k out), carried from one phase to the next, and the region unmaps the
/// container's quota forced early in the current mode.
static PAR_QUOTA: [AtomicUsize; MAX_PAIRS] = [const { AtomicUsize::new(0) }; MAX_PAIRS];
static PAR_SHORT: [AtomicUsize; MAX_PAIRS] = [const { AtomicUsize::new(0) }; MAX_PAIRS];

/// Times one worker per CPU (`time_pairs`) looping over `mmap_4k` of one page in four modes: first with
/// worker k a thread of dom0 on CPU k (dom0 itself for worker 0, a pair's client otherwise), each round
/// also unmapping the page and then mapping a fresh one without unmapping; then with worker k the first
/// thread of a child process of pair k's client, sharing dom0's image, so each worker has its own page
/// table and PCID, in the same two modes, for as many pairs as dom0's container quota funds children
/// for. The children run their phases while their clients wait in a call to them, then exit, which
/// returns their quota to the container, and dom0 reaps them (`stop_mmap_children`). A round's TSC cycles
/// leave out the quota moves and region unmaps between rounds.
fn time_parallel_mmap(n: usize) {
    // dom0 builds the page directory of each region's GiB, so that no timed mmap_4k of dom0 takes the
    // page table's write lock; each worker builds its own L1 tables in its warm-up rounds.
    fund("parallel mmap page directories", 16);
    for va in [PAR_MMAP_VA, PAR_ONLY_VA] {
        quiet("mmap_4k (parallel mmap page directory)", unsafe { sys_mmap_4k(va, 1) });
        quiet("unmap_4k (parallel mmap page directory)", unsafe { sys_unmap_4k(va, 1) });
    }
    let in_dom0 = |phase: usize| time_mmap(0, phase);
    let touch = if PAR_ONLY_TOUCH { "on" } else { "off" };
    log::info!("parallel_mmap_only config: region {} pages, stride {:#x}, touch {}", PAR_ONLY_PAGES, PAR_ONLY_STRIDE, touch);
    time_pairs(n, [PHASE_MMAP_ALONE, PHASE_MMAP_CONCURRENT], "parallel_mmap_same", false, &in_dom0);
    time_pairs(n, [PHASE_MMAP_ONLY_ALONE, PHASE_MMAP_ONLY_CONCURRENT], "parallel_mmap_only_same", false, &in_dom0);
    report_quota_short("parallel_mmap_only_same", n, PAR_ONLY_PAGES);
    // The children's threads start without quota of their own.
    for quota in &PAR_QUOTA {
        quota.store(0, Ordering::SeqCst);
    }
    let m = start_pair_children(n, MMAP_XPROC_ENDPOINT, mmap_server, PHASE_MMAP_XPROC_SETUP, "parallel_mmap_xproc");
    time_pairs(m, [PHASE_MMAP_XPROC_ALONE, PHASE_MMAP_XPROC_CONCURRENT], "parallel_mmap_xproc", false, &call_mmap_child);
    time_pairs(m, [PHASE_MMAP_ONLY_XPROC_ALONE, PHASE_MMAP_ONLY_XPROC_CONCURRENT], "parallel_mmap_only_xproc", false, &call_mmap_child);
    report_quota_short("parallel_mmap_only_xproc", m, PAR_ONLY_PAGES);
    time_pairs(m, [PHASE_MMAP_CACHED_XPROC_ALONE, PHASE_MMAP_CACHED_XPROC_CONCURRENT], "parallel_mmap_cached_xproc", false, &call_mmap_child);
    report_quota_short("parallel_mmap_cached_xproc", m, PAR_CACHED_PAGES);
    stop_mmap_children(m, PHASE_MMAP_XPROC_EXIT);
}

/// Logs with `prefix` the region unmaps that the container's quota forced early in the last mode of `n`
/// workers with regions of `region` pages, and resets their count.
fn report_quota_short(prefix: &str, n: usize, region: usize) {
    let short: usize = PAR_SHORT[..n].iter().map(|short| short.swap(0, Ordering::SeqCst)).sum();
    log::info!("{} quota: region {} pages per worker, {} early region unmaps for want of container quota", prefix, region, short);
}

/// First thread of a child of the parallel mmap (or mmap_2m) timing's cross-process modes, holding its
/// client's endpoint in descriptor 0: runs worker k, its pair, in this process in each phase its client
/// calls it with, and replies the phase once done. Called with an exit phase, it exits serving the call;
/// as its process's only thread it returns the process's and its own quota to the container.
extern "C" fn mmap_server() -> ! {
    let k = NEXT_PAIR.load(Ordering::SeqCst);
    let mut phase = quiet_value("mmap server receive_call", unsafe { sys_receive_call(0) });
    loop {
        if phase == PHASE_MMAP_XPROC_EXIT || phase == PHASE_MAP2M_XPROC_EXIT {
            exit_thread("mmap child");
        }
        if (PHASE_MAP2M_FIRST..PHASE_MAP2M_END).contains(&phase) {
            time_map2m(k, phase);
        } else {
            time_mmap(k, phase);
        }
        phase = quiet_value("mmap server reply_and_receive_usize", unsafe { sys_reply_and_receive_usize(0, phase) });
    }
}

/// Has the calling client's mmap child (of the parallel mmap_2m timing for its phases) run `phase`,
/// waiting in the call until it is done.
fn call_mmap_child(phase: usize) {
    let endpoint = if (PHASE_MAP2M_FIRST..PHASE_MAP2M_END).contains(&phase) { MAP2M_XPROC_ENDPOINT } else { MMAP_XPROC_ENDPOINT };
    let reply = quiet_value("call_usize (mmap child)", unsafe { sys_call_usize(endpoint, phase) });
    if reply != phase {
        log::error!("the mmap child replied {} to phase {}", reply, phase);
        unsafe { sys_debug_exit(1) };
    }
}

/// Runs worker `k` of the parallel mmap timing in `phase`, in the calling process (dom0, or in the
/// cross-process modes the worker's child): alone, `PAR_WARMUP` untimed rounds first; then timed rounds
/// until the TSC reaches the pair's deadline (alone, at least `PAR_MIN_ALONE_ROUNDS`; at once, at least
/// one). Checks that the worker is still on CPU `k`, unmaps what is left mapped, and records the result
/// as `time_pair` does, the cycles per round without the cycles spent between rounds.
fn time_mmap(k: usize, phase: usize) {
    let pair = &PAIRS[k];
    pair.server_cpu.store(current_cpu() + 1, Ordering::SeqCst);
    let deadline = pair.deadline.load(Ordering::SeqCst);
    let unmaps = matches!(phase, PHASE_MMAP_ALONE | PHASE_MMAP_CONCURRENT | PHASE_MMAP_XPROC_ALONE | PHASE_MMAP_XPROC_CONCURRENT);
    let alone = matches!(
        phase,
        PHASE_MMAP_ALONE | PHASE_MMAP_ONLY_ALONE | PHASE_MMAP_XPROC_ALONE | PHASE_MMAP_ONLY_XPROC_ALONE | PHASE_MMAP_CACHED_XPROC_ALONE
    );
    let region = if matches!(phase, PHASE_MMAP_CACHED_XPROC_ALONE | PHASE_MMAP_CACHED_XPROC_CONCURRENT) { PAR_CACHED_PAGES } else { PAR_ONLY_PAGES };
    let base = if unmaps { PAR_MMAP_VA + k * PAR_MMAP_STRIDE } else { PAR_ONLY_VA + k * PAR_ONLY_STRIDE };
    let quota = PAR_QUOTA[k].load(Ordering::SeqCst);
    let mut worker = MmapWorker { base, region, unmaps, mapped: 0, quota, untimed: 0, short: 0 };
    // Only alone: the phase at once follows the same worker's alone phase in the same region.
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    let warmup_end = start + deadline.saturating_sub(start) / 8;
    for _ in 0..if alone { PAR_WARMUP } else { 0 } {
        worker.round();
        if unsafe { core::arch::x86_64::_rdtsc() } >= warmup_end {
            break;
        }
    }
    worker.untimed = 0;
    let begin = unsafe { core::arch::x86_64::_rdtsc() };
    let mut rounds = 0;
    let end = loop {
        worker.round();
        rounds += 1;
        let now = unsafe { core::arch::x86_64::_rdtsc() };
        if now >= deadline && (!alone || rounds >= PAR_MIN_ALONE_ROUNDS) {
            break now;
        }
    };
    if current_cpu() != k {
        log::error!("mmap worker {} moved to CPU {}", k, current_cpu());
        unsafe { sys_debug_exit(1) };
    }
    if worker.mapped > 0 {
        worker.unmap_region();
    }
    PAR_QUOTA[k].store(worker.quota, Ordering::SeqCst);
    PAR_SHORT[k].fetch_add(worker.short, Ordering::SeqCst);
    pair.begin.store(begin, Ordering::SeqCst);
    pair.end.store(end, Ordering::SeqCst);
    pair.rounds.store(rounds, Ordering::SeqCst);
    pair.cycles.store((end - begin - worker.untimed) / rounds, Ordering::SeqCst);
    pair.done.store(phase, Ordering::SeqCst);
}

/// A worker of the parallel mmap timing within one phase: its region's start and size in pages, its
/// pages mapped there, its thread's 4K quota by its own count (less the page tables its maps build), the
/// TSC cycles spent between rounds, and its early region unmaps.
struct MmapWorker {
    base: usize,
    region: usize,
    unmaps: bool,
    mapped: usize,
    quota: usize,
    untimed: u64,
    short: usize,
}

impl MmapWorker {
    /// One round: maps the next 4K page of the region, writes and reads it back, and in the map+unmap
    /// modes unmaps it. Before, when needed, it unmaps a full region and tops up the thread quota,
    /// counting the cycles as `untimed`.
    fn round(&mut self) {
        if self.quota < 4 + PAR_TABLE_SLACK || self.mapped == self.region {
            let start = unsafe { core::arch::x86_64::_rdtsc() };
            self.make_room();
            self.untimed += unsafe { core::arch::x86_64::_rdtsc() } - start;
        }
        let va = self.base + self.mapped * 4096;
        let mut ret = unsafe { sys_mmap_4k(va, 1) };
        // A region above half the refund cap can go back to the container on its unmap, its freed page
        // tables too, so the count can pass the thread's real quota: then the worker funds again, untimed
        // (the failed mmap_4k, once in a while, stays in the round).
        if PAR_ONLY_PAGES > THREAD_QUOTA_4K_REFUND_CAP / 2 && !self.unmaps && error_name(ret) == "ErrorNoQuota" {
            let start = unsafe { core::arch::x86_64::_rdtsc() };
            self.quota = 0;
            self.make_room();
            self.untimed += unsafe { core::arch::x86_64::_rdtsc() } - start;
            ret = unsafe { sys_mmap_4k(va, 1) };
        }
        quiet("parallel mmap_4k", ret);
        self.quota -= 1;
        if self.unmaps || PAR_ONLY_TOUCH {
            let (p, value) = (va as *mut u64, PAGE_MAGIC ^ va as u64);
            unsafe { p.write_volatile(value) };
            if unsafe { p.read_volatile() } != value {
                log::error!("parallel mmap: the page at {:#x} does not hold what was written", va);
                unsafe { sys_debug_exit(1) };
            }
        }
        if self.unmaps {
            quiet("parallel unmap_4k", retry_lock_order(|| unsafe { sys_unmap_4k(va, 1) }));
            self.refunded(1);
        } else {
            self.mapped += 1;
        }
    }

    /// Unmaps a full region, then moves `PAR_FUND` quota to the thread until it holds enough; when the
    /// container lacks it, unmaps the region early, which refunds its pages to the thread or the container.
    fn make_room(&mut self) {
        if self.mapped == self.region {
            self.unmap_region();
        }
        while self.quota < 4 + PAR_TABLE_SLACK {
            if try_fund(PAR_FUND) {
                self.quota += PAR_FUND;
            } else if self.mapped > 0 {
                self.short += 1;
                self.unmap_region();
            } else {
                log::error!("parallel mmap: the container holds less than {} 4K quota", PAR_FUND);
                unsafe { sys_debug_exit(1) };
            }
        }
    }

    fn unmap_region(&mut self) {
        quiet("parallel unmap_4k (region)", retry_lock_order(|| unsafe { sys_unmap_4k(self.base, self.mapped) }));
        self.refunded(self.mapped);
        self.mapped = 0;
    }

    /// Counts the `n` pages an unmap just freed back into the thread's quota when the kernel refunds them
    /// to the thread rather than to the container. The count is at least the thread's quota (it leaves out
    /// the page tables), so whenever it fits under the cap, the thread's quota does too.
    fn refunded(&mut self, n: usize) {
        if n != 0 && n <= THREAD_QUOTA_4K_REFUND_CAP && self.quota <= THREAD_QUOTA_4K_REFUND_CAP - n {
            self.quota += n;
        }
    }
}

/// Moves `amount` 4K quota from the container through the calling process to the calling thread, as
/// `fund` does, unless the container holds less: then it moves nothing and returns false.
fn try_fund(amount: usize) -> bool {
    let ret = retry_lock_order(|| unsafe { sys_alloc_quota_4k(amount) });
    if error_name(ret) == "ErrorContainerQuotaInsufficient" {
        return false;
    }
    quiet("parallel mmap alloc_quota_4k", ret);
    quiet("parallel mmap alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(amount) });
    true
}

/// Repeats `syscall`, one that write-locks the caller's container, while it fails with
/// ErrorContainerLockOrderConflict: a child's request fails at once while a thread of dom0 holds that lock.
fn retry_lock_order(syscall: impl Fn() -> isize) -> isize {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    loop {
        let ret = syscall();
        if ret >= 0 || error_name(ret) != "ErrorContainerLockOrderConflict" || unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            return ret;
        }
        core::hint::spin_loop();
    }
}

/// Retries `online` while it fails with `ErrorCpuNotOff`, until the CPU has gone Off and is back.
fn online_after_offline(name: &str, online: impl Fn() -> isize) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    loop {
        let ret = online();
        if ret == 0 {
            return;
        }
        if error_name(ret) != "ErrorCpuNotOff" || unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            check(name, ret);
        }
        unsafe { sys_schedule() };
    }
}

// ---- parallel mmap_2m timing ----

const SIZE_2M: usize = 1 << 21;
const PAGES_PER_2M: usize = 512;

/// What a round of the parallel mmap_2m timing does with its 2 MiB.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Map2mKind {
    /// Maps 2 MiB, touches it, and unmaps it, all timed.
    MapUnmap,
    /// Maps 2 MiB and touches it, timed; once the region of `MAP2M_REGION` 2 MiB is full, unmaps it untimed.
    MapOnly,
    /// Maps and touches the region untimed, then unmaps it with one call, timed.
    UnmapOnly,
}

/// How a variant maps its 2 MiB: one 2M page; one `mmap_4k` of 512 pages; or 512 `mmap_4k` of one page.
/// Every variant unmaps with one call, `unmap_2m` or `unmap_4k` over the whole range.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Map2mPages {
    Huge,
    Small,
    SmallSingle,
}

/// A variant of the parallel mmap_2m timing: its kind, how it maps, and its line prefix without `_same`
/// or `_xproc`.
struct Map2mVariant {
    kind: Map2mKind,
    pages: Map2mPages,
    prefix: &'static str,
}

/// The variants in the order they run, each 2M one before its 4K twins.
const MAP2M_VARIANTS: [Map2mVariant; 7] = [
    Map2mVariant { kind: Map2mKind::MapUnmap, pages: Map2mPages::Huge, prefix: "parallel_mmap2m_mapunmap_2m" },
    Map2mVariant { kind: Map2mKind::MapUnmap, pages: Map2mPages::Small, prefix: "parallel_mmap2m_mapunmap_4k" },
    Map2mVariant { kind: Map2mKind::MapUnmap, pages: Map2mPages::SmallSingle, prefix: "parallel_mmap2m_mapunmap_4k1" },
    Map2mVariant { kind: Map2mKind::MapOnly, pages: Map2mPages::Huge, prefix: "parallel_mmap2m_mmaponly_2m" },
    Map2mVariant { kind: Map2mKind::MapOnly, pages: Map2mPages::Small, prefix: "parallel_mmap2m_mmaponly_4k" },
    Map2mVariant { kind: Map2mKind::UnmapOnly, pages: Map2mPages::Huge, prefix: "parallel_mmap2m_unmaponly_2m" },
    Map2mVariant { kind: Map2mKind::UnmapOnly, pages: Map2mPages::Small, prefix: "parallel_mmap2m_unmaponly_4k" },
];

/// The region of each kind, one GiB each: the 2M variants in `PAR_MAP2M_HUGE_VA`, the 4K ones in
/// `PAR_MAP2M_SMALL_VA`, so no 2M window of a 2M variant ever holds an L1 table. Worker k's region starts
/// at `k * PAR_MAP2M_STRIDE` in it: one 2M window in the map+unmap kind, `MAP2M_REGION` windows in the
/// others, so the L2 entries of each worker fill a cache line of their own.
const PAR_MAP2M_HUGE_VA: [usize; 3] = [0xc1_0000_0000, 0xc1_4000_0000, 0xc1_8000_0000];
const PAR_MAP2M_SMALL_VA: [usize; 3] = [0xc2_0000_0000, 0xc2_4000_0000, 0xc2_8000_0000];
const PAR_MAP2M_STRIDE: usize = 1 << 24;
const MAP2M_REGION: usize = PAR_MAP2M_STRIDE / SIZE_2M;
/// 4K quota a worker of the parallel mmap_2m timing moves to its thread at a time, and 2M quota, untimed.
const PAR_MAP2M_FUND_4K: usize = 2048;
const PAR_MAP2M_FUND_2M: usize = 8;
/// As `PAR_TABLE_SLACK`: more than the page tables a worker's maps build over the whole timing, which
/// its count leaves out (an L1 table per 4K window, and the directories of its child).
const PAR_MAP2M_TABLE_SLACK: usize = 64;
/// Per worker, the 4K and 2M quota its thread holds by its own count, carried from one phase to the next.
static PAR_MAP2M_QUOTA_4K: [AtomicUsize; MAX_PAIRS] = [const { AtomicUsize::new(0) }; MAX_PAIRS];
static PAR_MAP2M_QUOTA_2M: [AtomicUsize; MAX_PAIRS] = [const { AtomicUsize::new(0) }; MAX_PAIRS];

/// The variant of a phase of the parallel mmap_2m timing.
fn map2m_variant(phase: usize) -> &'static Map2mVariant {
    &MAP2M_VARIANTS[(phase - PHASE_MAP2M_FIRST) / 4]
}

/// Whether a phase of the parallel mmap_2m timing runs in the worker's child.
fn map2m_phase_in_child(phase: usize) -> bool {
    (phase - PHASE_MAP2M_FIRST) % 4 >= 2
}

/// The alone and concurrent phases of variant `v`, in dom0 or in the child.
fn map2m_phases(v: usize, in_child: bool) -> [usize; 2] {
    let first = PHASE_MAP2M_FIRST + 4 * v + if in_child { 2 } else { 0 };
    [first, first + 1]
}

/// Times one worker per CPU (`time_pairs`) over the variants of `MAP2M_VARIANTS`, every round mapping or
/// unmapping 2 MiB as 2M pages or as 4K pages with the same touch (one write per 4K page) and the same
/// funding, first with the workers threads of dom0, then the first threads of one child process per
/// worker as `time_parallel_mmap` does. Every line gives TSC cycles per 2 MiB. A round's cycles leave out
/// the quota moves, and the region maps and unmaps that are not what the variant times.
fn time_parallel_mmap_2m(n: usize) {
    // dom0 builds the page directory of each region's GiB, so that no timed map of dom0 takes the page
    // table's write lock: with mmap_2m + unmap_2m in the 2M GiBs, which leaves no L1 table there.
    fund("parallel mmap_2m page directories", 32);
    for va in PAR_MAP2M_HUGE_VA {
        quiet("alloc_quota_2m (parallel mmap_2m page directory)", unsafe { sys_alloc_quota_2m(1) });
        quiet("alloc_thread_quota_2m (parallel mmap_2m page directory)", unsafe { sys_alloc_thread_quota_2m(1) });
        quiet("mmap_2m (parallel mmap_2m page directory)", unsafe { sys_mmap_2m(va, 1) });
        quiet("unmap_2m (parallel mmap_2m page directory)", unsafe { sys_unmap_2m(va, 1) });
    }
    for va in PAR_MAP2M_SMALL_VA {
        quiet("mmap_4k (parallel mmap_2m page directory)", unsafe { sys_mmap_4k(va, 1) });
        quiet("unmap_4k (parallel mmap_2m page directory)", unsafe { sys_unmap_4k(va, 1) });
    }
    let in_dom0 = |phase: usize| time_map2m(0, phase);
    let mut prefix = Prefix::new();
    for (v, variant) in MAP2M_VARIANTS.iter().enumerate() {
        time_pairs(n, map2m_phases(v, false), prefix.with(variant.prefix, "_same"), false, &in_dom0);
        if variant.kind == Map2mKind::MapOnly {
            report_quota_short(prefix.with(variant.prefix, "_same"), n, MAP2M_REGION * PAGES_PER_2M);
        }
    }
    // The children's threads start without quota of their own.
    for quota in PAR_MAP2M_QUOTA_4K.iter().chain(&PAR_MAP2M_QUOTA_2M) {
        quota.store(0, Ordering::SeqCst);
    }
    let m = start_pair_children(n, MAP2M_XPROC_ENDPOINT, mmap_server, PHASE_MAP2M_XPROC_SETUP, "parallel_mmap2m_xproc");
    for (v, variant) in MAP2M_VARIANTS.iter().enumerate() {
        time_pairs(m, map2m_phases(v, true), prefix.with(variant.prefix, "_xproc"), false, &call_mmap_child);
        if variant.kind == Map2mKind::MapOnly {
            report_quota_short(prefix.with(variant.prefix, "_xproc"), m, MAP2M_REGION * PAGES_PER_2M);
        }
    }
    stop_mmap_children(m, PHASE_MAP2M_XPROC_EXIT);
}

/// A line prefix put together from two parts.
struct Prefix {
    text: [u8; 64],
}

impl Prefix {
    const fn new() -> Self {
        Prefix { text: [0; 64] }
    }

    fn with(&mut self, base: &str, suffix: &str) -> &str {
        let len = base.len() + suffix.len();
        self.text[..base.len()].copy_from_slice(base.as_bytes());
        self.text[base.len()..len].copy_from_slice(suffix.as_bytes());
        core::str::from_utf8(&self.text[..len]).unwrap()
    }
}

/// Runs worker `k` of the parallel mmap_2m timing in `phase`, in the calling process, as `time_mmap` does
/// for the parallel mmap timing, and records the timed TSC cycles per 2 MiB and, as `span`, the cycles per
/// round with the untimed work. Afterwards the worker maps and unmaps whatever 2M quota its thread still
/// holds, which moves that quota back to the container for the other workers and the children.
fn time_map2m(k: usize, phase: usize) {
    let pair = &PAIRS[k];
    pair.server_cpu.store(current_cpu() + 1, Ordering::SeqCst);
    let deadline = pair.deadline.load(Ordering::SeqCst);
    let variant = map2m_variant(phase);
    let alone = (phase - PHASE_MAP2M_FIRST) % 2 == 0;
    let kind = variant.kind as usize;
    let gib = if variant.pages == Map2mPages::Huge { PAR_MAP2M_HUGE_VA[kind] } else { PAR_MAP2M_SMALL_VA[kind] };
    let (quota, quota_2m) = (PAR_MAP2M_QUOTA_4K[k].load(Ordering::SeqCst), PAR_MAP2M_QUOTA_2M[k].load(Ordering::SeqCst));
    let mut worker = Map2mWorker { kind: variant.kind, pages: variant.pages, base: gib + k * PAR_MAP2M_STRIDE, mapped: 0, quota, quota_2m, timed: 0, syscall: 0, touch: 0, short: 0 };
    // Only alone: the phase at once follows the same worker's alone phase in the same region.
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    let warmup_end = start + deadline.saturating_sub(start) / 8;
    for _ in 0..if alone { PAR_WARMUP } else { 0 } {
        worker.round();
        if unsafe { core::arch::x86_64::_rdtsc() } >= warmup_end {
            break;
        }
    }
    (worker.timed, worker.syscall, worker.touch) = (0, 0, 0);
    let begin = unsafe { core::arch::x86_64::_rdtsc() };
    let mut rounds = 0;
    let end = loop {
        worker.round();
        rounds += 1;
        let now = unsafe { core::arch::x86_64::_rdtsc() };
        if now >= deadline && (!alone || rounds >= PAR_MIN_ALONE_ROUNDS) {
            break now;
        }
    };
    if current_cpu() != k {
        log::error!("mmap_2m worker {} moved to CPU {}", k, current_cpu());
        unsafe { sys_debug_exit(1) };
    }
    if worker.mapped > 0 {
        worker.unmap_region();
    }
    worker.return_quota_2m();
    // dom0's threads give their 4K quota back after the last same-process phase, so the children find
    // it in the container.
    if phase == map2m_phases(MAP2M_VARIANTS.len() - 1, false)[1] {
        worker.return_quota_4k();
    }
    PAR_MAP2M_QUOTA_4K[k].store(worker.quota, Ordering::SeqCst);
    PAR_MAP2M_QUOTA_2M[k].store(worker.quota_2m, Ordering::SeqCst);
    PAR_SHORT[k].fetch_add(worker.short, Ordering::SeqCst);
    let units = rounds * if worker.kind == Map2mKind::UnmapOnly { MAP2M_REGION as u64 } else { 1 };
    pair.begin.store(begin, Ordering::SeqCst);
    pair.end.store(end, Ordering::SeqCst);
    pair.rounds.store(rounds, Ordering::SeqCst);
    pair.cycles.store(worker.timed / units, Ordering::SeqCst);
    pair.syscall.store(worker.syscall / units, Ordering::SeqCst);
    pair.touch.store(worker.touch / units, Ordering::SeqCst);
    pair.span.store((end - begin) / rounds, Ordering::SeqCst);
    pair.done.store(phase, Ordering::SeqCst);
}

/// A worker of the parallel mmap_2m timing within one phase: its variant, its region's start, the 2 MiB
/// mapped there (map-only kind), its thread's 4K and 2M quota by its own count, the timed TSC cycles, and
/// its early region unmaps.
struct Map2mWorker {
    kind: Map2mKind,
    pages: Map2mPages,
    base: usize,
    mapped: usize,
    quota: usize,
    quota_2m: usize,
    timed: u64,
    syscall: u64,
    touch: u64,
    short: usize,
}

impl Map2mWorker {
    /// One round, by kind; only the work the kind times adds to `timed`.
    fn round(&mut self) {
        match self.kind {
            Map2mKind::MapUnmap => {
                self.make_room(1);
                let start = unsafe { core::arch::x86_64::_rdtsc() };
                self.map(self.base, 1);
                let mapped = unsafe { core::arch::x86_64::_rdtsc() };
                touch_2m(self.base, 1);
                let touched = unsafe { core::arch::x86_64::_rdtsc() };
                self.unmap(self.base, 1);
                self.record(start, mapped, touched, unsafe { core::arch::x86_64::_rdtsc() });
            }
            Map2mKind::MapOnly => {
                if self.mapped == MAP2M_REGION {
                    self.unmap_region();
                }
                self.make_room(1);
                let va = self.base + self.mapped * SIZE_2M;
                let start = unsafe { core::arch::x86_64::_rdtsc() };
                self.map(va, 1);
                let mapped = unsafe { core::arch::x86_64::_rdtsc() };
                touch_2m(va, 1);
                let touched = unsafe { core::arch::x86_64::_rdtsc() };
                self.record(start, mapped, touched, touched);
                self.mapped += 1;
            }
            Map2mKind::UnmapOnly => {
                self.make_room(MAP2M_REGION);
                self.map(self.base, MAP2M_REGION);
                touch_2m(self.base, MAP2M_REGION);
                let start = unsafe { core::arch::x86_64::_rdtsc() };
                self.unmap(self.base, MAP2M_REGION);
                self.timed += unsafe { core::arch::x86_64::_rdtsc() } - start;
            }
        }
    }

    /// Adds a timed round to `timed`, and its parts to `syscall` (map, then unmap if any) and `touch`.
    fn record(&mut self, start: u64, mapped: u64, touched: u64, end: u64) {
        self.timed += end - start;
        self.syscall += (mapped - start) + (end - touched);
        self.touch += touched - mapped;
    }

    /// Maps `count` 2 MiB at `va` the variant's way and takes the quota the pages use from the count.
    fn map(&mut self, va: usize, count: usize) {
        match self.pages {
            Map2mPages::Huge => {
                quiet("parallel mmap_2m", unsafe { sys_mmap_2m(va, count) });
                self.quota_2m -= count;
            }
            Map2mPages::Small => {
                for i in 0..count {
                    quiet("parallel mmap_4k (512 pages)", unsafe { sys_mmap_4k(va + i * SIZE_2M, PAGES_PER_2M) });
                }
                self.quota -= count * PAGES_PER_2M;
            }
            Map2mPages::SmallSingle => {
                for i in 0..count * PAGES_PER_2M {
                    quiet("parallel mmap_4k (1 page)", unsafe { sys_mmap_4k(va + i * 4096, 1) });
                }
                self.quota -= count * PAGES_PER_2M;
            }
        }
    }

    /// Unmaps `count` 2 MiB at `va` with one call, which refunds the pages to the container.
    fn unmap(&self, va: usize, count: usize) {
        if self.pages == Map2mPages::Huge {
            quiet("parallel unmap_2m", retry_lock_order(|| unsafe { sys_unmap_2m(va, count) }));
        } else {
            quiet("parallel unmap_4k (2 MiB)", retry_lock_order(|| unsafe { sys_unmap_4k(va, count * PAGES_PER_2M) }));
        }
    }

    fn unmap_region(&mut self) {
        self.unmap(self.base, self.mapped);
        self.mapped = 0;
    }

    /// Moves quota to the thread until a map of `count` 2 MiB finds what it needs at hand: per 2M page
    /// one 2M and two 4K quota; per `mmap_4k` call four 4K quota per page (one more page each than it
    /// keeps); plus `PAR_MAP2M_TABLE_SLACK` for page tables. When the container lacks it, unmaps the region
    /// early, which refunds its pages to the container.
    fn make_room(&mut self, count: usize) {
        let (need, need_2m) = match self.pages {
            Map2mPages::Huge => (2 * count, count),
            Map2mPages::Small => ((count - 1) * PAGES_PER_2M + 4 * PAGES_PER_2M, 0),
            Map2mPages::SmallSingle => (count * PAGES_PER_2M + 3, 0),
        };
        while self.quota < need + PAR_MAP2M_TABLE_SLACK {
            // `PAR_MAP2M_FUND_4K` at a time; for a whole region no more than is missing, so that the workers
            // of the unmap-only mode, all holding a region's quota at once, hold no excess; and just what is
            // missing once the container holds less.
            let missing = need + PAR_MAP2M_TABLE_SLACK - self.quota;
            let amount = if count == MAP2M_REGION { missing.min(PAR_MAP2M_FUND_4K) } else { PAR_MAP2M_FUND_4K };
            if try_fund(amount) {
                self.quota += amount;
            } else if missing < amount && try_fund(missing) {
                self.quota += missing;
            } else {
                self.out_of_quota("4K", missing.min(amount));
            }
        }
        while self.quota_2m < need_2m {
            // Topped up to `PAR_MAP2M_FUND_2M` at most, so what is left fits the region.
            let amount = need_2m.max(PAR_MAP2M_FUND_2M) - self.quota_2m;
            if try_fund_2m(amount) {
                self.quota_2m += amount;
            } else if try_fund_2m(need_2m - self.quota_2m) {
                self.quota_2m = need_2m;
            } else {
                self.out_of_quota("2M", need_2m - self.quota_2m);
            }
        }
    }

    fn out_of_quota(&mut self, which: &str, amount: usize) {
        if self.mapped > 0 {
            self.short += 1;
            self.unmap_region();
        } else {
            log::error!("parallel mmap_2m: the container holds less than {} {} quota", amount, which);
            unsafe { sys_debug_exit(1) };
        }
    }

    /// Maps and unmaps the 4K quota the thread still holds at the region's start, untimed, which moves it
    /// back to the container, all but `PAR_MAP2M_TABLE_SLACK` and three: a call of `count` pages needs
    /// four 4K quota per page at hand, so each call returns a quarter of what is left. The region is empty.
    fn return_quota_4k(&mut self) {
        while self.quota >= PAR_MAP2M_TABLE_SLACK + 4 {
            let count = ((self.quota - PAR_MAP2M_TABLE_SLACK) / 4).min(MAP2M_REGION * PAGES_PER_2M);
            quiet("mmap_4k (4K quota return)", unsafe { sys_mmap_4k(self.base, count) });
            quiet("unmap_4k (4K quota return)", retry_lock_order(|| unsafe { sys_unmap_4k(self.base, count) }));
            self.quota -= count;
        }
    }

    /// Maps and unmaps the 2M quota the thread still holds at the region's start, untimed, which moves it
    /// back to the container. The region is empty: the 2M pages fit in it, at most `MAP2M_REGION`.
    fn return_quota_2m(&mut self) {
        if self.quota_2m > 0 {
            let count = self.quota_2m;
            self.make_room(count);
            quiet("mmap_2m (2M quota return)", unsafe { sys_mmap_2m(self.base, count) });
            quiet("unmap_2m (2M quota return)", retry_lock_order(|| unsafe { sys_unmap_2m(self.base, count) }));
            self.quota_2m = 0;
        }
    }
}

/// Writes the first word of each 4K page of `count` 2 MiB at `va` and reads the last one back.
fn touch_2m(va: usize, count: usize) {
    let pages = count * PAGES_PER_2M;
    for i in 0..pages {
        unsafe { ((va + i * 4096) as *mut u64).write_volatile(PAGE_MAGIC ^ i as u64) };
    }
    let last = va + (pages - 1) * 4096;
    if unsafe { (last as *const u64).read_volatile() } != PAGE_MAGIC ^ (pages - 1) as u64 {
        log::error!("parallel mmap_2m: the page at {:#x} does not hold what was written", last);
        unsafe { sys_debug_exit(1) };
    }
}

/// `try_fund` for 2M quota.
fn try_fund_2m(amount: usize) -> bool {
    let ret = retry_lock_order(|| unsafe { sys_alloc_quota_2m(amount) });
    if error_name(ret) == "ErrorContainerQuotaInsufficient" {
        return false;
    }
    quiet("parallel mmap_2m alloc_quota_2m", ret);
    quiet("parallel mmap_2m alloc_thread_quota_2m", unsafe { sys_alloc_thread_quota_2m(amount) });
    true
}

/// The unmap-size timing (`time_unmapn`): its working set of `UNMAPN_WORKING` 4K pages and the regions
/// its 4K and 2M unmaps take place in, each in a GiB of its own; the unmap counts, the timed rounds per
/// stride and count, and the untimed rounds before them.
const UNMAPN_WORKING_VA: usize = 0xc4_0000_0000;
const UNMAPN_4K_VA: usize = 0xc4_4000_0000;
const UNMAPN_2M_VA: usize = 0xc4_8000_0000;
const UNMAPN_WORKING: usize = 128;
const UNMAPN_COUNTS: [usize; 6] = [1, 2, 4, 8, 16, 32];
const UNMAPN_ROUNDS: usize = 200;
const UNMAPN_WARMUP: usize = 8;

/// Times, on the calling thread, an unmap of n pages of each stride (`unmap_4k` of 4K pages, `unmap_2m`
/// of 2M pages) for each n of `UNMAPN_COUNTS`, and the re-touch of a working set of `UNMAPN_WORKING` 4K
/// pages right after it, which pays for the TLB entries the unmap's flush took away. A round maps n fresh
/// pages, writes each, and writes every page of the working set, untimed; then times the unmap and then
/// the working set's writes. Logs the median TSC cycles of each over `UNMAPN_ROUNDS` rounds.
fn time_unmapn() {
    // mmap_4k needs four 4K quota per page at hand and takes one; mmap_2m needs two 4K quota per page at
    // hand and takes one 2M quota. The unmaps refund the pages to the container, so every round moves
    // what its map takes to the thread, untimed; the 4K slack covers the hands and the page tables.
    fund("unmapn funding", 4 * UNMAPN_WORKING + 64);
    quiet("mmap_4k (unmapn working set)", unsafe { sys_mmap_4k(UNMAPN_WORKING_VA, UNMAPN_WORKING) });
    for (huge, stride) in [(false, "4k"), (true, "2m")] {
        for n in UNMAPN_COUNTS {
            let (mut unmap, mut retouch) = ([0u64; UNMAPN_ROUNDS], [0u64; UNMAPN_ROUNDS]);
            for round in 0..UNMAPN_WARMUP + UNMAPN_ROUNDS {
                let (va, size) = if huge { (UNMAPN_2M_VA, SIZE_2M) } else { (UNMAPN_4K_VA, 4096) };
                if huge {
                    quiet("unmapn alloc_quota_2m", unsafe { sys_alloc_quota_2m(n) });
                    quiet("unmapn alloc_thread_quota_2m", unsafe { sys_alloc_thread_quota_2m(n) });
                    quiet("unmapn mmap_2m", unsafe { sys_mmap_2m(va, n) });
                } else {
                    fund("unmapn funding", n);
                    quiet("unmapn mmap_4k", unsafe { sys_mmap_4k(va, n) });
                }
                for i in 0..n {
                    unsafe { ((va + i * size) as *mut u64).write_volatile(PAGE_MAGIC ^ i as u64) };
                }
                touch_working_set();
                let start = unsafe { core::arch::x86_64::_rdtsc() };
                let ret = if huge { unsafe { sys_unmap_2m(va, n) } } else { unsafe { sys_unmap_4k(va, n) } };
                let unmapped = unsafe { core::arch::x86_64::_rdtsc() };
                touch_working_set();
                let end = unsafe { core::arch::x86_64::_rdtsc() };
                quiet("unmapn unmap", ret);
                if round >= UNMAPN_WARMUP {
                    (unmap[round - UNMAPN_WARMUP], retouch[round - UNMAPN_WARMUP]) = (unmapped - start, end - unmapped);
                }
            }
            unmap.sort_unstable();
            retouch.sort_unstable();
            let (u, r) = (unmap[UNMAPN_ROUNDS / 2], retouch[UNMAPN_ROUNDS / 2]);
            log::info!("unmapn {} n={}: unmap {} TSC cycles, retouch {} TSC cycles", stride, n, u, r);
        }
    }
    quiet("unmap_4k (unmapn working set)", unsafe { sys_unmap_4k(UNMAPN_WORKING_VA, UNMAPN_WORKING) });
}

/// Writes the first word of each page of the unmap-size timing's working set.
fn touch_working_set() {
    for i in 0..UNMAPN_WORKING {
        unsafe { ((UNMAPN_WORKING_VA + i * 4096) as *mut u64).write_volatile(PAGE_MAGIC ^ i as u64) };
    }
}

/// The window of the mmap_2m self-test, in a GiB no other test maps.
const TEST_2M_VA: usize = 0xc3_0000_0000;

/// Functional test of mmap_2m and unmap_2m, skipped while the kernel answers mmap_2m with InvalidSyscall.
/// Without 2M quota mmap_2m fails; over a live 4K page it fails with ErrorVaInUse and unmap_2m of a 4K
/// mapping fails; once that page is unmapped, its window keeps an empty L1 table, which mmap_2m replaces
/// with a 2M leaf; a fresh 4K page and the fresh 2M page read as zeros; the 2M page holds what is written and
/// unmaps. The 2M quota goes back to the container.
fn test_mmap_2m() {
    let ret = unsafe { sys_mmap_2m(TEST_2M_VA, 1) };
    if error_name(ret) == "InvalidSyscall" {
        log::info!("mmap_2m self-test skipped: the kernel does not handle mmap_2m yet");
        return;
    }
    expect_error("mmap_2m without 2M quota", ret, "ErrorNoQuota");
    fund("mmap_2m self-test funding", 16);
    check("alloc_quota_2m (self-test)", unsafe { sys_alloc_quota_2m(1) });
    check("alloc_thread_quota_2m (self-test)", unsafe { sys_alloc_thread_quota_2m(1) });
    let ret = unsafe { sys_mmap_2m(TEST_2M_VA + 4096, 1) };
    log::info!("mmap_2m at an unaligned va -> {} ({})", ret, error_name(ret));
    if !matches!(error_name(ret), "Error" | "InvalidArgument") {
        log::error!("mmap_2m at an unaligned va: expected Error or InvalidArgument");
        unsafe { sys_debug_exit(1) };
    }
    let small = TEST_2M_VA + 5 * 4096;
    check("mmap_4k in the 2M window", unsafe { sys_mmap_4k(small, 1) });
    unsafe { (small as *mut u64).write_volatile(PAGE_MAGIC) };
    expect_error("mmap_2m over a live 4K page", unsafe { sys_mmap_2m(TEST_2M_VA, 1) }, "ErrorVaInUse");
    expect_error("unmap_2m of a 4K mapping", unsafe { sys_unmap_2m(TEST_2M_VA, 1) }, "Error");
    check("unmap_4k in the 2M window", unsafe { sys_unmap_4k(small, 1) });
    check("mmap_4k of a fresh page in the 2M window", unsafe { sys_mmap_4k(small, 1) });
    if unsafe { (small as *const u64).read_volatile() } != 0 {
        log::error!("mmap_4k: the fresh page at {:#x} is not zeroed", small);
        unsafe { sys_debug_exit(1) };
    }
    unsafe { (small as *mut u64).write_volatile(PAGE_MAGIC) };
    check("unmap_4k of the fresh page", unsafe { sys_unmap_4k(small, 1) });
    check("mmap_2m over the emptied L1 table", unsafe { sys_mmap_2m(TEST_2M_VA, 1) });
    if unsafe { (small as *const u64).read_volatile() } != 0 {
        log::error!("mmap_2m: the fresh 2M page is not zeroed at {:#x}", small);
        unsafe { sys_debug_exit(1) };
    }
    touch_2m(TEST_2M_VA, 1);
    if unsafe { (small as *const u64).read_volatile() } != PAGE_MAGIC ^ 5 {
        log::error!("mmap_2m: the 2M page does not hold what was written at {:#x}", small);
        unsafe { sys_debug_exit(1) };
    }
    expect_error("mmap_2m over a live 2M page without quota", unsafe { sys_mmap_2m(TEST_2M_VA, 1) }, "ErrorNoQuota");
    check("unmap_2m", unsafe { sys_unmap_2m(TEST_2M_VA, 1) });
    expect_error("unmap_2m of an unmapped window", unsafe { sys_unmap_2m(TEST_2M_VA, 1) }, "Error");
    log::info!("mmap_2m self-test passed");
}

/// The 1 GiB slot of the mmap_1g self-test and the timing `time_mmap_1g`, each in a GiB no other test maps.
const TEST_1G_VA: usize = 0xc5_0000_0000;
const TIME_1G_VA: usize = 0xc6_0000_0000;
const SIZE_1G: usize = 0x4000_0000;
/// Offsets the mmap_1g self-test reads and writes: the first word, a word in the first 4 KiB, the middle,
/// and the last word of the 1 GiB page.
const TEST_1G_OFFSETS: [usize; 5] = [0, 5 * 4096, SIZE_2M + 8, SIZE_1G / 2, SIZE_1G - 8];

/// Moves one 1G quota from the container through the process to the thread; false when the container
/// has none, which is the case when the boot found no free 1G block (no CPUID pdpe1gb).
fn try_fund_1g(who: &str) -> bool {
    let ret = unsafe { sys_alloc_quota_1g(1) };
    if error_name(ret) == "ErrorContainerQuotaInsufficient" {
        return false;
    }
    quiet(who, ret);
    quiet(who, unsafe { sys_alloc_thread_quota_1g(1) });
    true
}

/// Fails unless every word of `TEST_1G_OFFSETS` in the 1 GiB page at `TEST_1G_VA` reads as `magic` xor
/// its offset, or as 0 when `magic` is 0 (a fresh page).
fn expect_1g_words(what: &str, magic: u64) {
    for off in TEST_1G_OFFSETS {
        let expected = if magic == 0 { 0 } else { magic ^ off as u64 };
        let v = unsafe { ((TEST_1G_VA + off) as *const u64).read_volatile() };
        if v != expected {
            log::error!("mmap_1g: {} at offset {:#x} reads {:#x}, expected {:#x}", what, off, v, expected);
            unsafe { sys_debug_exit(1) };
        }
    }
}

/// Functional test of mmap_1g, unmap_1g, and the 1G quota calls, skipped while the kernel answers mmap_1g
/// with InvalidSyscall or when the boot found no free 1G block. Without 1G quota mmap_1g fails; at an
/// unaligned va it fails; over a live 4K page or a live 2M page in the slot it fails with ErrorVaInUse, and
/// unmap_1g of those fails; once they are unmapped, mmap_1g replaces the slot's emptied tables with a 1G leaf
/// that reads as zeros, holds what is written, refuses a 4K page inside it, and unmaps; mapped again it
/// reads as zeros again without new funding, since unmap_1g refunds the 1G quota to the thread. The 2M and
/// 1G quota stay with the thread.
fn test_mmap_1g() {
    let ret = unsafe { sys_mmap_1g(TEST_1G_VA, 1) };
    if error_name(ret) == "InvalidSyscall" {
        log::info!("mmap_1g self-test skipped: the kernel does not handle mmap_1g yet");
        return;
    }
    expect_error("mmap_1g without 1G quota", ret, "ErrorNoQuota");
    fund("mmap_1g self-test funding", 32);
    if !try_fund_1g("alloc_quota_1g (self-test)") {
        log::info!("mmap_1g self-test skipped: the boot found no free 1G block (no pdpe1gb or VERIFLAT_BOOT_1G_BLOCKS=0)");
        return;
    }
    let ret = unsafe { sys_mmap_1g(TEST_1G_VA + SIZE_2M, 1) };
    log::info!("mmap_1g at an unaligned va -> {} ({})", ret, error_name(ret));
    if !matches!(error_name(ret), "Error" | "InvalidArgument") {
        log::error!("mmap_1g at an unaligned va: expected Error or InvalidArgument");
        unsafe { sys_debug_exit(1) };
    }
    let small = TEST_1G_VA + 5 * 4096;
    check("mmap_4k in the 1G slot", unsafe { sys_mmap_4k(small, 1) });
    unsafe { (small as *mut u64).write_volatile(PAGE_MAGIC) };
    expect_error("mmap_1g over a live 4K page", unsafe { sys_mmap_1g(TEST_1G_VA, 1) }, "ErrorVaInUse");
    expect_error("unmap_1g of a 4K mapping", unsafe { sys_unmap_1g(TEST_1G_VA, 1) }, "Error");
    check("unmap_4k in the 1G slot", unsafe { sys_unmap_4k(small, 1) });
    let huge = TEST_1G_VA + 3 * SIZE_2M;
    check("alloc_quota_2m (1G self-test)", unsafe { sys_alloc_quota_2m(1) });
    check("alloc_thread_quota_2m (1G self-test)", unsafe { sys_alloc_thread_quota_2m(1) });
    check("mmap_2m in the 1G slot", unsafe { sys_mmap_2m(huge, 1) });
    unsafe { (huge as *mut u64).write_volatile(PAGE_MAGIC) };
    expect_error("mmap_1g over a live 2M page", unsafe { sys_mmap_1g(TEST_1G_VA, 1) }, "ErrorVaInUse");
    expect_error("unmap_1g of a 2M mapping", unsafe { sys_unmap_1g(TEST_1G_VA, 1) }, "Error");
    check("unmap_2m in the 1G slot", unsafe { sys_unmap_2m(huge, 1) });
    check("mmap_1g over the emptied tables", unsafe { sys_mmap_1g(TEST_1G_VA, 1) });
    expect_1g_words("the fresh 1G page", 0);
    for off in TEST_1G_OFFSETS {
        unsafe { ((TEST_1G_VA + off) as *mut u64).write_volatile(PAGE_MAGIC ^ off as u64) };
    }
    expect_1g_words("the written 1G page", PAGE_MAGIC);
    expect_error("mmap_1g over a live 1G page without quota", unsafe { sys_mmap_1g(TEST_1G_VA, 1) }, "ErrorNoQuota");
    expect_error("mmap_4k inside a live 1G page", unsafe { sys_mmap_4k(small, 1) }, "ErrorVaInUse");
    check("unmap_1g", unsafe { sys_unmap_1g(TEST_1G_VA, 1) });
    expect_error("unmap_1g of an unmapped slot", unsafe { sys_unmap_1g(TEST_1G_VA, 1) }, "Error");
    check("mmap_1g again", unsafe { sys_mmap_1g(TEST_1G_VA, 1) });
    expect_1g_words("the 1G page mapped again", 0);
    check("unmap_1g again", unsafe { sys_unmap_1g(TEST_1G_VA, 1) });
    log::info!("mmap_1g self-test passed");
}

/// Rounds of the mmap_1g timing (`time_mmap_1g`) and the untimed rounds before them.
const MMAP1G_ROUNDS: usize = 9;
const MMAP1G_WARMUP: usize = 1;

/// Times, on the calling thread, `mmap_1g` of one page alone and `mmap_1g` followed by `unmap_1g`, which
/// both include the zeroing of the 1 GiB page inside the leaf step; logs the median TSC cycles of the map,
/// the unmap, and their sum over `MMAP1G_ROUNDS` rounds. The 1G quota is funded once: each unmap refunds it
/// to the thread.
fn time_mmap_1g() {
    fund("mmap1g funding", 16);
    if !try_fund_1g("mmap1g alloc_quota_1g") {
        log::info!("mmap1g timing skipped: the boot found no free 1G block");
        return;
    }
    let (mut map, mut unmap, mut both) = ([0u64; MMAP1G_ROUNDS], [0u64; MMAP1G_ROUNDS], [0u64; MMAP1G_ROUNDS]);
    for round in 0..MMAP1G_WARMUP + MMAP1G_ROUNDS {
        let start = unsafe { core::arch::x86_64::_rdtsc() };
        let ret = unsafe { sys_mmap_1g(TIME_1G_VA, 1) };
        let mapped = unsafe { core::arch::x86_64::_rdtsc() };
        quiet("mmap1g mmap_1g", ret);
        unsafe { (TIME_1G_VA as *mut u64).write_volatile(PAGE_MAGIC) };
        let unmap_start = unsafe { core::arch::x86_64::_rdtsc() };
        let ret = unsafe { sys_unmap_1g(TIME_1G_VA, 1) };
        let end = unsafe { core::arch::x86_64::_rdtsc() };
        quiet("mmap1g unmap_1g", ret);
        if round >= MMAP1G_WARMUP {
            let i = round - MMAP1G_WARMUP;
            (map[i], unmap[i], both[i]) = (mapped - start, end - unmap_start, mapped - start + end - unmap_start);
        }
    }
    map.sort_unstable();
    unmap.sort_unstable();
    both.sort_unstable();
    let mid = MMAP1G_ROUNDS / 2;
    log::info!("mmap1g: mmap_1g {} TSC cycles, unmap_1g {} TSC cycles, mmap_1g+unmap_1g {} TSC cycles (median of {}, min {}, max {})",
        map[mid], unmap[mid], both[mid], MMAP1G_ROUNDS, both[0], both[MMAP1G_ROUNDS - 1]);
}

// ---- 8b. faults in ring 3 ----

/// dom0's descriptor for the endpoint the faulting threads hold in descriptor 0.
const FAULT_ENDPOINT: usize = 9;
/// Unmapped in dom0 throughout: the page-faulting thread reads it.
const FAULT_VA: usize = TEST_VA + 0x30_0000;
/// Shared by the faulting threads, one at a time.
static mut FAULT_STACK: [u8; 64 * 1024] = [0; 64 * 1024];

/// Serves one call on descriptor 0, then executes `ud2`: the kernel ends the thread as if it had
/// called `thread_exit`, which fails that call with ErrorIpcCalleeExited.
extern "C" fn invalid_opcode_thread() -> ! {
    quiet("invalid-opcode thread receive_call", unsafe { sys_receive_call(0) });
    unsafe { core::arch::asm!("ud2", options(noreturn)) }
}

/// `invalid_opcode_thread` with a read of an unmapped page in place of `ud2`.
extern "C" fn page_fault_thread() -> ! {
    quiet("page-fault thread receive_call", unsafe { sys_receive_call(0) });
    let value = unsafe { (FAULT_VA as *const u64).read_volatile() };
    log::error!("the page-fault thread read {:#x} at unmapped {:#x}", value, FAULT_VA);
    unsafe { sys_debug_exit(1) }
}

/// A thread that executes `ud2` and one that reads an unmapped page end without taking the machine
/// down: each fails dom0's call with ErrorIpcCalleeExited, and no thread receives on their endpoint
/// afterwards.
fn test_user_faults() {
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(3) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(3) });
    check("new_endpoint (faulting threads)", unsafe { sys_new_endpoint(FAULT_ENDPOINT) });
    let sp = stack_top(&raw const FAULT_STACK);
    let threads: [(&str, &str, extern "C" fn() -> !); 2] = [
        ("new_thread_with_endpoint (ud2)", "call to the ud2 thread", invalid_opcode_thread),
        ("new_thread_with_endpoint (unmapped read)", "call to the unmapped-read thread", page_fault_thread),
    ];
    for (create, call, thread) in threads {
        check(create, unsafe { sys_new_thread_with_endpoint(FAULT_ENDPOINT, entry(thread), sp, false) });
        expect_error(call, unsafe { sys_call(FAULT_ENDPOINT) }, "ErrorIpcCalleeExited");
        expect_error("send_empty_no_block after the fault", unsafe { sys_send_empty_no_block(FAULT_ENDPOINT) }, "ErrorIpcNoPeer");
    }
    log::info!("faulting threads exited; the suite continues");
}

// ---- 9. kill_process ----

/// Set once dom0 retires its helper threads: each then serves one call and exits.
static RETIRE: AtomicBool = AtomicBool::new(false);
/// Helper threads that `retire_when_asked` on the root endpoint, and on dom0's new endpoint.
const ROOT_ENDPOINT_HELPERS: usize = 4;

/// dom0's descriptor for the kill endpoint. Every thread of the kill tests holds it in descriptor 0.
const KILL_ENDPOINT: usize = 4;
/// Where the processes of the kill tests map their own pages.
const KILL_VA: usize = TEST_VA;
const VICTIM_PAGES: usize = 4;
const GRANDCHILD_PAGES: usize = 3;
const ZOMBIE_PAGES: usize = 2;
/// Kills of a child spinning on the other CPU of dom0's container.
const RUNNING_TO_IDLE_ROUNDS: usize = 8;
/// Rounds of the kill loop. Each round kills two live processes and reaps two zombies, so a reclaim that
/// leaked the PCIDs of the live ones would exhaust the container's `PCID_MAX` (4096) before the end.
const KILL_ROUNDS: usize = 2100;
/// TSC cycles a killed process's threads must stay silent.
const FROZEN_CYCLES: u64 = 2_000_000;

static mut DRIVER_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut VICTIM_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut ZOMBIE_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut GRANDCHILD_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut GRANDCHILD_BEAT_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut CALLER_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut RECEIVER_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut VICTIM_BEAT_STACK: [u8; 16 * 1024] = [0; 16 * 1024];
static mut SPIN_CHILD_STACK: [u8; 16 * 1024] = [0; 16 * 1024];

/// The spinning child's CPU and progress.
static SPIN_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
static SPIN_BEAT: AtomicUsize = AtomicUsize::new(0);

/// The round of the kill loop; bit 0 gives the victim an IOMMU table, bit 1 the grandchild, bit 2
/// the zombie.
static KILL_ROUND: AtomicUsize = AtomicUsize::new(0);
/// One plus the container quota the victim drained before the kill; 0 until then.
static VICTIM_DRAINED: AtomicUsize = AtomicUsize::new(0);
/// One plus its own process's quota the kill driver drained after the kill; 0 until then.
static DRIVER_DRAINED: AtomicUsize = AtomicUsize::new(0);
static GRANDCHILD_READY: AtomicBool = AtomicBool::new(false);
static CALL_TAKEN: AtomicBool = AtomicBool::new(false);
static RECEIVER_ARMED: AtomicBool = AtomicBool::new(false);
/// Bumped by every yielding thread of the victim's subtree.
static HEARTBEAT: AtomicUsize = AtomicUsize::new(0);

/// dom0's loaded image as `(start, pages)`; every child process shares it.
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

/// `expect_error` without the success log, for the kill loop.
fn expect_quiet(name: &str, ret: isize, expected: &str) {
    if error_name(ret) != expected {
        log::error!("{} -> {} ({}): expected {}", name, ret, error_name(ret), expected);
        unsafe { sys_debug_exit(1) };
    }
}

/// `wait_for` that yields between checks, for waits on threads that may share this CPU.
fn wait_yield(what: &str, done: impl Fn() -> bool) {
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while !done() {
        if unsafe { core::arch::x86_64::_rdtsc() } - start > WAIT_LIMIT {
            log::error!("timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
        unsafe { sys_schedule() };
    }
}

fn exit_thread(who: &str) -> ! {
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    log::error!("{} thread_exit returned {} ({})", who, ret, error_name(ret));
    unsafe { sys_debug_exit(1) }
}

/// Tail of a helper thread holding an endpoint in descriptor 0: yields until dom0 retires the
/// helpers, then serves one call and exits, which fails that call with ErrorIpcCalleeExited.
fn retire_when_asked() -> ! {
    while !RETIRE.load(Ordering::SeqCst) {
        note_cpu();
        unsafe { sys_schedule() };
    }
    quiet("retiring helper receive_call", unsafe { sys_receive_call(0) });
    exit_thread("retiring helper")
}

/// Moves a whole quota to the caller with `alloc`, largest power of two first, and returns the
/// amount. Each refused amount must fail with `shortfall`; the last, 1, leaves nothing behind.
fn drain(name: &str, alloc: unsafe fn(usize) -> isize, shortfall: &str) -> usize {
    let mut total = 0;
    for bit in (0..31).rev() {
        let ret = unsafe { alloc(1 << bit) };
        if ret >= 0 {
            total += 1 << bit;
        } else {
            expect_quiet(name, ret, shortfall);
        }
    }
    total
}

/// Funds the calling thread with `amount` of 4K quota through its process.
fn fund(who: &str, amount: usize) {
    quiet(who, unsafe { sys_alloc_quota_4k(amount) });
    quiet(who, unsafe { sys_alloc_thread_quota_4k(amount) });
}

/// Maps `count` pages at `KILL_VA` in the calling process and checks that they hold what is written.
fn map_and_touch(who: &str, count: usize) {
    quiet(who, unsafe { sys_mmap_4k(KILL_VA, count) });
    for i in 0..count {
        let p = (KILL_VA + i * 4096) as *mut u64;
        unsafe { p.write_volatile(PAGE_MAGIC ^ i as u64) };
        if unsafe { p.read_volatile() } != PAGE_MAGIC ^ i as u64 {
            log::error!("{}: page {} at {:#x} does not hold what was written", who, i, KILL_VA);
            unsafe { sys_debug_exit(1) };
        }
    }
}

/// Fails unless `beat` stays put across two yields and `FROZEN_CYCLES`: no thread of a killed
/// process runs any more, here or on the other CPU.
fn expect_frozen(what: &str, beat: &AtomicUsize) {
    let before = beat.load(Ordering::SeqCst);
    for _ in 0..2 {
        unsafe { sys_schedule() };
    }
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    while unsafe { core::arch::x86_64::_rdtsc() } - start < FROZEN_CYCLES {
        core::hint::spin_loop();
    }
    let after = beat.load(Ordering::SeqCst);
    if after != before {
        log::error!("{} still runs after the kill: {} -> {}", what, before, after);
        unsafe { sys_debug_exit(1) };
    }
}

/// Yields forever, bumping `HEARTBEAT`: a thread the kill must stop.
extern "C" fn beat_forever() -> ! {
    loop {
        HEARTBEAT.fetch_add(1, Ordering::SeqCst);
        unsafe { sys_schedule() };
    }
}

/// First thread of a child that spins without syscalls, so a kill finds it running.
extern "C" fn spin_child() -> ! {
    loop {
        SPIN_CPU.store(current_cpu(), Ordering::SeqCst);
        SPIN_BEAT.fetch_add(1, Ordering::SeqCst);
    }
}

/// The only thread of a child that becomes a zombie: maps pages, then exits while serving one call
/// on descriptor 0, which fails that call with ErrorIpcCalleeExited. Its process stays a zombie
/// until a kill reaps it.
extern "C" fn zombie_main() -> ! {
    fund("zombie funding", 4 * ZOMBIE_PAGES);
    map_and_touch("zombie mmap_4k", ZOMBIE_PAGES);
    quiet("zombie receive_call", unsafe { sys_receive_call(0) });
    exit_thread("zombie")
}

/// First thread of the grandchild: maps pages and starts a second thread; both yield until killed.
extern "C" fn grandchild_main() -> ! {
    fund("grandchild funding", 4 * GRANDCHILD_PAGES + 1);
    map_and_touch("grandchild mmap_4k", GRANDCHILD_PAGES);
    quiet("grandchild new_thread", unsafe { sys_new_thread(entry(beat_forever), stack_top(&raw const GRANDCHILD_BEAT_STACK), false) });
    GRANDCHILD_READY.store(true, Ordering::SeqCst);
    beat_forever()
}

/// A victim thread calling the kill driver, which takes the call and never replies: the kill turns
/// it into a dangling thread waiting for the reply.
extern "C" fn victim_caller() -> ! {
    let ret = unsafe { sys_call(0) };
    log::error!("the victim's call returned {} ({})", ret, error_name(ret));
    unsafe { sys_debug_exit(1) }
}

/// A victim thread that waits on the kill endpoint once the driver took the caller's call.
extern "C" fn victim_receiver() -> ! {
    wait_yield("the driver to take the victim's call", || CALL_TAKEN.load(Ordering::SeqCst));
    RECEIVER_ARMED.store(true, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    log::error!("the victim's receive_empty returned {} ({})", ret, error_name(ret));
    unsafe { sys_debug_exit(1) }
}

/// First thread of the victim, a child of the kill driver holding the kill endpoint in descriptor 0. It maps
/// pages, creates a child that becomes a zombie, a grandchild with two threads, a caller, a
/// receiver, and a yielding thread, then drains its container's quota into the victim, so the
/// leak check sees it only if the kill returns it.
extern "C" fn victim_main() -> ! {
    let round = KILL_ROUND.load(Ordering::SeqCst);
    let (image, pages) = image_range();
    fund("victim funding", 4 * VICTIM_PAGES + 2 * (6 + 3 * pages) + 3);
    map_and_touch("victim mmap_4k", VICTIM_PAGES);
    let (ip, sp) = (entry(zombie_main), stack_top(&raw const ZOMBIE_STACK));
    let ret = if round & 4 != 0 {
        unsafe { sys_new_process_with_iommu_and_endpoint(image, pages, 0, ip, sp, false) }
    } else {
        unsafe { sys_new_process_with_endpoint(image, pages, 0, ip, sp, false) }
    };
    quiet("victim new_process (zombie)", ret);
    expect_quiet("victim call to the exiting zombie thread", unsafe { sys_call(0) }, "ErrorIpcCalleeExited");
    let (ip, sp) = (entry(grandchild_main), stack_top(&raw const GRANDCHILD_STACK));
    let ret = if round & 2 != 0 {
        unsafe { sys_new_process_with_iommu_and_endpoint(image, pages, 0, ip, sp, false) }
    } else {
        unsafe { sys_new_process(image, pages, ip, sp, false) }
    };
    quiet("victim new_process (grandchild)", ret);
    wait_yield("the grandchild", || GRANDCHILD_READY.load(Ordering::SeqCst));
    quiet("victim new_thread (caller)", unsafe { sys_new_thread_with_endpoint(0, entry(victim_caller), stack_top(&raw const CALLER_STACK), false) });
    quiet("victim new_thread (receiver)", unsafe { sys_new_thread_with_endpoint(0, entry(victim_receiver), stack_top(&raw const RECEIVER_STACK), false) });
    quiet("victim new_thread (beat)", unsafe { sys_new_thread(entry(beat_forever), stack_top(&raw const VICTIM_BEAT_STACK), false) });
    // The zombie's exit holds the container until it has returned the zombie's quota, and every
    // alloc_quota_4k waits for that lock, so the drain sees the container settled.
    let drained = drain("victim alloc_quota_4k", sys_alloc_quota_4k, "ErrorContainerQuotaInsufficient");
    VICTIM_DRAINED.store(drained + 1, Ordering::SeqCst);
    beat_forever()
}

/// Kill driver of one round, the only thread of a child process of dom0 holding the kill endpoint in
/// descriptor 0: creates the victim, takes the victim's call, kills the victim's subtree, which returns
/// the subtree's quota to the driver's process, checks what the kill left behind, drains its process's
/// quota, and exits serving dom0's call. The exit of its process's last thread returns its quota to the
/// container, where the next victim drains it, and dom0 reaps the zombie driver.
extern "C" fn kill_driver() -> ! {
    let round = KILL_ROUND.load(Ordering::SeqCst);
    let (image, pages) = image_range();
    fund("driver funding", 6 + 3 * pages);
    let (ip, sp) = (entry(victim_main), stack_top(&raw const VICTIM_STACK));
    let ret = if round & 1 != 0 {
        unsafe { sys_new_process_with_iommu_and_endpoint(image, pages, 0, ip, sp, false) }
    } else {
        unsafe { sys_new_process_with_endpoint(image, pages, 0, ip, sp, false) }
    };
    quiet("driver new_process (victim)", ret);
    wait_yield("the victim to drain the container", || VICTIM_DRAINED.load(Ordering::SeqCst) != 0);
    quiet("driver receive_call (victim)", unsafe { sys_receive_call(0) });
    CALL_TAKEN.store(true, Ordering::SeqCst);
    wait_yield("the victim's receiver", || RECEIVER_ARMED.load(Ordering::SeqCst));
    // Lets the receiver block on the kill endpoint.
    for _ in 0..4 {
        unsafe { sys_schedule() };
    }
    quiet("driver kill_process", unsafe { sys_kill_process(0) });
    expect_quiet("driver kill_process again", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");
    expect_frozen("the victim's subtree", &HEARTBEAT);
    expect_quiet("driver reply_and_receive to the killed caller", unsafe { sys_reply_and_receive(0) }, "ErrorIpcCallerKilled");
    expect_quiet("driver send_empty_no_block after the kill", unsafe { sys_send_empty_no_block(0) }, "ErrorIpcNoPeer");
    let drained = drain("driver alloc_thread_quota_4k", sys_alloc_thread_quota_4k, "ErrorNoQuota");
    DRIVER_DRAINED.store(drained + 1, Ordering::SeqCst);
    quiet("driver receive_call (dom0)", unsafe { sys_receive_call(0) });
    exit_thread("kill driver")
}

/// Phase 9. (a) dom0's three children: the IOMMU child's DMA function becomes unowned and detached,
/// and dom0 claims it again; a zombie child is reaped. (b) The helper threads exit, so dom0's other
/// CPU idles. (c) Children spinning on that CPU are killed through running-to-idle IPIs. (d) The kill
/// loop: each round a fresh driver process kills a victim subtree with every thread state, a zombie,
/// and a grandchild, and returns the subtree's quota, the victim's drain of the container included, to
/// the driver's process. The driver's exit returns its quota to the container, so the container quota
/// that each victim drains must grow by exactly the driver's thread page per round. dom0 reaps the
/// zombie driver, which must return the same quota to dom0's process each round.
fn test_kill_process(image: usize, pages: usize) {
    let (bus, dev, fun) = dma_bdf();
    let has_dma_device = HAS_DMA_DEVICE.load(Ordering::SeqCst);
    expect_error("kill_process past the children", unsafe { sys_kill_process(3) }, "ErrorInvalidChild");
    if has_dma_device {
        expect_error("pci_attach_dma before the kill", unsafe { sys_pci_attach_dma(bus, dev, fun) }, "ErrorPciOwnerMismatch");
    }
    check("kill_process(0) (IOMMU child)", unsafe { sys_kill_process(0) });
    if has_dma_device {
        expect_dma_fault("after the kill", FAULT_CONTEXT_NOT_PRESENT);
        expect_error("pci_attach_dma of the unowned function", unsafe { sys_pci_attach_dma(bus, dev, fun) }, "ErrorPciOwnerMismatch");
        check("pci_claim of the released function", unsafe { sys_pci_claim(bus, dev, fun) });
        check("pci_attach_dma of the reclaimed function", unsafe { sys_pci_attach_dma(bus, dev, fun) });
        expect_dma_fault("after dom0 attached it again", FAULT_READ_NOT_PRESENT);
    } else {
        log::info!("DMA checks of the kill skipped: no DMA test device");
    }
    check("kill_process(1) (peer child)", unsafe { sys_kill_process(1) });
    check("kill_process(0) (plain child)", unsafe { sys_kill_process(0) });
    expect_error("kill_process(0) without children", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");
    expect_error("kill_process(usize::MAX)", unsafe { sys_kill_process(usize::MAX) }, "ErrorInvalidChild");

    let cost = 4 + 3 * pages;
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(1 + cost) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(1 + cost) });
    check("new_endpoint (kill)", unsafe { sys_new_endpoint(KILL_ENDPOINT) });
    let sp = stack_top(&raw const ZOMBIE_STACK);
    check("new_process_with_endpoint (zombie)", unsafe { sys_new_process_with_endpoint(image, pages, KILL_ENDPOINT, entry(zombie_main), sp, false) });
    expect_error("call to the exiting zombie thread", unsafe { sys_call(KILL_ENDPOINT) }, "ErrorIpcCalleeExited");
    check("kill_process(0) (zombie)", unsafe { sys_kill_process(0) });
    expect_error("kill_process(0) after the zombie", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");

    RETIRE.store(true, Ordering::SeqCst);
    for _ in 0..ROOT_ENDPOINT_HELPERS {
        expect_error("call to retire a helper", unsafe { sys_call(ENDPOINT) }, "ErrorIpcCalleeExited");
    }
    expect_error("call to retire the endpoint thread", unsafe { sys_call(NEW_ENDPOINT) }, "ErrorIpcCalleeExited");

    let sp = stack_top(&raw const SPIN_CHILD_STACK);
    for _ in 0..RUNNING_TO_IDLE_ROUNDS {
        fund("alloc_quota_4k (spinning child)", cost);
        SPIN_CPU.store(usize::MAX, Ordering::SeqCst);
        SPIN_BEAT.store(0, Ordering::SeqCst);
        quiet("new_process (spinning child)", unsafe { sys_new_process(image, pages, entry(spin_child), sp, false) });
        wait_for("the spinning child on the other CPU", || {
            let cpu = SPIN_CPU.load(Ordering::SeqCst);
            cpu != usize::MAX && cpu != current_cpu()
        });
        quiet("kill_process (spinning child)", unsafe { sys_kill_process(0) });
        expect_frozen("the spinning child", &SPIN_BEAT);
    }
    expect_error("kill_process(0) after the running-to-idle IPIs", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");
    log::info!("killed a child running on the other CPU {} times", RUNNING_TO_IDLE_ROUNDS);

    // dom0's thread pays each driver's creation, the reap of the driver returns all but its thread page
    // to dom0's process, and dom0 moves that back to its thread. The first move also takes what the
    // kills above returned to dom0's process.
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(6 + 3 * pages + KILL_ROUNDS) });
    drain("alloc_thread_quota_4k (kill drivers)", sys_alloc_thread_quota_4k, "ErrorNoQuota");
    let sp = stack_top(&raw const DRIVER_STACK);
    let (mut first, mut first_reaped) = (0, 0);
    for round in 0..KILL_ROUNDS {
        KILL_ROUND.store(round, Ordering::SeqCst);
        VICTIM_DRAINED.store(0, Ordering::SeqCst);
        DRIVER_DRAINED.store(0, Ordering::SeqCst);
        for flag in [&GRANDCHILD_READY, &CALL_TAKEN, &RECEIVER_ARMED] {
            flag.store(false, Ordering::SeqCst);
        }
        let ret = unsafe { sys_new_process_with_endpoint(image, pages, KILL_ENDPOINT, entry(kill_driver), sp, false) };
        quiet("new_process_with_endpoint (kill driver)", ret);
        wait_yield("the kill driver", || DRIVER_DRAINED.load(Ordering::SeqCst) != 0);
        // The victim drained the container, which holds all free quota after the previous driver's exit;
        // the kill returned that with the rest of the victim's quota to the driver's process.
        let (free, killed) = (VICTIM_DRAINED.load(Ordering::SeqCst) - 1, DRIVER_DRAINED.load(Ordering::SeqCst) - 1);
        if killed <= free {
            log::error!("kill round {}: the kill returned {} 4K quota to the driver's process, the victim held {}", round, killed, free);
            unsafe { sys_debug_exit(1) };
        }
        // Each round moves one page of dom0's thread quota into the driver's thread, whose exit
        // returns it to the container.
        if round == 0 {
            first = free;
        } else if free != first + round {
            log::error!("kill round {}: {} free 4K quota, expected {}", round, free, first + round);
            unsafe { sys_debug_exit(1) };
        }
        expect_quiet("call to the exiting kill driver", unsafe { sys_call(KILL_ENDPOINT) }, "ErrorIpcCalleeExited");
        quiet("kill_process(0) (zombie kill driver)", unsafe { sys_kill_process(0) });
        let reaped = drain("alloc_thread_quota_4k (reaped kill driver)", sys_alloc_thread_quota_4k, "ErrorNoQuota");
        if round == 0 {
            first_reaped = reaped;
        } else if reaped != first_reaped {
            log::error!("kill round {}: the driver's reap returned {} 4K quota to dom0's process, expected {}", round, reaped, first_reaped);
            unsafe { sys_debug_exit(1) };
        }
        if (round + 1) % 256 == 0 {
            log::info!("kill round {}: {} free 4K quota", round + 1, free);
        }
    }
    expect_error("kill_process(0) after the kill loop", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");
    log::info!(
        "kill loop: {} rounds, free 4K quota {} -> {} with no leak, {} returned to dom0's process by each driver's reap",
        KILL_ROUNDS, first, first + KILL_ROUNDS - 1, first_reaped
    );
}

/// Opt-in device-to-RAM regression. No debug hook changes page-table permissions or skips flushes.
fn test_dma_write_revocation() {
    const VA: usize = 0xc9_0000_0000;
    const IOVA: usize = 0x80_0010_0000;
    const PAYLOAD: u64 = 0xd4a0_52ef_ba71_903c;
    const SENTINEL: u64 = 0x6981_45ce_072b_fad3;
    const FAULT_WRITE_PERMISSION: isize = 5;
    fn fill(va: usize, value: u64) {
        for i in 0..512 { unsafe { ((va + 8 * i) as *mut u64).write_volatile(value) }; }
    }
    fn contents(va: usize, first: u64, rest: u64) {
        for i in 0..512 {
            let actual = unsafe { ((va + 8 * i) as *const u64).read_volatile() };
            let expected = if i == 0 { first } else { rest };
            if actual != expected {
                log::error!("DMA page word {}: {:#x}, expected {:#x}", i, actual, expected);
                unsafe { sys_debug_exit(1) };
            }
        }
    }
    fn write_probe(when: &str, expected: isize) {
        let reason = unsafe { sys_debug_dma_write_probe() };
        log::info!("DMA device->RAM {} completed, fault reason {} (expected {})", when, reason, expected);
        if reason != expected { unsafe { sys_debug_exit(1) }; }
    }
    let bdf = unsafe { sys_debug_dma_device() };
    if bdf < 0 {
        log::info!("DMA write regression skipped: no DMA test device");
        return;
    }
    DMA_BDF.store(bdf as usize, Ordering::SeqCst);
    HAS_DMA_DEVICE.store(true, Ordering::SeqCst);
    let (bus, dev, fun) = dma_bdf();
    write_probe("before attach", FAULT_CONTEXT_NOT_PRESENT);
    check("DMA write claim", unsafe { sys_pci_claim(bus, dev, fun) });
    check("DMA write attach", unsafe { sys_pci_attach_dma(bus, dev, fun) });
    write_probe("before map", FAULT_WRITE_PERMISSION);
    fund("DMA write mapping quota", 128);
    check("DMA write CPU map", unsafe { sys_mmap_4k(VA, 1) });
    fill(VA, SENTINEL);
    unsafe { (VA as *mut u64).write_volatile(PAYLOAD) };
    check("DMA write IOMMU map", unsafe { sys_iommu_map_4k(VA, IOVA, 1) });
    expect_dma_fault("seed EDU buffer from mapped RAM", 0);
    fill(VA, SENTINEL);
    write_probe("mapped RW", 0);
    contents(VA, PAYLOAD, SENTINEL);
    check("DMA write unmap and synchronous IOTLB flush", unsafe { sys_iommu_unmap_4k(IOVA, 1) });
    fill(VA, SENTINEL);
    write_probe("after unmap/flush, original page retained", FAULT_WRITE_PERMISSION);
    contents(VA, SENTINEL, SENTINEL);
    check("DMA write release original CPU page", unsafe { sys_unmap_4k(VA, 1) });
    check("DMA write allocate replacement CPU page", unsafe { sys_mmap_4k(VA, 1) });
    fill(VA, SENTINEL);
    write_probe("after CPU reclaim/reallocation", FAULT_WRITE_PERMISSION);
    contents(VA, SENTINEL, SENTINEL);
    log::info!("DMA replacement contents preserved; physical-page reuse is not observable through this ABI");
    check("DMA write IOMMU remap", unsafe { sys_iommu_map_4k(VA, IOVA, 1) });
    write_probe("after remap", 0);
    contents(VA, PAYLOAD, SENTINEL);

    // Sending the function invalidates its old context even while its old IOVA remains mapped.
    let (image, pages) = image_range();
    fund("DMA write child quota", 6 + 3 * pages);
    let sp = (&raw const CHILD_STACK) as usize + 64 * 1024 - 8;
    check("DMA write child", unsafe {
        sys_new_process_with_iommu_and_endpoint(image, pages, ENDPOINT, child_process as *const () as usize, sp, false)
    });
    check("DMA write transfer/detach", unsafe { sys_send_pci(ENDPOINT, bus, dev, fun) });
    fill(VA, SENTINEL);
    write_probe("after detach by transfer", FAULT_CONTEXT_NOT_PRESENT);
    contents(VA, SENTINEL, SENTINEL);
    CHILD_MAY_ATTACH.store(true, Ordering::SeqCst);
    wait_for("DMA write child attach", || CHILD_ATTACHED.load(Ordering::SeqCst));
    write_probe("after rebind to empty child domain", FAULT_WRITE_PERMISSION);
    contents(VA, SENTINEL, SENTINEL);
    log::info!("DMA write regression passed; RO hardware case unavailable: public mmap ABI creates RW mappings only");
}

/// Exercises the free-page conversion ABI with two boot-provided 2M blocks.
fn test_split_2m() {
    const HUGE_VA: usize = 0xc7_0000_0000;
    const SMALL_VA: usize = 0xc8_0000_0000;
    fn count(name: &str, ret: isize, expected: usize) {
        let actual = check(name, ret);
        if actual != expected {
            log::error!("{}: expected {}, got {}", name, expected, actual);
            unsafe { sys_debug_exit(1) };
        }
    }
    count("split_2m zero", unsafe { sys_split_2m(0) }, 0);
    expect_error("split_2m overflow", unsafe { sys_split_2m(usize::MAX) }, "Error");
    expect_error("split_2m no quota", unsafe { sys_split_2m(1) }, "ErrorNoQuota");
    check("split pool funding", unsafe { sys_alloc_quota_2m(2) });
    check("split thread funding", unsafe { sys_alloc_thread_quota_2m(2) });
    expect_error("split_2m insufficient requested quota", unsafe { sys_split_2m(3) }, "ErrorNoQuota");
    count("split_2m boot pool", unsafe { sys_split_2m(1) }, 1);
    count("merge_2m round trip", unsafe { sys_merge_2m(1) }, 1);
    fund("split test page-table quota", 64);
    count("split prepare cache-only map", unsafe { sys_mmap_2m(HUGE_VA, 2) }, 0);
    count("split prepare cache-only unmap", unsafe { sys_unmap_2m(HUGE_VA, 2) }, 0);
    check("split cache funding", unsafe { sys_alloc_quota_2m(2) });
    check("split cache thread funding", unsafe { sys_alloc_thread_quota_2m(2) });
    count("split_2m cache-only below batch", unsafe { sys_split_2m(2) }, 2);
    expect_error("split_2m exhausted thread quota", unsafe { sys_split_2m(1) }, "ErrorNoQuota");
    count("split_2m zero after exhaustion", unsafe { sys_split_2m(0) }, 0);
    count("merge_2m prepare mixed sources", unsafe { sys_merge_2m(2) }, 2);
    count("split prepare mixed map", unsafe { sys_mmap_2m(HUGE_VA, 1) }, 0);
    count("split prepare mixed unmap", unsafe { sys_unmap_2m(HUGE_VA, 1) }, 0);
    check("split mixed funding", unsafe { sys_alloc_quota_2m(1) });
    check("split mixed thread funding", unsafe { sys_alloc_thread_quota_2m(1) });
    count("split_2m mixed cache and pool", unsafe { sys_split_2m(2) }, 2);
    fund("split resulting 4K allocation quota", 8192);
    count("split resulting 4K allocation", unsafe { sys_mmap_4k(SMALL_VA, 2048) }, 0);
    for i in 0..2048 {
        let pointer = (SMALL_VA + i * 4096) as *mut u64;
        unsafe { pointer.write_volatile(PAGE_MAGIC ^ i as u64) };
    }
    for i in 0..2048 {
        let actual = unsafe { ((SMALL_VA + i * 4096) as *const u64).read_volatile() };
        if actual != PAGE_MAGIC ^ i as u64 {
            log::error!("split resulting 4K page {} did not retain its contents", i);
            unsafe { sys_debug_exit(1) };
        }
    }
    count("split resulting 4K unmap", unsafe { sys_unmap_4k(SMALL_VA, 2048) }, 0);
    log::info!("split_2m syscall 54 integration tests passed");
}

/// Checks every byte via aligned words before dirtying and remapping each supported page size.
fn test_page_zeroing() {
    const VA: usize = 0xc9_0000_0000;
    fund("zero test page-table and 4K quota", 128);
    for size in [4096usize, 2 * 1024 * 1024, 1024 * 1024 * 1024] {
        for cycle in 0..2 {
            unsafe {
                if size == 4096 {
                    if cycle != 0 { fund("zero test remap 4K quota", 16); }
                    check("zero test mmap 4K", sys_mmap_4k(VA, 1));
                } else if size == 2 * 1024 * 1024 {
                    check("zero test fund 2M", sys_alloc_quota_2m(1));
                    check("zero test thread 2M", sys_alloc_thread_quota_2m(1));
                    check("zero test mmap 2M", sys_mmap_2m(VA, 1));
                } else {
                    check("zero test fund 1G", sys_alloc_quota_1g(1));
                    check("zero test thread 1G", sys_alloc_thread_quota_1g(1));
                    check("zero test mmap 1G", sys_mmap_1g(VA, 1));
                }
                for offset in (0..size).step_by(8) {
                    let pointer = (VA + offset) as *mut u64;
                    if pointer.read_volatile() != 0 {
                        log::error!("zero test: size {} cycle {} offset {} is nonzero", size, cycle, offset);
                        sys_debug_exit(1);
                    }
                    pointer.write_volatile(PAGE_MAGIC ^ offset as u64);
                }
                for offset in (0..size).step_by(8) {
                    if ((VA + offset) as *const u64).read_volatile() != PAGE_MAGIC ^ offset as u64 {
                        log::error!("zero test: dirty write failed for size {} offset {}", size, offset);
                        sys_debug_exit(1);
                    }
                }
                if size == 4096 { check("zero test unmap 4K", sys_unmap_4k(VA, 1)); }
                else if size == 2 * 1024 * 1024 { check("zero test unmap 2M", sys_unmap_2m(VA, 1)); }
                else { check("zero test unmap 1G", sys_unmap_1g(VA, 1)); }
            }
            log::info!("zero test: size {} cycle {} all bytes zero before dirtying", size, cycle);
        }
    }
    log::info!("permission-backed 4K/2M/1G zeroing integration tests passed");
}

#[no_mangle]
pub extern "C" fn _start() -> ! {
    vsys::logger::init_logging_with_level(log::Level::Info);
    log::info!("Hello from dom0!");
    if cfg!(feature = "dma-write-test") {
        test_dma_write_revocation();
        unsafe { sys_debug_exit(0) };
    }
    if cfg!(feature = "zero-test") {
        test_page_zeroing();
        unsafe { sys_debug_exit(0) };
    }
    if cfg!(feature = "split-test") {
        test_split_2m();
        unsafe { sys_debug_exit(0) };
    }
    if cfg!(feature = "ice-bench") {
        // First, while every other CPU is Off, so that worker k comes up on CPU k.
        ice_bench::run();
        unsafe { sys_debug_exit(0) };
    }
    if cfg!(feature = "ice-chan") {
        // The two-process shapes, two cores and a shared ring or IPC per batch (see src/ice_chan.rs).
        ice_chan::run();
        unsafe { sys_debug_exit(0) };
    }
    if cfg!(feature = "ice-direct") {
        // dpdk-bench's loop on this driver, worker k on queue pair k, no IPC (see src/ice_direct.rs).
        ice_direct::run();
        unsafe { sys_debug_exit(0) };
    }
    if cfg!(feature = "ice-xproc") {
        // The same, with the driver linked in and then in a process of its own (see src/ice_xproc.rs).
        ice_xproc::run();
        unsafe { sys_debug_exit(0) };
    }
    #[cfg(feature = "payload-path")]
    if runs_parallel("iommu") || runs_parallel("handoff") || runs_parallel("flushcpus") {
        // The payload-path microbenchmarks (see src/handoff.rs), first and alone: `iommu` then `handoff` in one boot,
        // `flushcpus` in a boot of its own (its spinners keep every CPU).
        if runs_parallel("flushcpus") && (runs_parallel("iommu") || runs_parallel("handoff")) {
            log::error!("VERIFLAT_PARALLEL: flushcpus runs alone");
            unsafe { sys_debug_exit(1) };
        }
        if runs_parallel("iommu") {
            handoff::run_iommu();
        }
        if runs_parallel("handoff") {
            handoff::run_handoff();
        }
        if runs_parallel("flushcpus") {
            handoff::run_flushcpus();
        }
        unsafe { sys_debug_exit(0) };
    }
    if runs_parallel("unmapcpus") {
        // mmap_4k/unmap_4k against the size of the caller container's cpu set (see src/unmap_cpus.rs): first, while
        // dom0's thread holds no quota and the root container still owns every CPU id; it gives them away.
        unmap_cpus::run();
        unsafe { sys_debug_exit(0) };
    }

    // 0. paths that need no thread quota
    for _ in 0..2 {
        check("schedule", unsafe { sys_schedule() });
    }
    expect_error("send_empty_no_block", unsafe { sys_send_empty_no_block(ENDPOINT) }, "ErrorIpcNoPeer");
    expect_error("receive_empty_no_block", unsafe { sys_receive_empty_no_block(ENDPOINT) }, "ErrorIpcNoPeer");
    expect_error("bad syscall arg", unsafe { sys_send_empty_no_block(usize::MAX) }, "InvalidArgument");
    // Loading a selector into fs/gs zeroes their bases. The kernel must not depend on the user's
    // gs, so everything from here on runs with it clobbered, syscalls and timer preemptions alike.
    unsafe { core::arch::asm!("mov fs, {0:x}", "mov gs, {0:x}", in(reg) USER_DATA_SELECTOR, options(nostack, preserves_flags)) };
    check("schedule after the user loaded gs", unsafe { sys_schedule() });
    expect_error("new_thread at a non-canonical ip", unsafe { sys_new_thread(1 << 63, 0, false) }, "InvalidArgument");
    time_syscall_returns();
    time_mmap_unmap();
    time_mmap_only();

    // Without the timer (feature `no-timer`) nothing preempts a spinning thread, an idle CPU wakes only
    // at an IPI (queuing a thread sends none), and a CPU notices an offline request only when its thread
    // yields. The remaining timings need none of these: the parallel call timing brings each other CPU
    // online once, with the IPI of `cpu_online`, kills its children while they block in receive (so does
    // the parallel mmap timing, which runs on the same clients), and its clients yield to take their CPUs
    // Off again; after it only CPU 0 runs, the pong and call server threads block in receive, the call
    // server child is killed while it blocks in receive, and the timed threads are only created. The
    // phases below rely on them (spinning waits for other threads, CPU offline cycles, the register
    // spinner), so this build skips them. The parallel call timing comes first, while CPU 0's shard holds
    // no thread that a CPU coming online could pull instead.
    if cfg!(feature = "no-timer") {
        time_parallel_call();
        fund("timing helper threads funding", 2);
        time_round_trips();
        time_call_round_trip_cross_process();
        time_new_thread();
        log::info!("dom0 timings passed without the timer");
        unsafe { sys_debug_exit(0) };
    }

    // 1. quota + mmap + touch + unmap
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(64) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(64) });
    check("mmap_4k", unsafe { sys_mmap_4k(TEST_VA, TEST_PAGES) });
    unsafe {
        let p = TEST_VA as *mut u64;
        for i in 0..(TEST_PAGES * 512) {
            p.add(i).write_volatile(i as u64 ^ 0xdead_beef);
        }
        for i in 0..(TEST_PAGES * 512) {
            let v = p.add(i).read_volatile();
            if v != (i as u64 ^ 0xdead_beef) {
                log::error!("page content mismatch at {}: {:#x}", i, v);
                sys_debug_exit(1);
            }
        }
    }
    log::info!("mapped pages read back correctly");
    check("unmap_4k", unsafe { sys_unmap_4k(TEST_VA, TEST_PAGES) });
    test_mmap_2m();
    test_mmap_1g();

    // 2. SMP, before any other thread exists: CPU 1 comes online and pulls the worker, unmapping
    // a page the worker touched there flushes CPU 1's TLB, and CPU 1 goes Off and comes back.
    // With VERIFLAT_SHOOTDOWN_CYCLE the sitter is the only queued thread when CPU 1 comes online, so CPU 1 pulls it.
    if SHOOTDOWN_CYCLE {
        check("alloc_quota_4k (sitter)", unsafe { sys_alloc_quota_4k(1) });
        check("alloc_thread_quota_4k (sitter)", unsafe { sys_alloc_thread_quota_4k(1) });
        check("new_endpoint (park)", unsafe { sys_new_endpoint(PARK_ENDPOINT) });
        let sp = (&raw const SITTER_STACK) as usize + 16384 - 8;
        check("new_thread_with_endpoint (sitter)", unsafe { sys_new_thread_with_endpoint(PARK_ENDPOINT, sitter_thread as *const () as usize, sp, false) });
    }
    check("cpu_online(1)", unsafe { sys_cpu_online(1) });
    expect_error("cpu_online(1) while online", unsafe { sys_cpu_online(1) }, "ErrorCpuNotOff");
    expect_error("cpu_online(99)", unsafe { sys_cpu_online(99) }, "InvalidArgument");
    if SHOOTDOWN_CYCLE {
        wait_for("the sitter on CPU 1", || SITTER_CPU.load(Ordering::SeqCst) == 1);
    }
    check("mmap_4k", unsafe { sys_mmap_4k(TEST_VA, 1) });
    if !SHOOTDOWN_CYCLE {
        check("new_endpoint (park)", unsafe { sys_new_endpoint(PARK_ENDPOINT) });
    }
    let sp = (&raw const WORKER_STACK) as usize + 64 * 1024 - 8;
    check("new_thread_with_endpoint (worker)", unsafe { sys_new_thread_with_endpoint(PARK_ENDPOINT, worker_thread as *const () as usize, sp, false) });
    wait_for("a dom0 thread on CPU 1", || SEEN_CPUS.load(Ordering::SeqCst) & 0b11 == 0b11);
    log::info!("dom0 threads ran on CPUs {:#b}", SEEN_CPUS.load(Ordering::SeqCst));
    // Shootdown check: the worker pauses with its page's TLB entry cached, the page is replaced
    // at the same address, and the resumed worker must write the new page. A stale entry would
    // keep it writing the old one. Repeated until two rounds replaced the page from a CPU other
    // than the worker's, which needs the remote flush. An idle CPU only pulls queued threads
    // when it wakes, so if both threads share CPU 0, CPU 1 is cycled Off and On to make it pull
    // one of them: the paused worker, or this thread when a tick on CPU 0 queued it instead.
    let mut remote_rounds = 0;
    let mut cycles = 0;
    for _ in 0..16 {
        PAUSE_WORKER.store(true, Ordering::SeqCst);
        wait_for("the worker to pause", || WORKER_PAUSED.load(Ordering::SeqCst));
        if current_cpu() == 0 && WORKER_CPU.load(Ordering::SeqCst) == 0 {
            check("cpu_offline_request(1) to move the worker", unsafe { sys_cpu_offline_request(1) });
            SITTER_STOP.store(true, Ordering::SeqCst);
            online_after_offline("cpu_online(1) to move the worker", || unsafe { sys_cpu_online(1) });
            wait_for("the worker and this thread on two CPUs", || current_cpu() != WORKER_CPU.load(Ordering::SeqCst));
            log::info!("shootdown round: the worker and this thread were both on CPU 0; CPU 1 went Off and online again and pulled one");
            cycles += 1;
        }
        let (here, there) = (current_cpu(), WORKER_CPU.load(Ordering::SeqCst));
        log::info!("shootdown round: unmapping on CPU {}, worker paused on CPU {}", here, there);
        check("unmap_4k", unsafe { sys_unmap_4k(TEST_VA, 1) });
        let remote = here != there;
        check("mmap_4k", unsafe { sys_mmap_4k(TEST_VA, 1) });
        let before = unsafe { (TEST_VA as *const u64).read_volatile() };
        PAUSE_WORKER.store(false, Ordering::SeqCst);
        wait_for("the worker to write the remapped page", || unsafe { (TEST_VA as *const u64).read_volatile() } != before);
        remote_rounds += remote as usize;
        if remote_rounds >= 2 {
            break;
        }
    }
    if remote_rounds == 0 {
        log::error!("no round replaced the page from a CPU other than the worker's");
        unsafe { sys_debug_exit(1) };
    }
    if SHOOTDOWN_CYCLE && cycles == 0 {
        log::error!("VERIFLAT_SHOOTDOWN_CYCLE: the CPU Off / On cycling branch of the shootdown check did not run");
        unsafe { sys_debug_exit(1) };
    }
    log::info!("TLB shootdown: the worker wrote the remapped page in every round ({} remote, {} CPU Off / On cycles)", remote_rounds, cycles);
    STOP_WORKER.store(true, Ordering::SeqCst);
    wait_for("the worker to stop", || WORKER_STOPPED.load(Ordering::SeqCst));
    check("unmap_4k", unsafe { sys_unmap_4k(TEST_VA, 1) });

    check("cpu_offline_request(1)", unsafe { sys_cpu_offline_request(1) });
    online_after_offline("cpu_online(1) after offline", || unsafe { sys_cpu_online(1) });
    log::info!("CPU 1 went Off and is online again");

    // 3. IPC timing against a pong thread (and the same between two FP threads), then a second thread sharing the root
    // endpoint, two IPC round trips
    time_round_trips();
    // The entry sees the stack as if just called: rsp + 8 is 16-byte aligned.
    let sp = (&raw const THREAD_STACK) as usize + 64 * 1024 - 8;
    check("new_thread_with_endpoint", unsafe { sys_new_thread_with_endpoint(ENDPOINT, second_thread as *const () as usize, sp, false) });
    for _ in 0..2 {
        check("send_empty", unsafe { sys_send_empty(ENDPOINT) });
    }
    check("receive_empty", unsafe { sys_receive_empty(ENDPOINT) });
    log::info!("IPC done, pings = {}", PINGS.load(Ordering::SeqCst));

    // 4. VT-d: DMA of an unattached function faults at its context entry; dom0 claims the unowned
    // function, and once attached it faults inside dom0's empty IOMMU table. Sending the function to a child process detaches it
    // (the context-cache invalidation must drop the stale entry) until the child attaches it.
    // Without the DMA test device only the IOMMU child is created, which the kill tests count on.
    let bdf = unsafe { sys_debug_dma_device() };
    let has_dma_device = bdf >= 0;
    HAS_DMA_DEVICE.store(has_dma_device, Ordering::SeqCst);
    if has_dma_device {
        DMA_BDF.store(bdf as usize, Ordering::SeqCst);
    } else {
        log::info!("VT-d DMA tests skipped: no DMA test device");
    }
    let (bus, dev, fun) = dma_bdf();
    if has_dma_device {
        expect_dma_fault("before attach", FAULT_CONTEXT_NOT_PRESENT);
        expect_error("pci_attach_dma of the unowned function", unsafe { sys_pci_attach_dma(bus, dev, fun) }, "ErrorPciOwnerMismatch");
        check("pci_claim", unsafe { sys_pci_claim(bus, dev, fun) });
        check("pci_attach_dma", unsafe { sys_pci_attach_dma(bus, dev, fun) });
        expect_dma_fault("after attach", FAULT_READ_NOT_PRESENT);
        expect_error("pci_attach_dma again", unsafe { sys_pci_attach_dma(bus, dev, fun) }, "ErrorPciAlreadyAttached");
    }

    let (image, pages) = image_range();
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(6 + 3 * pages) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(6 + 3 * pages) });
    let sp = (&raw const CHILD_STACK) as usize + 64 * 1024 - 8;
    let child = unsafe { sys_new_process_with_iommu_and_endpoint(image, pages, ENDPOINT, child_process as *const () as usize, sp, false) };
    check("new_process_with_iommu_and_endpoint", child);
    if has_dma_device {
        check("send_pci", unsafe { sys_send_pci(ENDPOINT, bus, dev, fun) });
        expect_dma_fault("after the transfer", FAULT_CONTEXT_NOT_PRESENT);
        expect_error("pci_attach_dma by the old owner", unsafe { sys_pci_attach_dma(bus, dev, fun) }, "ErrorPciOwnerMismatch");
        CHILD_MAY_ATTACH.store(true, Ordering::SeqCst);
        wait_for("the child to attach", || CHILD_ATTACHED.load(Ordering::SeqCst));
        expect_dma_fault("after the child attached", FAULT_READ_NOT_PRESENT);
    }

    // 5. The remaining payloads inside dom0's container: a plain child process, then a child
    // sharing the root endpoint that receives it again, sends a page of the image back, and
    // takes part in a CPU transfer that fails because both sides are in one container. A new
    // container whose funding exceeds the thread's 4K quota is refused; the thread already holds the
    // 2M quota the self-tests' unmaps refunded to it.
    let cost = 4 + 3 * pages;
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(2 * cost + 3) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(2 * cost + 3) });
    let sp = (&raw const PLAIN_STACK) as usize + 64 * 1024 - 8;
    check("new_process", unsafe { sys_new_process(image, pages, plain_child as *const () as usize, sp, false) });
    wait_for("the plain child", || PLAIN_CHILD_RAN.load(Ordering::SeqCst));
    let sp = (&raw const PEER_STACK) as usize + 64 * 1024 - 8;
    check("new_process_with_endpoint", unsafe { sys_new_process_with_endpoint(image, pages, ENDPOINT, peer_child as *const () as usize, sp, false) });
    check("send_endpoint", unsafe { sys_send_endpoint(ENDPOINT, ENDPOINT) });
    check("receive_empty", unsafe { sys_receive_empty(ENDPOINT) });
    check("receive_pages", unsafe { sys_receive_pages(ENDPOINT, PAGES_VA, 1) });
    unsafe { (PAGES_VA as *mut u64).write_volatile(PAGE_MAGIC) };
    let seen = unsafe { (&raw const SHARED_PAGE.0[0]).read_volatile() };
    if seen != PAGE_MAGIC {
        log::error!("received page does not alias the sent page: {:#x}", seen);
        unsafe { sys_debug_exit(1) };
    }
    log::info!("received page aliases the sent page");
    expect_error("send_cpu", unsafe { sys_send_cpu(ENDPOINT, 2) }, "ErrorIpcSameContainer");
    wait_for("the peer child", || PEER_DONE.load(Ordering::SeqCst));
    expect_error("new_container", unsafe { sys_new_container(image, pages, usize::MAX / 2, 0, 2, plain_child as *const () as usize, sp, false).rax }, "ErrorNoQuota");

    // 6. A child container. 2M quota flows from dom0's container to its thread; the child gets
    // Off CPU 2 and the root endpoint; dom0 brings CPU 2 online for it, sends it CPU 3 over the
    // endpoint, and once the child has brought CPU 3 online, takes it Off and online again.
    expect_error("alloc_quota_2m beyond the container", unsafe { sys_alloc_quota_2m(usize::MAX) }, "ErrorContainerQuotaInsufficient");
    check("alloc_quota_2m", unsafe { sys_alloc_quota_2m(2) });
    expect_error("alloc_thread_quota_2m beyond the process", unsafe { sys_alloc_thread_quota_2m(3) }, "ErrorNoQuota");
    check("alloc_thread_quota_2m", unsafe { sys_alloc_thread_quota_2m(2) });
    let cost = 9 + CONTAINER_FUNDING + 3 * pages;
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(cost) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(cost) });
    let ip = container_child as *const () as usize;
    let sp = (&raw const CONTAINER_STACK) as usize + 64 * 1024 - 8;
    let new_container = |transfer_cpu, ep_idx| unsafe {
        sys_new_container_with_endpoint(image, pages, CONTAINER_FUNDING, CONTAINER_PROCESS_QUOTA, transfer_cpu, ep_idx, ip, sp, false).rax
    };
    expect_error("new_container_with_endpoint with an empty descriptor", new_container(2, 7), "Error");
    expect_error("new_container_with_endpoint with an online cpu", new_container(1, ENDPOINT), "ErrorIpcCpuNotOff");
    check("new_container_with_endpoint", new_container(2, ENDPOINT));
    expect_error("cpu_online(2) after the transfer", unsafe { sys_cpu_online(2) }, "ErrorCpuOwnerMismatch");
    expect_error("cpu_online_child(1, 2)", unsafe { sys_cpu_online_child(1, 2) }, "ErrorCpuOwnerMismatch");
    expect_error("cpu_online_child(0, 3)", unsafe { sys_cpu_online_child(0, 3) }, "ErrorCpuOwnerMismatch");
    check("cpu_online_child(0, 2)", unsafe { sys_cpu_online_child(0, 2) });
    expect_error("cpu_online_child(0, 2) again", unsafe { sys_cpu_online_child(0, 2) }, "ErrorCpuNotOff");
    wait_for("the child container's root thread", || CONTAINER_CHILD_CPU.load(Ordering::SeqCst) != 0);
    let child_cpu = CONTAINER_CHILD_CPU.load(Ordering::SeqCst) - 1;
    if child_cpu != 2 {
        log::error!("the child container's root thread ran on CPU {}", child_cpu);
        unsafe { sys_debug_exit(1) };
    }
    check("send_cpu(3) to the child container", unsafe { sys_send_cpu(ENDPOINT, 3) });
    wait_for("the child container to bring CPU 3 online", || CONTAINER_CHILD_ONLINED.load(Ordering::SeqCst));
    expect_error("cpu_offline_request_child(0, 1)", unsafe { sys_cpu_offline_request_child(0, 1) }, "ErrorCpuOwnerMismatch");
    expect_error("cpu_offline_request_child(1, 3)", unsafe { sys_cpu_offline_request_child(1, 3) }, "ErrorCpuOwnerMismatch");
    check("cpu_offline_request_child(0, 3)", unsafe { sys_cpu_offline_request_child(0, 3) });
    online_after_offline("cpu_online_child(0, 3) after offline", || unsafe { sys_cpu_online_child(0, 3) });
    log::info!("CPU 3 of the child container went Off and is online again");

    // 7. A new endpoint: an occupied descriptor is refused; one 4K thread quota creates an endpoint
    // at an empty descriptor, which dom0 hands to a new thread and sends on.
    expect_error("new_endpoint at an occupied descriptor", unsafe { sys_new_endpoint(ENDPOINT) }, "ErrorIpcEndpointTargetInUse");
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(2) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(2) });
    check("new_endpoint", unsafe { sys_new_endpoint(NEW_ENDPOINT) });
    let sp = (&raw const ENDPOINT_STACK) as usize + 64 * 1024 - 8;
    check("new_thread_with_endpoint on the new endpoint", unsafe { sys_new_thread_with_endpoint(NEW_ENDPOINT, endpoint_thread as *const () as usize, sp, false) });
    check("send_empty on the new endpoint", unsafe { sys_send_empty(NEW_ENDPOINT) });
    wait_for("the endpoint thread", || NEW_ENDPOINT_USED.load(Ordering::SeqCst));

    // 8. A thread the timer preempted keeps rcx and r11 when another thread's syscall return resumes
    // it: its frame goes back through iretq, not sysretq.
    check("alloc_quota_4k", unsafe { sys_alloc_quota_4k(1) });
    check("alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(1) });
    let sp = (&raw const SPINNER_STACK) as usize + 64 * 1024 - 8;
    check("new_thread_with_endpoint (register spinner)", unsafe { sys_new_thread_with_endpoint(ENDPOINT, register_spinner as *const () as usize, sp, false) });
    for phase in 1..=2 {
        for _ in 0..SPINNER_ROUNDS {
            unsafe { sys_schedule() };
        }
        SPINNER_PHASE.store(phase, Ordering::SeqCst);
    }
    wait_for("the register spinner", || SPINNER_RESULT.load(Ordering::SeqCst) != 0);
    if SPINNER_RESULT.load(Ordering::SeqCst) != SPINNER_OK {
        log::error!("a preempted thread lost rcx, r11, or its rflags when resumed");
        unsafe { sys_debug_exit(1) };
    }
    log::info!("the register spinner kept rcx, r11, and rflags across its preemptions");

    // 8b. A ud2 and an unmapped read in ring 3 end only the faulting thread.
    test_user_faults();

    // 9. kill_process: dom0's children and a zombie, a running child killed through running-to-idle
    // IPIs, and the leak loop over victim subtrees; the helper threads exit on the way.
    test_kill_process(image, pages);

    // 9c. Atmosphere's NVMe driver benchmark in its three configurations; skipped without an NVMe function.
    nvme::client::run(image, pages);

    // 9d. Whether the loader recorded an E810 for the ice benchmark (feature `ice-bench` runs it). Its list of
    // functions lives on the heap, which nothing set up yet when the NVMe benchmark was skipped.
    slab_alloc::init();
    #[cfg(feature = "bar-probe")]
    bar_probe();
    ice_bench::probe();

    // 10. new_thread cost, last because the threads it creates keep yielding on this CPU.
    time_new_thread();

    log::info!("dom0 test passed");
    unsafe { sys_debug_exit(0) };
}

/// Feature `bar-probe`: for every recorded Intel Ethernet function, claims it, maps BAR0 (`bar::map_bar0`), reads E810
/// registers the Linux ice driver reads first and logs them, to compare with the values Linux reads through the
/// function's sysfs resource0, then unmaps BAR0 again.
#[cfg(feature = "bar-probe")]
fn bar_probe() {
    use core::fmt::Write;
    const REGS: [(&str, usize); 6] = [
        ("GL_FWSTS", 0x8_3048), ("GLGEN_RSTAT", 0xB_8188), ("GLNVM_GENS", 0xB_6100), ("PF_FUNC_RID", 0x9_E880), ("GLPCI_CNF2", 0xB_E004),
        ("PFGEN_PORTNUM", 0x1D_2400),
    ];
    for bus in 0..256 {
        for dev in 0..32 {
            for fun in 0..8 {
                let (rax, base, pages) = unsafe { sys_pci_info(bus, dev, fun) };
                if rax < 0 || (rax as usize >> 16) & 0xffff != 0x8086 || (rax as usize >> 48) & 0xff != 2 {
                    continue;
                }
                bar::claim("bar-probe pci_claim", bus, dev, fun);
                bar::map_bar0("bar-probe map BAR0", bus, dev, fun);
                let va = bar::bar_va(base);
                let mut line = alloc::string::String::new();
                for (name, off) in REGS {
                    if off + 4 <= pages * 4096 {
                        let value = unsafe { core::ptr::read_volatile((va + off) as *const u32) };
                        let _ = write!(line, " {}={:#010x}", name, value);
                    }
                }
                log::info!("bar-probe {:02x}:{:02x}.{} BAR0 {:#x} ({} pages) at VA {:#x}:{}", bus, dev, fun, base, pages, va, line);
                bar::unmap_bar0("bar-probe unmap BAR0", bus, dev, fun);
            }
        }
    }
}

#[panic_handler]
pub fn panic(info: &PanicInfo) -> ! {
    log::error!("dom0 panic: {}", info);
    unsafe { sys_debug_exit(1) };
}
