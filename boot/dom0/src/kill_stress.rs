//! The kill-under-load stress (`kill_stress`): `kill_process` and `kill_container` from one CPU while the victims and bystanders run
//! syscall loops on other CPUs: IPC (send / receive pairs, call / reply pairs), mmap / unmap with content checks, quota moves, thread
//! creation and exit, and unmapped-page probes; a TLB shootdown writer and readers run among the bystanders throughout.
//!
//! Timer build only: dom0 skips the stage when its tick probe saw no tick. The stress needs ticks to spread threads (an idle CPU
//! pulls only when it wakes), to take CPUs Off between rounds (a CPU that runs a thread acts on an offline request only when it
//! schedules: at a tick, at `sys_schedule`, or when its thread blocks or ends), and for its progress checks. It must not be a
//! required test of a `no-timer` kernel: there a halted idle CPU wakes only for an interrupt, which the wake-up IPI of work on its
//! own shard or of its offline request is, but no IPI wakes it for a thread queued where it could pull it, and a busy CPU acts on
//! an offline request only when it schedules (README.md, Known limitations; the halt after a cross-CPU kill is fixed since
//! 44f7db668). With the timer those cases delay a thread or an offline request by up to one tick,
//! which every wait here tolerates: no check depends on a thread running within less than about 3.2e9 TSC cycles (over a hundred
//! ticks), and no check counts how often something ran.
//!
//! Layout. dom0 keeps the CPU it runs on. A bystander container BC gets about half of the other CPUs, a victim container VC the
//! rest. In BC the root thread M (on BC's first CPU) places a keeper thread on each BC CPU and creates the bystander process B,
//! whose groups of threads run on every BC CPU; M then runs `KS_PROCESS_ROUNDS` process kills: a victim process V, placed on another
//! BC CPU, runs a group of threads of its own and a child process, and M kills V from its CPU while they run. Meanwhile dom0 runs
//! `KS_CONTAINER_ROUNDS` container kills: a fresh VC with its threads and a child process on VC's CPUs, killed from dom0's CPU.
//! At the end dom0 kills BC while the bystanders run. A thread is placed by waking it: it blocks on the placement endpoint of a CPU,
//! whose keeper sends, and a woken thread joins its waker's queue; a thread a placed thread creates joins its creator's.
//!
//! What it checks from user space, and which kernel faults each check catches (the research copy's seeded defects as a guide):
//! - Every fresh page reads 0 where the test looks (words 0, 255, 511), and keeps the tag its owner wrote across a yield: catches a
//!   new page that is not zeroed, and a page reachable by two owners at once (the tag names the owner: group, slot, round), for
//!   example one freed by a kill or unmap while still mapped, or handed out to two containers.
//! - Fresh pages at the same VA in each new victim process, which reuses the PCID of the killed one on the same CPU: a TLB entry the
//!   kill failed to flush would show the old victim's tag instead of 0.
//! - The TLB shootdown readers on every BC CPU read pages that the writer unmaps and remaps fresh at the same VA (the old page
//!   remapped elsewhere with poison): a skipped remote flush shows the poison or the old tag (catches a skipped TLB flush).
//! - After each unmap of a mapper page (every fourth round) and after dom0's 2M unmap, a probe thread reads the unmapped VA and must
//!   take a not-present page fault, which its pager (the mapper or dom0) receives: catches an unmap that leaves the 4K or 2M leaf.
//! - IPC pairs check every round trip (a call answers its value plus one), and every bystander thread must make progress after each
//!   kill round (its beat count must grow): catches a lost IPC wake-up, a queue left broken by a kill, a CPU that stops scheduling.
//! - A victim's threads beat no more after its kill returned (sampled across 2e7 cycles): catches a kill that leaves threads
//!   running on other CPUs.
//! - After each process kill, M's process (the killer's) holds what it held before plus exactly what the victim drew from the
//!   container, within -1 (a caller left dangling) and +2 (a storm child or probe thread alive at the kill, whose page the kill
//!   credits to the killer): catches a kill that keeps the victim's quota. After each container kill, dom0's container holds the
//!   same 4K and 2M quota as before the victim container was made; after BC's kill, the same as before the stage began: catches a
//!   kill that does not return quota, and any leak of the whole stage.
//! - Every syscall result is checked: before its group's kill only success (and ErrorContainerLockOrderConflict, which a child
//!   process meets while a root-process thread holds the container, SystemCalls.md R9, retried) is allowed; once dom0 or M has
//!   started the group's kill, also the errors a kill explains, after which the thread stops.
//! - In every bystander group three callers call one server in a fixed order (each only after the previous one has called) while
//!   the server does not receive; the server then takes them and checks the order: catches an endpoint queue that is not FIFO (a
//!   misordered round fails the test from its second occurrence on, so one tick that preempts a caller between its turn and its
//!   syscall cannot fail it; a LIFO queue misorders nearly every round).

use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};

use super::*;

const KS_PROCESS_ROUNDS: usize = 16;
/// The kernel's CPU ids (`NUM_CPUS`).
const NUM_CPUS: usize = 28;
const KS_CONTAINER_ROUNDS: usize = 6;
/// Most bystander groups, one per BC CPU.
const KS_MAX_GROUPS: usize = 8;
/// Groups of threads, for the kill a thread may meet: the bystanders (all of BC: B, M and the keepers), the victim process V and
/// its child, the victim container VC.
const G_B: usize = 0;
const G_V: usize = 1;
const G_VC: usize = 2;
const GROUP_NAMES: [&str; 3] = ["bystander", "victim process", "victim container"];
/// The errors a thread may meet once its group's kill has started.
const KILL_ERRORS: [&str; 8] = ["ErrorProcessKilled", "ErrorThreadKilled", "ErrorContainerKilled", "ErrorIpcPeerKilled",
    "ErrorIpcCalleeExited", "ErrorIpcCallerKilled", "ErrorInvalidEndpoint", "ErrorContainerZombie"];

/// Private stacks: slot `s` is `KS_STACK` bytes at `VA_KS_STACKS + s * KS_STACK` in the process that runs its thread. A worker set
/// takes `SET_SLOTS` slots: the B groups 0-111, V 112-125, VC's root process 126-139; M's keepers 140-147.
const KS_STACK: usize = 16384;
const VA_KS_STACKS: usize = 0xd1_0000_0000;
const SET_SLOTS: usize = 14;
const V_SLOTS: usize = KS_MAX_GROUPS * SET_SLOTS;
const VC_SLOTS: usize = V_SLOTS + SET_SLOTS;
const KEEPER_SLOTS: usize = VC_SLOTS + SET_SLOTS;
const KS_SLOTS: usize = KEEPER_SLOTS + KS_MAX_GROUPS;
/// Offsets inside a worker set: the set's first thread, the IPC pairs, the storm and its child, the quota mover, the TLB reader,
/// the mapper's probe, and (bystanders only) the FIFO server and its three callers.
const W_FIRST: usize = 0;
const W_PING: usize = 1;
const W_PONG: usize = 2;
const W_CALLER: usize = 3;
const W_SERVER: usize = 4;
const W_STORM: usize = 5;
const W_STORM_CHILD: usize = 6;
const W_QUOTA: usize = 7;
const W_READER: usize = 8;
const W_PROBE: usize = 9;
const W_FIFO: usize = 10;
const FIFO_CALLERS: usize = 3;
/// The slots whose threads beat in every round of a running set, and those of a bystander set besides.
const W_BEATING: [usize; 7] = [W_FIRST, W_PING, W_PONG, W_CALLER, W_SERVER, W_STORM, W_QUOTA];
const W_BYSTANDER: [usize; 5] = [W_READER, W_FIFO, W_FIFO + 1, W_FIFO + 2, W_FIFO + 3];
/// The descriptors a set's first thread creates for its pairs, its storm, its probes and (bystanders) its FIFO server.
const D_PING: usize = 1;
const D_CALL: usize = 2;
const D_STORM: usize = 3;
const D_PROBE: usize = 4;
const D_FIFO: usize = 5;
/// Image stacks of the processes' first threads: M, B's first thread, V's, V's child's, VC's root and VC's child's.
const F_M: usize = 0;
const F_B: usize = 1;
const F_V: usize = 2;
const F_VCHILD: usize = 3;
const F_VC: usize = 4;
const F_VCCHILD: usize = 5;
static mut KS_FIRST_STACKS: [[u8; 16384]; 6] = [[0; 16384]; 6];
/// dom0's own probe thread.
static mut KS_PROBE_STACK: [u8; 16384] = [0; 16384];

/// Each mapper slot maps 4 pages at `VA_KS_MAP + slot * 0x10000` in its process; the one-thread children map at slot `KS_SLOTS`.
const VA_KS_MAP: usize = 0xd2_0000_0000;
const MAP_PAGES: usize = 4;
const MAP_WORDS: [usize; 3] = [0, 255, 511];
/// The TLB shootdown pages of B: X, read by the readers, and Y, where the writer remaps old pages with poison.
const VA_KS_TLB_X: usize = 0xd3_0000_0000;
const VA_KS_TLB_Y: usize = 0xd3_0010_0000;
const TLB_PAGES: usize = 8;
/// dom0's 2M page for its probe between the container rounds.
const VA_KS_2M: usize = 0xd4_0000_0000;

/// What a probe sends its pager when its read of an unmapped address succeeded.
const PROBE_READ: usize = 0x6a00_0000_0000_0000;

/// Per slot: the job its thread runs, its group, its argument, and its beat count; per first thread its beat count.
static JOB: [AtomicUsize; KS_SLOTS] = [const { AtomicUsize::new(0) }; KS_SLOTS];
static GROUP: [AtomicUsize; KS_SLOTS] = [const { AtomicUsize::new(0) }; KS_SLOTS];
static ARG: [AtomicUsize; KS_SLOTS] = [const { AtomicUsize::new(0) }; KS_SLOTS];
static BEAT: [AtomicU64; KS_SLOTS] = [const { AtomicU64::new(0) }; KS_SLOTS];
static FIRST_BEAT: [AtomicU64; 6] = [const { AtomicU64::new(0) }; 6];
/// Set right before the kill of a group starts.
static KILLING: [AtomicBool; 3] = [const { AtomicBool::new(false) }; 3];

/// The layout: BC's CPUs and VC's, and their numbers.
static BC_CPUS: [AtomicUsize; KS_MAX_GROUPS] = [const { AtomicUsize::new(0) }; KS_MAX_GROUPS];
static BC_COUNT: AtomicUsize = AtomicUsize::new(0);
static VC_CPUS: [AtomicUsize; NUM_CPUS] = [const { AtomicUsize::new(0) }; NUM_CPUS];
static VC_COUNT: AtomicUsize = AtomicUsize::new(0);
/// Placement requests per BC CPU, served by its keeper, and the CPU each keeper last ran on.
static PLACE: [AtomicUsize; KS_MAX_GROUPS] = [const { AtomicUsize::new(0) }; KS_MAX_GROUPS];
static KEEPER_CPU: [AtomicUsize; KS_MAX_GROUPS] = [const { AtomicUsize::new(usize::MAX) }; KS_MAX_GROUPS];
/// Progress: the B groups started, V and VC ready, M done, BC ready for dom0's rounds, the end of the stage.
static GROUPS_STARTED: AtomicUsize = AtomicUsize::new(0);
static V_READY: AtomicBool = AtomicBool::new(false);
static VC_READY: AtomicBool = AtomicBool::new(false);
static BC_READY: AtomicBool = AtomicBool::new(false);
static M_DONE: AtomicBool = AtomicBool::new(false);
static M_REPORT: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];
/// The TLB shootdown protocol: the round the readers check (0: none yet), their acknowledgements, the readers started, rounds done.
static TLB_PHASE: AtomicUsize = AtomicUsize::new(0);
static TLB_ACK: AtomicUsize = AtomicUsize::new(0);
static TLB_READERS: AtomicUsize = AtomicUsize::new(0);
static TLB_ROUNDS: AtomicUsize = AtomicUsize::new(0);
/// Per bystander group: the FIFO round the callers are to call in, and the round each caller last called in; FIFO rounds done and
/// misordered over the stage.
static FIFO_GO: [AtomicUsize; KS_MAX_GROUPS] = [const { AtomicUsize::new(0) }; KS_MAX_GROUPS];
static FIFO_CALLED: [[AtomicUsize; FIFO_CALLERS]; KS_MAX_GROUPS] = [const { [const { AtomicUsize::new(0) }; FIFO_CALLERS] }; KS_MAX_GROUPS];
static FIFO_ROUNDS: AtomicUsize = AtomicUsize::new(0);
static FIFO_MISORDERED: AtomicUsize = AtomicUsize::new(0);
/// Mapper rounds and probes done, storm children made, over the whole stage.
static MAP_ROUNDS: AtomicUsize = AtomicUsize::new(0);
static PROBES: AtomicUsize = AtomicUsize::new(0);
static STORM_CHILDREN: AtomicUsize = AtomicUsize::new(0);

/// dom0's descriptors for BC's and VC's root endpoints and for its own probe's pager endpoint.
const KS_BC_ENDPOINT: usize = 7;
const KS_VC_ENDPOINT: usize = 8;
const KS_PROBE_ENDPOINT: usize = 9;
/// 4K quota: what a set's first thread keeps for itself (endpoints, threads, mapper, probes), what a storm child and a one-thread
/// child take, what the victim process draws from BC's pool for itself and for its child, what B draws per group and for its first
/// thread, M's own, and the containers' funding.
const SET_FIRST_QUOTA: usize = 5 + 11 + 24;
const STORM_CHILD_QUOTA: usize = 6;
const CHILD_DRAW: usize = 32;
const WRITER_QUOTA: usize = 4 * TLB_PAGES + 2 * TLB_PAGES + 4;
const VC_FUNDING_EXTRA: usize = 1024;
const BC_FUNDING_EXTRA: usize = 2048;

fn tsc() -> u64 {
    unsafe { core::arch::x86_64::_rdtsc() }
}

fn process_cost() -> usize {
    6 + 3 * image_range().1
}

/// The 4K quota to map `pages` stack pages in chunks of 64: the pages, up to three directory pages, the 256 a chunk checks for.
fn stack_map_quota(pages: usize) -> usize {
    pages + 3 + 256
}

/// What a set's first thread draws into its process: its own quota, its stacks, and the storm child's quota.
fn set_draw() -> usize {
    SET_FIRST_QUOTA + stack_map_quota(SET_SLOTS * KS_STACK / 4096) + STORM_CHILD_QUOTA + 16
}

/// The victim process's draw from BC's pool: its first thread's set, its child's process and the child's own draw.
fn victim_draw() -> usize {
    set_draw() + process_cost() + CHILD_DRAW
}

fn stack_top(slot: usize) -> usize {
    VA_KS_STACKS + slot * KS_STACK + KS_STACK - 8
}

fn first_stack(i: usize) -> usize {
    unsafe { (&raw const KS_FIRST_STACKS).cast::<[u8; 16384]>().add(i) as usize + 16384 - 8 }
}

fn killing(g: usize) -> bool {
    KILLING[g].load(SeqCst) || (g == G_V && KILLING[G_B].load(SeqCst))
}

/// A thread whose group is being killed and whose syscall failed for that reason: yields until the kill takes it.
fn park() -> ! {
    loop {
        unsafe { sys_schedule() };
    }
}

/// The value of a syscall of group `g`'s thread: success, or (once the group's kill started) an error the kill explains, which
/// parks the thread; anything else fails the test.
fn ks_ok(g: usize, what: &str, ret: isize) -> usize {
    if ret >= 0 {
        return ret as usize;
    }
    if killing(g) && KILL_ERRORS.contains(&error_name(ret)) {
        park()
    }
    log::error!("self-test: kill_stress: {} of a {} thread returned {} ({})", what, GROUP_NAMES[g], ret, error_name(ret));
    unsafe { sys_debug_exit(1) }
}

/// Repeats a container-locking syscall of a child process while it meets ErrorContainerLockOrderConflict (R9).
fn lo(call: impl Fn() -> isize) -> isize {
    let start = tsc();
    loop {
        let ret = call();
        if error_name(ret) != "ErrorContainerLockOrderConflict" || tsc() - start > WAIT_LIMIT {
            return ret;
        }
        unsafe { sys_schedule() };
    }
}

/// Moves `amount` 4K quota from the container's pool to the calling thread.
fn draw(g: usize, amount: usize) {
    ks_ok(g, "alloc_quota_4k", lo(|| unsafe { sys_alloc_quota_4k(amount) }));
    ks_ok(g, "alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(amount) });
}

/// Moves `amount` 4K quota from the calling thread's process to it.
fn take(g: usize, amount: usize) {
    ks_ok(g, "alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(amount) });
}

/// Maps the stacks of `count` slots from `first` in the calling process.
fn map_stacks(g: usize, first: usize, count: usize) {
    let (start, pages) = (VA_KS_STACKS + first * KS_STACK, count * KS_STACK / 4096);
    let mut done = 0;
    while done < pages {
        let n = (pages - done).min(64);
        ks_ok(g, "mmap_4k (stacks)", unsafe { sys_mmap_4k(start + done * 4096, n) });
        done += n;
    }
}

/// Starts the thread of `slot` with `job`, in group `g` with argument `arg`, holding descriptor `endpoint` of the caller (if any) in
/// its descriptor 0. The caller pays its thread page.
fn spawn(g: usize, slot: usize, job: fn(usize) -> !, arg: usize, endpoint: Option<usize>) {
    JOB[slot].store(job as usize, SeqCst);
    GROUP[slot].store(g, SeqCst);
    ARG[slot].store(arg, SeqCst);
    BEAT[slot].store(0, SeqCst);
    let ret = match endpoint {
        Some(d) => unsafe { sys_new_thread_with_endpoint(d, entry(ks_entry), stack_top(slot), false) },
        None => unsafe { sys_new_thread(entry(ks_entry), stack_top(slot), false) },
    };
    ks_ok(g, "new_thread", ret);
}

/// The entry of every thread on a private stack: its slot follows from its stack pointer.
extern "C" fn ks_entry() -> ! {
    let sp: usize;
    unsafe { core::arch::asm!("mov {}, rsp", out(reg) sp) };
    let slot = (sp - VA_KS_STACKS) / KS_STACK;
    let job: fn(usize) -> ! = unsafe { core::mem::transmute(JOB[slot].load(SeqCst)) };
    job(slot)
}

fn beat(slot: usize) {
    BEAT[slot].fetch_add(1, SeqCst);
}

/// The tag a mapper writes: its group, slot, round, page and word.
fn tag(g: usize, slot: usize, round: usize, page: usize, word: usize) -> u64 {
    0x6b00_0000_0000_0000 | (g as u64) << 52 | (slot as u64) << 40 | ((round as u64) & 0xff_ffff) << 16 | (page as u64) << 8 | word as u64
}

/// Names the writer of a word the tests here write.
fn describe(v: u64) -> (&'static str, u64, u64) {
    if v >> 56 == 0x6b {
        (GROUP_NAMES.get((v >> 52 & 0xf) as usize).copied().unwrap_or("?"), v >> 40 & 0xfff, v >> 16 & 0xff_ffff)
    } else if v >> 56 == 0x74 || v >> 56 == 0x70 {
        ("TLB writer", 0, v >> 16 & 0xff_ffff)
    } else {
        ("unknown", 0, 0)
    }
}

fn bad_word(who: &str, va: usize, got: u64, want: u64) -> ! {
    let (owner, slot, round) = describe(got);
    log::error!("self-test: kill_stress: {} at {:#x} reads {:#x} (written by: {} slot {} round {}), expected {:#x}", who, va, got, owner, slot,
        round, want);
    unsafe { sys_debug_exit(1) }
}

/// The mapper loop of a set's first thread (or of a one-thread child process): maps `MAP_PAGES` fresh pages at its slot's VA, checks
/// that they read 0, tags them, yields, reads the tags back and unmaps; every fourth round a probe thread checks the unmapped VA.
/// `probe` is the probe's slot (with the pager endpoint in `D_PROBE`); `beat_on` counts the rounds.
fn mapper(g: usize, va_slot: usize, probe: Option<usize>, beat_on: &AtomicU64) -> ! {
    let va = VA_KS_MAP + va_slot * 0x10000;
    let mut round = 0;
    loop {
        ks_ok(g, "mmap_4k", unsafe { sys_mmap_4k(va, MAP_PAGES) });
        for page in 0..MAP_PAGES {
            for (i, w) in MAP_WORDS.iter().enumerate() {
                let p = (va + page * 4096 + w * 8) as *mut u64;
                let got = unsafe { p.read_volatile() };
                if got != 0 {
                    bad_word("a fresh page", p as usize, got, 0);
                }
                unsafe { p.write_volatile(tag(g, va_slot, round, page, i)) };
            }
        }
        unsafe { sys_schedule() };
        for page in 0..MAP_PAGES {
            for (i, w) in MAP_WORDS.iter().enumerate() {
                let p = (va + page * 4096 + w * 8) as *const u64;
                let got = unsafe { p.read_volatile() };
                if got != tag(g, va_slot, round, page, i) {
                    bad_word("a tagged page after a yield", p as usize, got, tag(g, va_slot, round, page, i));
                }
            }
        }
        ks_ok(g, "unmap_4k", lo(|| unsafe { sys_unmap_4k(va, MAP_PAGES) }));
        if let Some(slot) = probe {
            if round % 4 == 3 {
                expect_unmapped(g, slot, va + (round / 4 % MAP_PAGES) * 4096);
            }
        }
        MAP_ROUNDS.fetch_add(1, SeqCst);
        beat_on.fetch_add(1, SeqCst);
        round += 1;
    }
}

/// Starts a probe thread in `slot` that reads `va`, just unmapped by the caller's process, with the caller's `D_PROBE` as its pager,
/// and takes its call, which must be the not-present page fault at `va`; the usize reply ends the probe.
fn expect_unmapped(g: usize, slot: usize, va: usize) {
    draw(g, 1);
    spawn(g, slot, probe_job, va, Some(D_PROBE));
    let fault = unsafe { syscall1(NR_RECEIVE_CALL, D_PROBE) };
    let error_code = ks_ok(g, "receive_call (probe)", fault.rax);
    if error_code & PROBE_READ == PROBE_READ || error_code & 1 != 0 || fault.rdx != va {
        log::error!("self-test: kill_stress: the probe of {:#x} after its unmap got {:#x} at {:#x}: {}", va, error_code, fault.rdx,
            if error_code & PROBE_READ == PROBE_READ { "the read succeeded, the mapping is still in place" } else { "not a not-present fault there" });
        unsafe { sys_debug_exit(1) };
    }
    ks_ok(g, "reply_usize (probe)", unsafe { sys_reply_usize(1) });
    PROBES.fetch_add(1, SeqCst);
}

fn probe_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    ks_ok(g, "set_pager (probe)", unsafe { sys_set_pager(0) });
    let v = unsafe { (ARG[slot].load(SeqCst) as *const u64).read_volatile() };
    let ret = unsafe { sys_call_usize(0, PROBE_READ | (v as usize & 0xffff_ffff)) };
    ks_ok(g, "call_usize (probe)", ret);
    park()
}

fn ping_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    loop {
        ks_ok(g, "send_empty", unsafe { sys_send_empty(0) });
        ks_ok(g, "receive_empty", unsafe { sys_receive_empty(0) });
        beat(slot);
    }
}

fn pong_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    loop {
        ks_ok(g, "receive_empty", unsafe { sys_receive_empty(0) });
        ks_ok(g, "send_empty", unsafe { sys_send_empty(0) });
        beat(slot);
    }
}

fn caller_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    let mut i = 0usize;
    loop {
        let got = ks_ok(g, "call_usize", unsafe { sys_call_usize(0, i) });
        if got != i + 1 {
            log::error!("self-test: kill_stress: a {} call of {} was answered {}", GROUP_NAMES[g], i, got);
            unsafe { sys_debug_exit(1) };
        }
        beat(slot);
        i = (i + 1) & 0xffff_ffff;
        if i % 16 == 0 {
            unsafe { sys_schedule() };
        }
    }
}

fn server_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    let mut v = ks_ok(g, "receive_call", unsafe { sys_receive_call(0) });
    loop {
        beat(slot);
        v = ks_ok(g, "reply_and_receive_usize", unsafe { sys_reply_and_receive_usize(0, v + 1) });
    }
}

/// Creates a child thread that serves its call and exits while serving it, maps a fresh page meanwhile; the exit wakes the storm
/// with ErrorIpcCalleeExited.
fn storm_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    let child = slot - W_STORM + W_STORM_CHILD;
    let mut i = 0;
    loop {
        draw(g, 1);
        spawn(g, child, storm_child_job, i, Some(0));
        let ret = unsafe { sys_call_usize(0, i) };
        if error_name(ret) != "ErrorIpcCalleeExited" {
            ks_ok(g, "call_usize to a storm child", ret);
            log::error!("self-test: kill_stress: a {} storm child answered its call", GROUP_NAMES[g]);
            unsafe { sys_debug_exit(1) };
        }
        STORM_CHILDREN.fetch_add(1, SeqCst);
        beat(slot);
        i += 1;
    }
}

fn storm_child_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    let round = ARG[slot].load(SeqCst);
    ks_ok(g, "receive_call (storm child)", unsafe { sys_receive_call(0) });
    take(g, STORM_CHILD_QUOTA);
    let va = VA_KS_MAP + slot * 0x10000;
    ks_ok(g, "mmap_4k (storm child)", unsafe { sys_mmap_4k(va, 1) });
    let p = va as *mut u64;
    let got = unsafe { p.read_volatile() };
    if got != 0 {
        bad_word("a storm child's fresh page", va, got, 0);
    }
    unsafe { p.write_volatile(tag(g, slot, round, 0, 0)) };
    ks_ok(g, "unmap_4k (storm child)", lo(|| unsafe { sys_unmap_4k(va, 1) }));
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    ks_ok(g, "thread_exit (storm child)", ret);
    fail("a storm child came back from thread_exit", ret)
}

/// Moves quota through the levels and back: thread and process always, the container's pool too unless the group is the victim
/// process, whose killer counts what it holds.
fn quota_job(slot: usize) -> ! {
    let g = GROUP[slot].load(SeqCst);
    let mut i = 0;
    loop {
        let k = 1 + i % 16;
        if g != G_V {
            ks_ok(g, "alloc_quota_4k", lo(|| unsafe { sys_alloc_quota_4k(k) }));
        }
        ks_ok(g, "alloc_thread_quota_4k", unsafe { sys_alloc_thread_quota_4k(k) });
        ks_ok(g, "return_thread_quota_4k", unsafe { sys_return_thread_quota_4k(k) });
        if g != G_V {
            ks_ok(g, "return_quota_4k", lo(|| unsafe { sys_return_quota_4k(k) }));
        }
        beat(slot);
        i += 1;
        unsafe { sys_schedule() };
    }
}

fn tlb_tag(round: usize, page: usize) -> u64 {
    0x7400_0000_0000_0000 | ((round as u64) & 0xff_ffff) << 16 | page as u64
}

fn tlb_poison(round: usize, page: usize) -> u64 {
    0x7000_0000_0000_0000 | ((round as u64) & 0xff_ffff) << 16 | page as u64
}

/// A TLB reader of B on its group's CPU: in each phase reads X (so its CPU caches the translations), checks the round's tag, and
/// acknowledges; it does not touch X again until the next phase.
fn reader_job(slot: usize) -> ! {
    TLB_READERS.fetch_add(1, SeqCst);
    let mut last = 0;
    loop {
        let phase = TLB_PHASE.load(SeqCst);
        if phase != 0 && phase != last {
            let round = phase - 1;
            for page in 0..TLB_PAGES {
                for w in MAP_WORDS {
                    let p = (VA_KS_TLB_X + page * 4096 + w * 8) as *const u64;
                    let got = unsafe { p.read_volatile() };
                    if got != tlb_tag(round, page) {
                        let why = if round > 0 && got == tlb_poison(round - 1, page) {
                            "a stale translation: X still maps its old page, now remapped at Y"
                        } else if round > 0 && got == tlb_tag(round - 1, page) {
                            "a stale translation: X still maps the page unmapped in the previous round"
                        } else {
                            "a wrong page"
                        };
                        log::error!("self-test: kill_stress: TLB reader on CPU {}: round {} read {:#x} at {:#x}, expected {:#x}: {}", current_cpu(),
                            round, got, p as usize, tlb_tag(round, page), why);
                        unsafe { sys_debug_exit(1) };
                    }
                }
            }
            last = phase;
            TLB_ACK.fetch_add(1, SeqCst);
        }
        beat(slot);
        unsafe { sys_schedule() };
    }
}

fn tlb_fill(va: usize, value: impl Fn(usize) -> u64) {
    for page in 0..TLB_PAGES {
        for w in MAP_WORDS {
            let p = (va + page * 4096 + w * 8) as *mut u64;
            let got = unsafe { p.read_volatile() };
            if got != 0 {
                bad_word("a fresh TLB test page", p as usize, got, 0);
            }
            unsafe { p.write_volatile(value(page)) };
        }
    }
}

/// B's first thread after the setup: the TLB shootdown writer on BC's first CPU. Round r: once every reader read X with tag r, it
/// unmaps X, maps fresh pages at Y (which may get X's old pages) with poison r, maps fresh pages at X with tag r + 1, and unmaps Y.
fn tlb_writer(readers: usize) -> ! {
    let g = G_B;
    take(g, WRITER_QUOTA);
    ks_ok(g, "mmap_4k (TLB X)", unsafe { sys_mmap_4k(VA_KS_TLB_X, TLB_PAGES) });
    tlb_fill(VA_KS_TLB_X, |page| tlb_tag(0, page));
    let mut round = 0;
    loop {
        TLB_ACK.store(0, SeqCst);
        TLB_PHASE.store(round + 1, SeqCst);
        let start = tsc();
        while TLB_ACK.load(SeqCst) < readers {
            if tsc() - start > WAIT_LIMIT {
                log::error!("self-test: kill_stress: timed out waiting for the TLB readers ({} of {} in round {})", TLB_ACK.load(SeqCst), readers, round);
                unsafe { sys_debug_exit(1) };
            }
            FIRST_BEAT[F_B].fetch_add(1, SeqCst);
            unsafe { sys_schedule() };
        }
        ks_ok(g, "unmap_4k (TLB X)", lo(|| unsafe { sys_unmap_4k(VA_KS_TLB_X, TLB_PAGES) }));
        ks_ok(g, "mmap_4k (TLB Y)", unsafe { sys_mmap_4k(VA_KS_TLB_Y, TLB_PAGES) });
        tlb_fill(VA_KS_TLB_Y, |page| tlb_poison(round, page));
        ks_ok(g, "mmap_4k (TLB X)", unsafe { sys_mmap_4k(VA_KS_TLB_X, TLB_PAGES) });
        tlb_fill(VA_KS_TLB_X, |page| tlb_tag(round + 1, page));
        ks_ok(g, "unmap_4k (TLB Y)", lo(|| unsafe { sys_unmap_4k(VA_KS_TLB_Y, TLB_PAGES) }));
        TLB_ROUNDS.fetch_add(1, SeqCst);
        FIRST_BEAT[F_B].fetch_add(1, SeqCst);
        round += 1;
    }
}

/// Starts a worker set in group `g` from the calling thread, its first thread, which holds `SET_FIRST_QUOTA` and whose slots start
/// at `base`: the endpoints of its pairs, storm and probes, and the threads, all on the caller's CPU (a new thread joins its
/// creator's queue). A bystander set (`bystander`, the group's index) adds a TLB reader and the FIFO server and callers.
fn start_set(g: usize, base: usize, bystander: Option<usize>) {
    for d in [D_PING, D_CALL, D_STORM, D_PROBE, D_FIFO] {
        ks_ok(g, "new_endpoint", lo(|| unsafe { sys_new_endpoint(d) }));
    }
    let jobs: [(usize, fn(usize) -> !, Option<usize>); 6] = [(W_PING, ping_job, Some(D_PING)), (W_PONG, pong_job, Some(D_PING)),
        (W_CALLER, caller_job, Some(D_CALL)), (W_SERVER, server_job, Some(D_CALL)), (W_STORM, storm_job, Some(D_STORM)),
        (W_QUOTA, quota_job, None)];
    for (w, job, endpoint) in jobs {
        spawn(g, base + w, job, 0, endpoint);
    }
    if let Some(i) = bystander {
        spawn(g, base + W_READER, reader_job, 0, None);
        spawn(g, base + W_FIFO, fifo_server_job, i, Some(D_FIFO));
        for k in 0..FIFO_CALLERS {
            spawn(g, base + W_FIFO + 1 + k, fifo_caller_job, i * FIFO_CALLERS + k, Some(D_FIFO));
        }
    }
}

/// The FIFO server of bystander group `ARG`, holding the group's FIFO endpoint in descriptor 0: per round, lets the callers call
/// one after the other while it does not receive, then takes their calls and checks that they arrive in calling order.
fn fifo_server_job(slot: usize) -> ! {
    let (g, i) = (GROUP[slot].load(SeqCst), ARG[slot].load(SeqCst));
    let mut round = 1;
    loop {
        FIFO_GO[i].store(round, SeqCst);
        let start = tsc();
        while FIFO_CALLED[i][FIFO_CALLERS - 1].load(SeqCst) != round {
            if tsc() - start > WAIT_LIMIT {
                log::error!("self-test: kill_stress: timed out waiting for the FIFO callers of group {} in round {}", i, round);
                unsafe { sys_debug_exit(1) };
            }
            beat(slot);
            unsafe { sys_schedule() };
        }
        // The last caller may still be between its turn and its call.
        for _ in 0..2 {
            unsafe { sys_schedule() };
        }
        let mut order = [0usize; FIFO_CALLERS];
        for o in order.iter_mut() {
            let v = ks_ok(g, "receive_call (FIFO)", unsafe { sys_receive_call(0) });
            if v / 4 != round {
                log::error!("self-test: kill_stress: the FIFO server of group {} got a call of round {} in round {}", i, v / 4, round);
                unsafe { sys_debug_exit(1) };
            }
            *o = v % 4;
            ks_ok(g, "reply_usize (FIFO)", unsafe { sys_reply_usize(v + 1) });
        }
        if order != [0, 1, 2] && FIFO_MISORDERED.fetch_add(1, SeqCst) >= 1 {
            log::error!("self-test: kill_stress: the FIFO server of group {} took its callers in the order {:?} in round {}, a second misordered \
                round of the stage", i, order, round);
            unsafe { sys_debug_exit(1) };
        }
        FIFO_ROUNDS.fetch_add(1, SeqCst);
        beat(slot);
        round += 1;
    }
}

/// FIFO caller `ARG % FIFO_CALLERS` of bystander group `ARG / FIFO_CALLERS`, holding the group's FIFO endpoint in descriptor 0:
/// calls once per round, after the previous caller of the group called in that round.
fn fifo_caller_job(slot: usize) -> ! {
    let (g, a) = (GROUP[slot].load(SeqCst), ARG[slot].load(SeqCst));
    let (i, k) = (a / FIFO_CALLERS, a % FIFO_CALLERS);
    let mut last = 0;
    loop {
        let round = FIFO_GO[i].load(SeqCst);
        if round != last && (k == 0 || FIFO_CALLED[i][k - 1].load(SeqCst) == round) {
            FIFO_CALLED[i][k].store(round, SeqCst);
            let got = ks_ok(g, "call_usize (FIFO)", unsafe { sys_call_usize(0, round * 4 + k) });
            if got != round * 4 + k + 1 {
                log::error!("self-test: kill_stress: FIFO caller {} of group {} was answered {} in round {}", k, i, got, round);
                unsafe { sys_debug_exit(1) };
            }
            last = round;
        }
        beat(slot);
        unsafe { sys_schedule() };
    }
}

/// Waits on the placement endpoint of BC CPU `i`, held in descriptor `d`, until that CPU's keeper wakes this thread there.
fn goto(g: usize, i: usize, d: usize) {
    if current_cpu() == BC_CPUS[i].load(SeqCst) {
        return;
    }
    PLACE[i].fetch_add(1, SeqCst);
    ks_ok(g, "receive_empty (placement)", unsafe { sys_receive_empty(d) });
    if current_cpu() != BC_CPUS[i].load(SeqCst) {
        log::error!("self-test: kill_stress: a thread placed on CPU {} runs on CPU {}", BC_CPUS[i].load(SeqCst), current_cpu());
        unsafe { sys_debug_exit(1) };
    }
}

/// A keeper of M's process on BC CPU `ARG`, holding that CPU's placement endpoint in descriptor 0: wakes every thread waiting there.
fn keeper_job(slot: usize) -> ! {
    let i = ARG[slot].load(SeqCst);
    loop {
        KEEPER_CPU[i].store(current_cpu(), SeqCst);
        while PLACE[i].load(SeqCst) > 0 {
            let ret = unsafe { sys_send_empty_no_block(0) };
            if ret >= 0 {
                PLACE[i].fetch_sub(1, SeqCst);
            } else if error_name(ret) == "ErrorIpcNoPeer" {
                break;
            } else {
                ks_ok(G_B, "send_empty_no_block (placement)", ret);
            }
        }
        beat(slot);
        unsafe { sys_schedule() };
    }
}

/// A group leader of B, holding the placement endpoint of BC CPU `ARG` in descriptor 0: goes there, starts its set, and maps.
fn leader_job(slot: usize) -> ! {
    let i = ARG[slot].load(SeqCst);
    goto(G_B, i, 0);
    take(G_B, SET_FIRST_QUOTA + STORM_CHILD_QUOTA);
    start_set(G_B, slot - W_FIRST, Some(i));
    GROUPS_STARTED.fetch_add(1, SeqCst);
    mapper(G_B, slot, Some(slot - W_FIRST + W_PROBE), &BEAT[slot])
}

/// B's first thread, holding BC's endpoint E in descriptor 0: receives the placement endpoints of all BC CPUs from M over E, maps
/// B's stacks, starts a leader per BC CPU, and runs the TLB writer.
extern "C" fn b_first() -> ! {
    let groups = BC_COUNT.load(SeqCst);
    let stack_pages = groups * SET_SLOTS * KS_STACK / 4096;
    ks_ok(G_B, "alloc_quota_4k (B)", lo(|| unsafe { sys_alloc_quota_4k(b_draw(groups)) }));
    take(G_B, stack_map_quota(stack_pages) + groups);
    for i in 0..groups {
        ks_ok(G_B, "receive_endpoint (placement)", unsafe { sys_receive_endpoint(0, 1 + i) });
    }
    map_stacks(G_B, 0, groups * SET_SLOTS);
    for i in 0..groups {
        spawn(G_B, i * SET_SLOTS + W_FIRST, leader_job, i, Some(1 + i));
    }
    let start = tsc();
    while TLB_READERS.load(SeqCst) < groups {
        if tsc() - start > WAIT_LIMIT {
            fail("kill_stress: waiting for the TLB readers to start", TLB_READERS.load(SeqCst) as isize);
        }
        unsafe { sys_schedule() };
    }
    tlb_writer(groups)
}

/// What B draws from BC's pool.
fn b_draw(groups: usize) -> usize {
    stack_map_quota(groups * SET_SLOTS * KS_STACK / 4096) + groups + WRITER_QUOTA + groups * (SET_FIRST_QUOTA + 2 * STORM_CHILD_QUOTA + 16)
}

/// The one-thread child process of V and of VC's root process: draws its quota and maps.
extern "C" fn v_child_first() -> ! {
    draw(G_V, CHILD_DRAW);
    V_CHILD_READY.store(true, SeqCst);
    mapper(G_V, KS_SLOTS, None, &FIRST_BEAT[F_VCHILD])
}

extern "C" fn vc_child_first() -> ! {
    draw(G_VC, CHILD_DRAW);
    VC_CHILD_READY.store(true, SeqCst);
    mapper(G_VC, KS_SLOTS, None, &FIRST_BEAT[F_VCCHILD])
}
static V_CHILD_READY: AtomicBool = AtomicBool::new(false);
static VC_CHILD_READY: AtomicBool = AtomicBool::new(false);

/// The victim process's first thread, holding the placement endpoint of its BC CPU in descriptor 0: goes there, draws its quota,
/// maps its stacks, starts its set and its child process, and maps.
extern "C" fn v_first() -> ! {
    let (image, pages) = image_range();
    let i = ARG[V_SLOTS + W_FIRST].load(SeqCst);
    goto(G_V, i, 0);
    ks_ok(G_V, "alloc_quota_4k (V)", lo(|| unsafe { sys_alloc_quota_4k(set_draw() + process_cost()) }));
    take(G_V, SET_FIRST_QUOTA + stack_map_quota(SET_SLOTS * KS_STACK / 4096) + process_cost());
    map_stacks(G_V, V_SLOTS, SET_SLOTS);
    start_set(G_V, V_SLOTS, None);
    V_CHILD_READY.store(false, SeqCst);
    ks_ok(G_V, "new_process (V's child)", unsafe { sys_new_process(image, pages, entry(v_child_first), first_stack(F_VCHILD), false) });
    let start = tsc();
    while !V_CHILD_READY.load(SeqCst) {
        if tsc() - start > WAIT_LIMIT {
            fail("kill_stress: waiting for the victim's child process", 0);
        }
        unsafe { sys_schedule() };
    }
    V_READY.store(true, SeqCst);
    mapper(G_V, V_SLOTS, Some(V_SLOTS + W_PROBE), &FIRST_BEAT[F_V])
}

/// VC's root thread, holding dom0's VC endpoint in descriptor 0, on VC's first CPU: receives and brings online VC's other CPUs,
/// draws its quota, maps its stacks, starts its set and a child process, and maps.
extern "C" fn vc_first() -> ! {
    let (image, pages) = image_range();
    for _ in 1..VC_COUNT.load(SeqCst) {
        let cpu = ks_ok(G_VC, "receive_cpu", unsafe { sys_receive_cpu(0) });
        ks_ok(G_VC, "cpu_online", unsafe { sys_cpu_online(cpu) });
    }
    ks_ok(G_VC, "alloc_quota_4k (VC)", unsafe { sys_alloc_quota_4k(set_draw() + process_cost()) });
    take(G_VC, SET_FIRST_QUOTA + stack_map_quota(SET_SLOTS * KS_STACK / 4096) + process_cost());
    map_stacks(G_VC, VC_SLOTS, SET_SLOTS);
    start_set(G_VC, VC_SLOTS, None);
    VC_CHILD_READY.store(false, SeqCst);
    ks_ok(G_VC, "new_process (VC's child)", unsafe { sys_new_process(image, pages, entry(vc_child_first), first_stack(F_VCCHILD), false) });
    let start = tsc();
    while !VC_CHILD_READY.load(SeqCst) {
        if tsc() - start > WAIT_LIMIT {
            fail("kill_stress: waiting for the victim container's child process", 0);
        }
        unsafe { sys_schedule() };
    }
    VC_READY.store(true, SeqCst);
    mapper(G_VC, VC_SLOTS, Some(VC_SLOTS + W_PROBE), &FIRST_BEAT[F_VC])
}

/// The beat counts of a worker set's beating slots and of its first threads.
fn set_beats(base: usize, firsts: [usize; 2]) -> [u64; 9] {
    let mut b = [0u64; 9];
    for (k, w) in W_BEATING.iter().enumerate() {
        b[k] = BEAT[base + w].load(SeqCst);
    }
    b[7] = FIRST_BEAT[firsts[0]].load(SeqCst);
    b[8] = FIRST_BEAT[firsts[1]].load(SeqCst);
    b
}

fn reset_set(base: usize, firsts: [usize; 2]) {
    for w in 0..SET_SLOTS {
        BEAT[base + w].store(0, SeqCst);
    }
    for f in firsts {
        FIRST_BEAT[f].store(0, SeqCst);
    }
}

/// Waits until every beating thread of a victim set ran `n` rounds (the set's first-slot beat is the first thread's, kept in
/// `FIRST_BEAT`).
fn wait_victims_running(what: &str, base: usize, firsts: [usize; 2], n: u64) {
    let start = tsc();
    loop {
        let b = set_beats(base, firsts);
        if b[1..].iter().all(|&x| x >= n) {
            return;
        }
        if tsc() - start > WAIT_LIMIT {
            log::error!("self-test: kill_stress: timed out waiting for every thread of {} to run (beats {:?})", what, b);
            unsafe { sys_debug_exit(1) };
        }
        unsafe { sys_schedule() };
    }
}

/// Fails unless no victim thread runs after its kill returned: the beats stay as they were across 2e7 cycles.
fn expect_stopped(what: &str, base: usize, firsts: [usize; 2]) {
    let before = set_beats(base, firsts);
    let start = tsc();
    while tsc() - start < 20_000_000 {
        core::hint::spin_loop();
    }
    let after = set_beats(base, firsts);
    if before != after {
        log::error!("self-test: kill_stress: threads of {} ran after the kill returned: beats {:?} then {:?}", what, before, after);
        unsafe { sys_debug_exit(1) };
    }
}

/// The bystanders' beats: every B slot in use, the keepers, B's first thread (the TLB writer), and M.
fn bystander_beats(out: &mut [u64; KS_SLOTS + 2]) {
    for s in 0..KS_SLOTS {
        out[s] = BEAT[s].load(SeqCst);
    }
    out[KS_SLOTS] = FIRST_BEAT[F_B].load(SeqCst);
    out[KS_SLOTS + 1] = FIRST_BEAT[F_M].load(SeqCst);
}

fn bystander_slot(s: usize) -> bool {
    let groups = BC_COUNT.load(SeqCst);
    s < groups * SET_SLOTS && (W_BEATING.contains(&(s % SET_SLOTS)) || W_BYSTANDER.contains(&(s % SET_SLOTS)))
        || (KEEPER_SLOTS..KEEPER_SLOTS + groups).contains(&s)
}

/// Waits until every bystander thread made progress since `before` (generous: tick-long delays are expected); M is one unless
/// it is the caller.
fn expect_bystanders_progress(after: &str, before: &[u64; KS_SLOTS + 2], with_m: bool) {
    let start = tsc();
    loop {
        let mut now = [0u64; KS_SLOTS + 2];
        bystander_beats(&mut now);
        let stalled = (0..KS_SLOTS + 1 + with_m as usize).find(|&s| (s >= KS_SLOTS || bystander_slot(s)) && now[s] <= before[s]);
        match stalled {
            None => return,
            Some(s) if tsc() - start > 4 * WAIT_LIMIT / 25 => {
                log::error!("self-test: kill_stress: after {}: bystander {} made no progress ({} beats)", after,
                    if s < KS_SLOTS { s as isize } else { -((s - KS_SLOTS) as isize) - 1 }, now[s]);
                unsafe { sys_debug_exit(1) };
            }
            _ => unsafe {
                sys_schedule();
            },
        }
    }
}

fn ks_drain(f: unsafe fn(usize) -> isize, short: &str) -> usize {
    let mut moved = 0;
    for bit in (0..41).rev() {
        let ret = unsafe { f(1 << bit) };
        if ret >= 0 {
            moved += 1 << bit;
        } else if error_name(ret) != short {
            fail("kill_stress: a quota drain", ret);
        }
    }
    moved
}

/// All 4K quota of the calling thread's process, moved into the calling thread and counted.
fn wealth_4k() -> usize {
    ks_drain(sys_return_thread_quota_4k, "ErrorNoQuota");
    ks_drain(sys_alloc_thread_quota_4k, "ErrorNoQuota")
}

/// For dom0: its thread's and process's 4K and 2M quota moved back to its container, and the container's free 4K and 2M quota.
fn container_quota() -> (usize, usize) {
    ks_drain(sys_return_thread_quota_4k, "ErrorNoQuota");
    ks_drain(sys_return_quota_4k, "ErrorNoQuota");
    ks_drain(sys_return_thread_quota_2m, "ErrorNoQuota");
    ks_drain(sys_return_quota_2m, "ErrorNoQuota");
    let q4 = ks_drain(sys_alloc_quota_4k, "ErrorContainerQuotaInsufficient");
    ok(NR_RETURN_QUOTA_4K, unsafe { sys_return_quota_4k(q4) });
    let q2 = ks_drain(sys_alloc_quota_2m, "ErrorContainerQuotaInsufficient");
    if q2 > 0 {
        ok(NR_RETURN_QUOTA_2M, unsafe { sys_return_quota_2m(q2) });
    }
    (q4, q2)
}

/// BC's root thread M on BC's first CPU, holding dom0's BC endpoint in descriptor 0: receives BC's other CPUs, places a keeper on
/// each (a new keeper is the only queued thread when its CPU comes online and pulls it; M spins meanwhile), starts B, hands B the
/// placement endpoints, and runs the process kills. Afterwards it beats as a bystander until BC's kill.
extern "C" fn m_first() -> ! {
    let (image, pages) = image_range();
    let groups = BC_COUNT.load(SeqCst);
    let g = G_B;
    // The keepers' stacks and thread pages, the placement endpoints and E, and B's and every victim's creation.
    draw(g, stack_map_quota(groups * KS_STACK / 4096) + 2 * groups + 1 + 2 * process_cost());
    for i in 1..groups {
        let cpu = ks_ok(g, "receive_cpu", unsafe { sys_receive_cpu(0) });
        if cpu != BC_CPUS[i].load(SeqCst) {
            fail("kill_stress: M received another CPU", cpu as isize);
        }
    }
    for i in 0..=groups {
        ks_ok(g, "new_endpoint (placement)", unsafe { sys_new_endpoint(1 + i) });
    }
    map_stacks(g, KEEPER_SLOTS, groups);
    for i in (0..groups).rev() {
        spawn(g, KEEPER_SLOTS + i, keeper_job, i, Some(1 + i));
        if i > 0 {
            ks_ok(g, "cpu_online", unsafe { sys_cpu_online(BC_CPUS[i].load(SeqCst)) });
            let start = tsc();
            while KEEPER_CPU[i].load(SeqCst) != BC_CPUS[i].load(SeqCst) {
                if tsc() - start > WAIT_LIMIT {
                    fail("kill_stress: placing a keeper", KEEPER_CPU[i].load(SeqCst) as isize);
                }
                core::hint::spin_loop();
            }
        }
    }
    let ret = unsafe { sys_new_process_with_endpoint(image, pages, 1 + groups, entry(b_first), first_stack(F_B), false) };
    ks_ok(g, "new_process_with_endpoint (B)", ret);
    for i in 0..groups {
        ks_ok(g, "send_endpoint (placement)", unsafe { sys_send_endpoint(1 + groups, 1 + i) });
    }
    let start = tsc();
    while GROUPS_STARTED.load(SeqCst) < groups || TLB_ROUNDS.load(SeqCst) < 2 {
        if tsc() - start > WAIT_LIMIT {
            fail("kill_stress: waiting for the bystanders to start", GROUPS_STARTED.load(SeqCst) as isize);
        }
        FIRST_BEAT[F_M].fetch_add(1, SeqCst);
        unsafe { sys_schedule() };
    }
    BC_READY.store(true, SeqCst);
    let (mut min_gain, mut max_gain) = (isize::MAX, isize::MIN);
    for round in 0..KS_PROCESS_ROUNDS {
        let i = 1 + round % (groups - 1);
        let mut before = [0u64; KS_SLOTS + 2];
        bystander_beats(&mut before);
        reset_set(V_SLOTS, [F_V, F_VCHILD]);
        V_READY.store(false, SeqCst);
        KILLING[G_V].store(false, SeqCst);
        ARG[V_SLOTS + W_FIRST].store(i, SeqCst);
        let w0 = wealth_4k();
        let ret = unsafe { sys_new_process_with_endpoint(image, pages, 1 + i, entry(v_first), first_stack(F_V), false) };
        ks_ok(g, "new_process_with_endpoint (V)", ret);
        let start = tsc();
        while !V_READY.load(SeqCst) {
            if tsc() - start > WAIT_LIMIT {
                fail("kill_stress: waiting for the victim process", round as isize);
            }
            FIRST_BEAT[F_M].fetch_add(1, SeqCst);
            unsafe { sys_schedule() };
        }
        wait_victims_running("the victim process", V_SLOTS, [F_V, F_VCHILD], 20);
        KILLING[G_V].store(true, SeqCst);
        // B is M's child 0, V child 1.
        ok(NR_KILL_PROCESS, unsafe { sys_kill_process(1) });
        expect_stopped("the victim process", V_SLOTS, [F_V, F_VCHILD]);
        expect_error("kill_process after the victim's kill", unsafe { sys_kill_process(1) }, "ErrorInvalidChild");
        let w1 = wealth_4k();
        let gain = w1 as isize - w0 as isize - victim_draw() as isize;
        if !(-1..=2).contains(&gain) {
            log::error!("self-test: kill_stress: after killing a victim process the killer's process holds {} 4K quota, {} before and {} drawn by the \
                victim: {:+}", w1, w0, victim_draw(), gain);
            unsafe { sys_debug_exit(1) };
        }
        min_gain = min_gain.min(gain);
        max_gain = max_gain.max(gain);
        // Back to the pool what the victim drew.
        let back = w1 - w0;
        ok(NR_RETURN_THREAD_QUOTA_4K, unsafe { sys_return_thread_quota_4k(back) });
        ok(NR_RETURN_QUOTA_4K, unsafe { sys_return_quota_4k(back) });
        expect_bystanders_progress("a process kill", &before, false);
    }
    M_REPORT[0].store(KS_PROCESS_ROUNDS, SeqCst);
    M_REPORT[1].store((min_gain + 1) as usize, SeqCst);
    M_REPORT[2].store((max_gain + 1) as usize, SeqCst);
    M_DONE.store(true, SeqCst);
    loop {
        FIRST_BEAT[F_M].fetch_add(1, SeqCst);
        unsafe { sys_schedule() };
    }
}

/// dom0's own probe: a thread of dom0 with dom0's probe endpoint as its pager reads `va`, just unmapped; dom0 takes the fault.
extern "C" fn dom0_probe() -> ! {
    ok(NR_SET_PAGER, unsafe { sys_set_pager(0) });
    let v = unsafe { (DOM0_PROBE_VA.load(SeqCst) as *const u64).read_volatile() };
    let ret = unsafe { sys_call_usize(0, PROBE_READ | (v as usize & 0xffff_ffff)) };
    fail("dom0's probe read an unmapped page and called", ret)
}
static DOM0_PROBE_VA: AtomicUsize = AtomicUsize::new(0);

/// dom0 between container rounds: maps a fresh 2M page, checks it reads 0, tags it, unmaps it and probes the VA, and waits until
/// all quota it moved is back in its container (the probe's thread page returns when the ended probe next runs, after the reply).
/// Returns whether it ran (dom0's container may have no 2M quota left).
fn dom0_2m_probe(round: usize) -> bool {
    let before = container_quota();
    if unsafe { sys_alloc_quota_2m(1) } < 0 {
        return false;
    }
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(1) });
    fund(4);
    ok(NR_MMAP_2M, unsafe { sys_mmap_2m(VA_KS_2M, 1) });
    for off in [0, SIZE_2M / 2, SIZE_2M - 8] {
        let p = (VA_KS_2M + off) as *mut u64;
        let got = unsafe { p.read_volatile() };
        if got != 0 {
            bad_word("dom0's fresh 2M page", p as usize, got, 0);
        }
        unsafe { p.write_volatile(tag(3, 0, round, off >> 12, 0)) };
    }
    ok(NR_UNMAP_2M, unsafe { sys_unmap_2m(VA_KS_2M, 1) });
    DOM0_PROBE_VA.store(VA_KS_2M + SIZE_2M / 2, SeqCst);
    fund(1);
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe {
        sys_new_thread_with_endpoint(KS_PROBE_ENDPOINT, entry(dom0_probe), (&raw const KS_PROBE_STACK) as usize + 16384 - 8, false)
    });
    let fault = unsafe { syscall1(NR_RECEIVE_CALL, KS_PROBE_ENDPOINT) };
    let error_code = ok(NR_RECEIVE_CALL, fault.rax);
    if error_code & PROBE_READ == PROBE_READ || error_code & 1 != 0 || fault.rdx != VA_KS_2M + SIZE_2M / 2 {
        log::error!("self-test: kill_stress: dom0's probe of its unmapped 2M page got {:#x} at {:#x}: {}", error_code, fault.rdx,
            if error_code & PROBE_READ == PROBE_READ { "the read succeeded, the 2M leaf is still in place" } else { "not a not-present fault there" });
        unsafe { sys_debug_exit(1) };
    }
    ok(NR_REPLY_USIZE, unsafe { sys_reply_usize(1) });
    let start = tsc();
    loop {
        let now = container_quota();
        if now == before {
            return true;
        }
        if tsc() - start > WAIT_LIMIT {
            log::error!("self-test: kill_stress: dom0's container holds {:?} (4K, 2M) quota after its 2M probe, {:?} before", now, before);
            unsafe { sys_debug_exit(1) };
        }
        unsafe { sys_schedule() };
    }
}

/// Maps and unmaps dom0's 2M page once, which builds the page-table page of its VA (it stays), before the quota counts begin.
fn dom0_2m_warm_up() {
    if unsafe { sys_alloc_quota_2m(1) } < 0 {
        return;
    }
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(1) });
    fund(4);
    ok(NR_MMAP_2M, unsafe { sys_mmap_2m(VA_KS_2M, 1) });
    ok(NR_UNMAP_2M, unsafe { sys_unmap_2m(VA_KS_2M, 1) });
}

/// The stage; `ticks` is the tick probe's result. Needs SMP 4 or more.
pub(crate) fn test_kill_stress(ticks: bool) {
    if !ticks {
        check_skipped("kill_stress", "no timer tick: the stress needs ticks and is not a test of the no-timer kernel");
        return;
    }
    let (image, pages) = image_range();
    let keep = current_cpu();
    let n = NCPUS.load(SeqCst);
    let mut others = [0usize; NUM_CPUS];
    let mut count = 0;
    for c in 0..n {
        if c != keep {
            others[count] = c;
            count += 1;
        }
    }
    let groups = ((count + 1) / 2).clamp(2, KS_MAX_GROUPS);
    let vc = (count - groups).min(NUM_CPUS);
    if vc == 0 {
        fail("kill_stress needs 4 CPUs or more", n as isize);
    }
    BC_COUNT.store(groups, SeqCst);
    VC_COUNT.store(vc, SeqCst);
    for i in 0..groups {
        BC_CPUS[i].store(others[i], SeqCst);
    }
    for i in 0..vc {
        VC_CPUS[i].store(others[groups + i], SeqCst);
    }
    for &c in &others[..count] {
        wait_off(c);
    }
    fund(3);
    for d in [KS_BC_ENDPOINT, KS_VC_ENDPOINT, KS_PROBE_ENDPOINT] {
        ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(d) });
    }
    dom0_2m_warm_up();
    let mut probes_2m = dom0_2m_probe(0) as usize;
    let start_quota = container_quota();
    let start_tsc = tsc();

    let bc_funding = CONTAINER_PROCESS_QUOTA + stack_map_quota(groups * KS_STACK / 4096) + 2 * groups + 1 + 2 * process_cost()
        + b_draw(groups) + victim_draw() + BC_FUNDING_EXTRA;
    fund(9 + bc_funding + 3 * pages);
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
    let ret = unsafe {
        sys_new_container_with_endpoint(image, pages, bc_funding, CONTAINER_PROCESS_QUOTA, others[0], KS_BC_ENDPOINT, entry(m_first), first_stack(F_M), false)
    };
    ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, others[0]) });
    for i in 1..groups {
        ok(NR_SEND_CPU, unsafe { sys_send_cpu(KS_BC_ENDPOINT, others[i]) });
    }
    wait_yield("the bystander container to start", || BC_READY.load(SeqCst));

    for round in 0..KS_CONTAINER_ROUNDS {
        for i in 0..vc {
            wait_off(VC_CPUS[i].load(SeqCst));
        }
        let before = container_quota();
        let vc_funding = CONTAINER_PROCESS_QUOTA + set_draw() + process_cost() + CHILD_DRAW + VC_FUNDING_EXTRA;
        fund(9 + vc_funding + 3 * pages);
        ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
        ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
        reset_set(VC_SLOTS, [F_VC, F_VCCHILD]);
        VC_READY.store(false, SeqCst);
        KILLING[G_VC].store(false, SeqCst);
        let first = VC_CPUS[0].load(SeqCst);
        let ret = unsafe {
            sys_new_container_with_endpoint(image, pages, vc_funding, CONTAINER_PROCESS_QUOTA, first, KS_VC_ENDPOINT, entry(vc_first), first_stack(F_VC), false)
        };
        ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
        // BC is dom0's child container 0, VC child 1.
        ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(1, first) });
        for i in 1..vc {
            ok(NR_SEND_CPU, unsafe { sys_send_cpu(KS_VC_ENDPOINT, VC_CPUS[i].load(SeqCst)) });
        }
        wait_yield("the victim container", || VC_READY.load(SeqCst));
        wait_victims_running("the victim container", VC_SLOTS, [F_VC, F_VCCHILD], 20);
        KILLING[G_VC].store(true, SeqCst);
        ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(1) });
        expect_stopped("the victim container", VC_SLOTS, [F_VC, F_VCCHILD]);
        expect_error("kill_container after the victim container's kill", unsafe { sys_kill_container(1) }, "ErrorInvalidChild");
        let after = container_quota();
        if after != before {
            log::error!("self-test: kill_stress: dom0's container holds {:?} (4K, 2M) quota after killing a victim container, {:?} before", after, before);
            unsafe { sys_debug_exit(1) };
        }
        probes_2m += dom0_2m_probe(round + 1) as usize;
    }

    wait_yield("the process kills in the bystander container", || M_DONE.load(SeqCst));
    let mut before = [0u64; KS_SLOTS + 2];
    bystander_beats(&mut before);
    expect_bystanders_progress("all kill rounds", &before, true);
    let (maps, probes, storms, tlb) = (MAP_ROUNDS.load(SeqCst), PROBES.load(SeqCst), STORM_CHILDREN.load(SeqCst), TLB_ROUNDS.load(SeqCst));
    KILLING[G_B].store(true, SeqCst);
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    let mut stopped = [0u64; KS_SLOTS + 2];
    bystander_beats(&mut stopped);
    let start = tsc();
    while tsc() - start < 20_000_000 {
        core::hint::spin_loop();
    }
    let mut later = [0u64; KS_SLOTS + 2];
    bystander_beats(&mut later);
    if stopped != later {
        fail("kill_stress: a bystander ran after the bystander container's kill returned", 0);
    }
    expect_error("kill_container after the bystander container's kill", unsafe { sys_kill_container(0) }, "ErrorInvalidChild");
    let end_quota = container_quota();
    if end_quota != start_quota {
        log::error!("self-test: kill_stress: dom0's container holds {:?} (4K, 2M) quota after the stage, {:?} before it", end_quota, start_quota);
        unsafe { sys_debug_exit(1) };
    }
    checked!("kill_stress", "{} process kills on {} CPUs of a bystander container (killer's quota after each: {:+} to {:+} of the victim's draw), \
        {} container kills from CPU {} onto {} CPUs, then the bystander container's kill; meanwhile {} map rounds, {} unmapped-page probes, \
        {} storm threads, {} TLB shootdown rounds, {} FIFO rounds ({} misordered), {} 2M probes by dom0, in {} Mcycles; dom0's container quota {:?} (4K, 2M) before and after",
        M_REPORT[0].load(SeqCst), groups, M_REPORT[1].load(SeqCst) as isize - 1, M_REPORT[2].load(SeqCst) as isize - 1, KS_CONTAINER_ROUNDS, keep, vc,
        maps, probes, storms, tlb, FIFO_ROUNDS.load(SeqCst), FIFO_MISORDERED.load(SeqCst), probes_2m, (tsc() - start_tsc) / 1_000_000, start_quota);
}
