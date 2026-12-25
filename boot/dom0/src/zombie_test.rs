//! The zombie test (`zombie_stress`): two threads that become zombies, one in a process killed by `kill_process` and one in the
//! root process of a container killed by `kill_container`, and two threads that fault in the same kills.
//!
//! The kernel's zombie paths. A thread becomes a zombie only when its exit is refused because a killer has already marked what the
//! exit would lock: the container for a thread of a container's root process, the process for any other thread (SystemCalls.md
//! §17, `thread_exit_refused`, zombie step). The refusal reaches the kernel in two ways: the `thread_exit` syscall (ErrorProcessKilled
//! or ErrorContainerKilled, which the trap layer turns into an idle CPU), and the exit the trap layer makes for a thread that faults
//! in ring 3 (`fault_exit` and `exit_current_thread` in boot/kernel/src/syscalls/mod.rs). Both count `zombie threads` in the
//! kernel's exit line. The zombie is on no CPU and in no queue; only its killer reclaims it, in the zombie victim step of the kill
//! walk (§18), which `kill_process` and `kill_container` share. A thread the walk has already reached is no zombie: if it runs, the
//! killer marks its CPU and forces the CPU to idle with the running-to-idle IPI, and an exit that meets that mark is refused on it
//! (CpuIdle, not counted); a marked thread's `thread_exit` returns ErrorThreadKilled. Zombie *processes* and *containers* are another
//! matter: a process whose last thread exits, and a container whose root process does, are zombies until their parent kills them
//! (`test_exit_process`, `test_exit_container`); every kill also turns the processes it empties into zombies before it retires them.
//!
//! Each victim polls `new_endpoint` into its occupied descriptor 0 without yielding until the call fails with ErrorProcessKilled or
//! ErrorContainerKilled (the kill's first step marked its process or container), records the TSC, and exits at once: by `thread_exit`
//! (victims 0 and 2) or by a fault (`ud2`, victims 1 and 3). The kill walk takes the children of the victim's process first (depth
//! first, bottom up) and reaches the victim only after them, so each victim's process has a child process that holds `ZS_PAGES`
//! mapped pages and `ZS_BLOCKED` blocked threads. Measured with a probe of the kernel's exit results (2026-12-25, 8 boots, SMP 4,
//! with and without `fp_save=xsaveopt`): the walk reached the victims' CPUs 47k to 140k TSC cycles after the victim saw the mark,
//! a `thread_exit` victim entered the kernel within 2k cycles, and every `thread_exit` victim became a zombie (ErrorProcessKilled,
//! ErrorContainerKilled). A fault victim never does: the trap layer prints a warning line for a ring-3 fault before it makes the
//! exit (`exit_faulting_thread`), with interrupts off, and that line took 4.2M to 5.5M cycles of serial output, so the walk has
//! marked the victim's CPU by then and the exit is refused on the mark (CpuIdle). The fault victims therefore check that a fault in
//! a dying process or container ends without harm, not the fault path's zombie arm, which this self-test does not reach.
//!
//! What dom0 checks, and what it cannot see. Neither a zombie nor a thread whose exit was refused on its CPU's mark returns to ring
//! 3, so user space cannot tell them apart. dom0 checks that every victim saw its kill and that each `thread_exit` victim reached
//! its exit within the first half of its kill, and adds the two `thread_exit` victims to the count that boot/run.sh requires of the
//! kernel's `zombie threads` (at least what dom0's last line names). Not checked from user space: the instant between a victim's
//! last instruction and its `thread_exit` taking its CPU's lock; a host that deschedules the vCPU there for longer than the walk's
//! lead (47k cycles or more) makes that exit refused instead of a zombie, and the kernel's count then fails the boot rather than
//! letting it pass wrongly. Other self-tests (the FP zombie test, the kills of the kill stress) add zombies the count does not
//! include, so it is a lower bound.
//!
//! The container gets `ZS_CPU_A` and `ZS_CPU_B`. Its root thread runs on A and is the killer of the process rounds; a keeper thread
//! of the root process runs on B, where it creates each round's victim process, so the victim and its memory holder run on B; for
//! the container kill the root thread and the keeper are the two victims, on A and B, and the memory holder runs on A.

use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use super::*;

/// The CPUs of the zombie test container: the first one it is created with, and the one dom0 sends it.
const ZS_CPU_A: usize = 2;
const ZS_CPU_B: usize = EXIT_CPU;
/// What a memory holder maps (in one 2M region of L4 index 1, outside dom0's image) in chunks of `ZS_CHUNK` pages, and its threads,
/// all blocked for good on the container's endpoint.
const ZS_PAGES: usize = 512;
const ZS_CHUNK: usize = 64;
const ZS_BLOCKED: usize = 4;
const VA_ZS: usize = 0xd0_0000_0000;
/// The victims, in the order they exit: the process victim exiting by `thread_exit`, the one exiting by a fault, then in the
/// container kill the root thread (`thread_exit`) and the keeper (fault).
const ZS_VICTIMS: usize = 4;
const ZS_VICTIM_NAMES: [&str; ZS_VICTIMS] = ["a thread of a killed process by thread_exit", "a thread of a killed process by a #UD fault",
    "the root thread of a killed container by thread_exit", "a root-process thread of a killed container by a #UD fault"];
/// The victims that exit by `thread_exit` and become zombies; the others fault (see the module comment).
const ZS_ZOMBIES: [usize; 2] = [0, 2];
/// Attempts at the whole test: a `thread_exit` victim delayed past the first half of its kill (a host preempting its vCPU) fails one
/// attempt.
const ZS_ATTEMPTS: usize = 3;
/// Stacks: 0 the root thread, 1 the keeper, 2 the process victim, 3-6 the threads of its memory holder, 7-10 the threads of the
/// root process's memory holder.
const ZS_HOLDER_STACKS: [usize; 2] = [3, 7];
static mut ZS_STACKS: [[u8; 16384]; 11] = [[0; 16384]; 11];

/// The process round (0 or 1) the keeper and the process victim run.
static ZS_ROUND: AtomicUsize = AtomicUsize::new(0);
/// The keeper's command: 1 and 2 create the victim process of round 0 and 1, 3 polls for the container kill.
static ZS_KEEPER_CMD: AtomicUsize = AtomicUsize::new(0);
static ZS_KEEPER_CPU: AtomicUsize = AtomicUsize::new(usize::MAX);
/// The first stack of the next memory holder's threads, and how many of them are blocked.
static ZS_HOLDER_BASE: AtomicUsize = AtomicUsize::new(0);
static ZS_HELD: AtomicUsize = AtomicUsize::new(0);
/// Per victim: polling started; the TSC when it saw its process or container marked, right before its exit (0 before); the TSC
/// right before and right after its kill syscall.
static ZS_POLLING: [AtomicBool; ZS_VICTIMS] = [const { AtomicBool::new(false) }; ZS_VICTIMS];
static ZS_EXIT_TSC: [AtomicU64; ZS_VICTIMS] = [const { AtomicU64::new(0) }; ZS_VICTIMS];
static ZS_KILL_START: [AtomicU64; ZS_VICTIMS] = [const { AtomicU64::new(0) }; ZS_VICTIMS];
static ZS_KILL_END: [AtomicU64; ZS_VICTIMS] = [const { AtomicU64::new(0) }; ZS_VICTIMS];

fn zs_stack(i: usize) -> usize {
    unsafe { (&raw const ZS_STACKS).cast::<[u8; 16384]>().add(i) as usize + 16384 - 8 }
}

fn tsc() -> u64 {
    unsafe { core::arch::x86_64::_rdtsc() }
}

/// Spins without a syscall until `done` holds, failing after `WAIT_LIMIT`.
fn spin_until(what: &str, done: impl Fn() -> bool) {
    let start = tsc();
    while !done() {
        if tsc() - start > WAIT_LIMIT {
            log::error!("self-test: timed out waiting for {}", what);
            unsafe { sys_debug_exit(1) };
        }
        core::hint::spin_loop();
    }
}

/// The 4K quota a process creation sharing dom0's image needs.
fn process_cost() -> usize {
    6 + 3 * image_range().1
}

/// A memory holder's 4K quota: its pages, their L2 and L1 pages, the four per page that each chunk's `mmap_4k` checks for, and the
/// thread pages of its other threads.
const ZS_HOLDER_QUOTA: usize = ZS_PAGES + 2 + 4 * ZS_CHUNK + ZS_BLOCKED;

/// `fund` for a thread of a child process, whose `alloc_quota_4k` meets ErrorContainerLockOrderConflict while a thread of the root
/// process holds the container (SystemCalls.md R9): it retries.
fn fund_child(amount: usize) {
    ok(NR_ALLOC_QUOTA_4K, retry("alloc_quota_4k in a child process", "ErrorContainerLockOrderConflict", || unsafe { sys_alloc_quota_4k(amount) }));
    ok(NR_ALLOC_THREAD_QUOTA_4K, unsafe { sys_alloc_thread_quota_4k(amount) });
}

/// Victim `i`: polls `new_endpoint` into its occupied descriptor 0 without yielding until it fails with `marked`, records the TSC,
/// and exits, by `thread_exit` or by `ud2`.
fn zs_poll_and_exit(i: usize, marked: &str, by_fault: bool) -> ! {
    ZS_POLLING[i].store(true, Ordering::SeqCst);
    loop {
        let ret = unsafe { sys_new_endpoint(0) };
        let name = error_name(ret);
        if name == marked {
            break;
        }
        if name != "ErrorIpcEndpointTargetInUse" && name != "ErrorContainerLockOrderConflict" {
            fail("new_endpoint of a zombie test victim", ret);
        }
    }
    ZS_EXIT_TSC[i].store(tsc(), Ordering::SeqCst);
    if by_fault {
        unsafe { core::arch::asm!("ud2") };
    }
    let ret = unsafe { syscall0(NR_THREAD_EXIT) }.rax;
    fail("a zombie test victim came back from its exit", ret)
}

/// The root thread of the zombie test container on `ZS_CPU_A`, holding dom0's endpoint in descriptor 0. Creates the container's own
/// endpoint in descriptor 1, receives `ZS_CPU_B` and places the keeper there (the keeper is the only queued thread when B comes
/// online and pulls it; this thread spins meanwhile). Kills the victim process of each process round once it polls, then makes the
/// root process's memory holder, lets the keeper poll, and polls itself for the container kill.
extern "C" fn zs_root() -> ! {
    let (image, pages) = image_range();
    fund(2 + process_cost());
    ok(NR_NEW_ENDPOINT, unsafe { sys_new_endpoint(1) });
    let cpu = ok(NR_RECEIVE_CPU, unsafe { sys_receive_cpu(0) });
    if cpu != ZS_CPU_B {
        fail("receive_cpu in the zombie test container", cpu as isize);
    }
    ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(1, entry(zs_keeper), zs_stack(1), false) });
    ok(NR_CPU_ONLINE, unsafe { sys_cpu_online(ZS_CPU_B) });
    spin_until("the zombie test keeper on its CPU", || ZS_KEEPER_CPU.load(Ordering::SeqCst) == ZS_CPU_B);
    if current_cpu() != ZS_CPU_A {
        fail("the zombie test container's root thread left its CPU", current_cpu() as isize);
    }
    for round in 0..2 {
        ZS_ROUND.store(round, Ordering::SeqCst);
        ZS_KEEPER_CMD.store(round + 1, Ordering::SeqCst);
        wait_yield("a zombie test victim process to poll", || ZS_POLLING[round].load(Ordering::SeqCst));
        ZS_KILL_START[round].store(tsc(), Ordering::SeqCst);
        ok(NR_KILL_PROCESS, unsafe { sys_kill_process(0) });
        ZS_KILL_END[round].store(tsc(), Ordering::SeqCst);
        expect_error("kill_process after a zombie test round", unsafe { sys_kill_process(0) }, "ErrorInvalidChild");
    }
    ZS_HOLDER_BASE.store(ZS_HOLDER_STACKS[1], Ordering::SeqCst);
    ZS_HELD.store(0, Ordering::SeqCst);
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, unsafe { sys_new_process_with_endpoint(image, pages, 1, entry(zs_holder), zs_stack(ZS_HOLDER_STACKS[1]), false) });
    wait_yield("the root process's memory holder of the zombie test", || ZS_HELD.load(Ordering::SeqCst) == ZS_BLOCKED);
    ZS_KEEPER_CMD.store(3, Ordering::SeqCst);
    spin_until("the zombie test keeper to poll", || ZS_POLLING[3].load(Ordering::SeqCst));
    zs_poll_and_exit(2, "ErrorContainerKilled", false)
}

/// The keeper, a thread of the root process on `ZS_CPU_B` holding the container's endpoint in descriptor 0: creates each round's
/// victim process there (whose first thread joins this CPU's queue), yields while the round runs, and for the container kill polls.
extern "C" fn zs_keeper() -> ! {
    let (image, pages) = image_range();
    fund(2 * process_cost());
    ZS_KEEPER_CPU.store(current_cpu(), Ordering::SeqCst);
    let mut created = 0;
    loop {
        let cmd = ZS_KEEPER_CMD.load(Ordering::SeqCst);
        if cmd == 3 {
            break;
        }
        if cmd > created {
            ok(NR_NEW_PROCESS_WITH_ENDPOINT, unsafe { sys_new_process_with_endpoint(image, pages, 0, entry(zs_process_victim), zs_stack(2), false) });
            created = cmd;
        }
        let _ = unsafe { sys_schedule() };
    }
    zs_poll_and_exit(3, "ErrorContainerKilled", true)
}

/// The first thread of a victim process, holding the container's endpoint in descriptor 0: makes its memory holder (on this CPU),
/// yields until the holder's threads are blocked, then polls; round 0 exits by `thread_exit`, round 1 by a fault.
extern "C" fn zs_process_victim() -> ! {
    let (image, pages) = image_range();
    let round = ZS_ROUND.load(Ordering::SeqCst);
    fund_child(process_cost());
    ZS_HOLDER_BASE.store(ZS_HOLDER_STACKS[0], Ordering::SeqCst);
    ZS_HELD.store(0, Ordering::SeqCst);
    ok(NR_NEW_PROCESS_WITH_ENDPOINT, unsafe { sys_new_process_with_endpoint(image, pages, 0, entry(zs_holder), zs_stack(ZS_HOLDER_STACKS[0]), false) });
    wait_yield("a zombie test memory holder", || ZS_HELD.load(Ordering::SeqCst) == ZS_BLOCKED);
    zs_poll_and_exit(round, "ErrorProcessKilled", round == 1)
}

/// The first thread of a memory holder, a child process of a victim's process holding the container's endpoint in descriptor 0:
/// maps `ZS_PAGES` pages, starts `ZS_BLOCKED - 1` more threads, and all of them block on the endpoint, on which nobody sends.
extern "C" fn zs_holder() -> ! {
    let base = ZS_HOLDER_BASE.load(Ordering::SeqCst);
    fund_child(ZS_HOLDER_QUOTA);
    for chunk in 0..ZS_PAGES / ZS_CHUNK {
        ok(NR_MMAP_4K, unsafe { sys_mmap_4k(VA_ZS + chunk * ZS_CHUNK * 4096, ZS_CHUNK) });
    }
    for i in 1..ZS_BLOCKED {
        ok(NR_NEW_THREAD_WITH_ENDPOINT, unsafe { sys_new_thread_with_endpoint(0, entry(zs_blocked), zs_stack(base + i), false) });
    }
    zs_blocked()
}

extern "C" fn zs_blocked() -> ! {
    ZS_HELD.fetch_add(1, Ordering::SeqCst);
    let ret = unsafe { sys_receive_empty(0) };
    fail("a blocked thread of a zombie test memory holder was woken", ret)
}

/// One attempt: runs the zombie test container, killing it once its root thread polls. Returns the victims' exit times in per mille
/// of their kills when every `thread_exit` victim exited within the first half of its kill.
fn zs_attempt() -> Option<[u64; ZS_VICTIMS]> {
    let (image, pages) = image_range();
    ZS_KEEPER_CMD.store(0, Ordering::SeqCst);
    ZS_KEEPER_CPU.store(usize::MAX, Ordering::SeqCst);
    for i in 0..ZS_VICTIMS {
        ZS_POLLING[i].store(false, Ordering::SeqCst);
        for t in [&ZS_EXIT_TSC[i], &ZS_KILL_START[i], &ZS_KILL_END[i]] {
            t.store(0, Ordering::SeqCst);
        }
    }
    let cost = process_cost();
    // The root thread's 2 + cost, the keeper's 2 cost, the two victim processes' cost each, and three memory holders.
    let funding = CONTAINER_PROCESS_QUOTA + 2 + 5 * cost + 3 * ZS_HOLDER_QUOTA;
    fund(9 + funding + 3 * pages);
    ok(NR_ALLOC_QUOTA_2M, unsafe { sys_alloc_quota_2m(2) });
    ok(NR_ALLOC_THREAD_QUOTA_2M, unsafe { sys_alloc_thread_quota_2m(2) });
    wait_off(ZS_CPU_A);
    wait_off(ZS_CPU_B);
    let ret = unsafe {
        sys_new_container_with_endpoint(image, pages, funding, CONTAINER_PROCESS_QUOTA, ZS_CPU_A, PAGER_ENDPOINT, entry(zs_root), zs_stack(0), false)
    };
    ok(NR_NEW_CONTAINER_WITH_ENDPOINT, ret.rax);
    ok(NR_CPU_ONLINE_CHILD, unsafe { sys_cpu_online_child(0, ZS_CPU_A) });
    ok(NR_SEND_CPU, unsafe { sys_send_cpu(PAGER_ENDPOINT, ZS_CPU_B) });
    wait_yield("the zombie test container's root thread to poll", || ZS_POLLING[2].load(Ordering::SeqCst));
    let start = tsc();
    ok(NR_KILL_CONTAINER, unsafe { sys_kill_container(0) });
    let end = tsc();
    for i in 2..ZS_VICTIMS {
        ZS_KILL_START[i].store(start, Ordering::SeqCst);
        ZS_KILL_END[i].store(end, Ordering::SeqCst);
    }
    expect_error("kill_container after the zombie test", unsafe { sys_kill_container(0) }, "ErrorInvalidChild");
    let mut at = [0u64; ZS_VICTIMS];
    let mut early = true;
    for i in 0..ZS_VICTIMS {
        let (exit, start, end) = (ZS_EXIT_TSC[i].load(Ordering::SeqCst), ZS_KILL_START[i].load(Ordering::SeqCst), ZS_KILL_END[i].load(Ordering::SeqCst));
        if exit == 0 || exit < start || end <= start {
            log::error!("self-test: zombie test victim {} ({}) never saw its kill: exit TSC {}, kill from {} to {}", i, ZS_VICTIM_NAMES[i], exit, start, end);
            unsafe { sys_debug_exit(1) };
        }
        at[i] = (exit - start) * 1000 / (end - start);
        early &= !ZS_ZOMBIES.contains(&i) || at[i] < 500;
    }
    if early {
        Some(at)
    } else {
        log::info!("zombie test: a victim reached its exit late in its kill (per mille of each kill: {:?}); another attempt", at);
        None
    }
}

/// Two zombie threads, one per kill (see the module comment); adds them to the count the kernel must report.
pub(crate) fn test_zombie_stress() {
    for attempt in 1..=ZS_ATTEMPTS {
        if let Some(at) = zs_attempt() {
            ZOMBIES_EXPECTED.fetch_add(ZS_ZOMBIES.len(), Ordering::SeqCst);
            checked!("zombie_stress", "attempt {}: {} zombie threads: {} and {}, each at its exit before the kill walk reached it; and {} and {}, \
                whose exits the walk's CPU mark refuses; exits at {:?} per mille of their kills", attempt, ZS_ZOMBIES.len(), ZS_VICTIM_NAMES[0],
                ZS_VICTIM_NAMES[2], ZS_VICTIM_NAMES[1], ZS_VICTIM_NAMES[3], at);
            return;
        }
    }
    log::error!("self-test: zombie_stress: no attempt of {} had both thread_exit victims exit within the first half of their kills", ZS_ATTEMPTS);
    unsafe { sys_debug_exit(1) }
}
