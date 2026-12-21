//! The IPC and call round-trip timings between two threads created with the floating-point flag (bit 0 of r15), next to
//! `time_ipc_round_trip` and `time_call_round_trip`, whose threads use no floating point: every switch of these then saves the
//! leaving thread's extended registers and restores the entering one's. Each timed thread holds distinct AVX contents in ymm0-15
//! (dirty upper halves, so the saves are not in the initial configuration) and checks them after its last round.
//!
//! dom0's root thread uses no floating point and only creates the FP client, then blocks in receive until the client reports, so
//! only the client and its partner are runnable on the CPU during a timing, as dom0 and its partner are in the plain timings. Only
//! the functions of [`regs`] execute floating-point or vector instructions (`boot/tools/check-dom0-fp-scope.sh` checks the image).

use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use super::*;

/// The client's descriptor of the endpoint it shares with its partner; its descriptor 0 is dom0's wake-up endpoint.
const PAIR_EDP: usize = 1;
/// The endpoint descriptors of a thread (`MAX_NUM_ENDPOINT_DESCRIPTORS` of the kernel).
const DESCRIPTORS: usize = 32;

static FP_IPC_CYCLES: AtomicU64 = AtomicU64::new(0);
static FP_CALL_CYCLES: AtomicU64 = AtomicU64::new(0);
/// The threads that found their ymm contents intact after their last round.
static FP_INTACT: AtomicUsize = AtomicUsize::new(0);

static mut FP_CLIENT_STACK: [u8; 16384] = [0; 16384];
static mut FP_PONG_STACK: [u8; 16384] = [0; 16384];
static mut FP_SERVER_STACK: [u8; 16384] = [0; 16384];
static mut FP_YMM: [[u64; 64]; 3] = [[0; 64]; 3];
static mut FP_DUMP: [[u64; 64]; 3] = [[0; 64]; 3];

/// The only code that executes floating-point or vector instructions.
mod regs {
    use core::arch::asm;

    /// Loads ymm0-15 from `img`.
    #[inline(never)]
    pub unsafe fn load(img: *const [u64; 64]) {
        asm!(
            "vmovdqu ymm0, ymmword ptr [{p}]", "vmovdqu ymm1, ymmword ptr [{p} + 32]", "vmovdqu ymm2, ymmword ptr [{p} + 64]",
            "vmovdqu ymm3, ymmword ptr [{p} + 96]", "vmovdqu ymm4, ymmword ptr [{p} + 128]", "vmovdqu ymm5, ymmword ptr [{p} + 160]",
            "vmovdqu ymm6, ymmword ptr [{p} + 192]", "vmovdqu ymm7, ymmword ptr [{p} + 224]", "vmovdqu ymm8, ymmword ptr [{p} + 256]",
            "vmovdqu ymm9, ymmword ptr [{p} + 288]", "vmovdqu ymm10, ymmword ptr [{p} + 320]", "vmovdqu ymm11, ymmword ptr [{p} + 352]",
            "vmovdqu ymm12, ymmword ptr [{p} + 384]", "vmovdqu ymm13, ymmword ptr [{p} + 416]", "vmovdqu ymm14, ymmword ptr [{p} + 448]",
            "vmovdqu ymm15, ymmword ptr [{p} + 480]",
            p = in(reg) img, options(nostack, readonly, preserves_flags),
        );
    }

    /// Stores ymm0-15 into `out`.
    #[inline(never)]
    pub unsafe fn dump(out: *mut [u64; 64]) {
        asm!(
            "vmovdqu ymmword ptr [{d}], ymm0", "vmovdqu ymmword ptr [{d} + 32], ymm1", "vmovdqu ymmword ptr [{d} + 64], ymm2",
            "vmovdqu ymmword ptr [{d} + 96], ymm3", "vmovdqu ymmword ptr [{d} + 128], ymm4", "vmovdqu ymmword ptr [{d} + 160], ymm5",
            "vmovdqu ymmword ptr [{d} + 192], ymm6", "vmovdqu ymmword ptr [{d} + 224], ymm7", "vmovdqu ymmword ptr [{d} + 256], ymm8",
            "vmovdqu ymmword ptr [{d} + 288], ymm9", "vmovdqu ymmword ptr [{d} + 320], ymm10", "vmovdqu ymmword ptr [{d} + 352], ymm11",
            "vmovdqu ymmword ptr [{d} + 384], ymm12", "vmovdqu ymmword ptr [{d} + 416], ymm13", "vmovdqu ymmword ptr [{d} + 448], ymm14",
            "vmovdqu ymmword ptr [{d} + 480], ymm15",
            d = in(reg) out, options(nostack, preserves_flags),
        );
    }
}

/// Fills ymm0-15 of the calling thread with contents `i` (integers only: no floating point outside `regs`).
fn fill(i: usize) {
    let img = unsafe { (&raw mut FP_YMM).cast::<[u64; 64]>().add(i) };
    for (w, word) in unsafe { (*img).iter_mut() }.enumerate() {
        *word = (0x9e37_79b9_7f4a_7c15u64 ^ (i as u64) << 56).wrapping_mul(w as u64 + 1) | 1;
    }
    unsafe { regs::load(img) };
}

/// Counts the calling thread in `FP_INTACT` when its ymm0-15 still hold contents `i`, and fails otherwise.
fn check_intact(i: usize, who: &str) {
    let (img, out) = unsafe { ((&raw const FP_YMM).cast::<[u64; 64]>().add(i), (&raw mut FP_DUMP).cast::<[u64; 64]>().add(i)) };
    unsafe { regs::dump(out) };
    if unsafe { *img != *out } {
        log::error!("{}: ymm0-15 changed during the FP timing", who);
        unsafe { sys_debug_exit(1) };
    }
    FP_INTACT.fetch_add(1, Ordering::SeqCst);
}

/// Pong partner of the FP IPC timing: answers `IPC_ROUNDS` pings on its descriptor 0 and exits.
extern "C" fn fp_pong() -> ! {
    fill(1);
    for _ in 0..IPC_ROUNDS {
        quiet("FP pong receive_empty", unsafe { sys_receive_empty(0) });
        quiet("FP pong send_empty", unsafe { sys_send_empty(0) });
    }
    check_intact(1, "FP pong");
    exit_thread("FP pong")
}

/// Call server of the FP call timing, as `call_server_thread`, on its descriptor 0; exits when the client's plain `send_empty`
/// fails its receive-call wait.
extern "C" fn fp_call_server() -> ! {
    fill(2);
    let mut value = quiet_value("FP server receive_call", unsafe { sys_receive_call(0) });
    loop {
        let ret = unsafe { sys_reply_and_receive_usize(0, value + 1) };
        if ret < 0 {
            if error_name(ret) != "ErrorIpcTypeMismatch" {
                log::error!("FP server reply_and_receive_usize after the last call -> {} ({})", ret, error_name(ret));
                unsafe { sys_debug_exit(1) };
            }
            break;
        }
        value = ret as usize;
    }
    check_intact(2, "FP call server");
    exit_thread("FP call server")
}

/// The FP client, holding dom0's wake-up endpoint in descriptor 0: creates the pair endpoint, times the IPC round trip against
/// `fp_pong` and the call round trip against `fp_call_server` as dom0 times the plain ones, and wakes dom0.
extern "C" fn fp_client() -> ! {
    fund("FP client funding", 3);
    quiet("FP client new_endpoint", unsafe { sys_new_endpoint(PAIR_EDP) });
    fill(0);
    quiet("new_thread_with_endpoint (FP pong)", unsafe { sys_new_thread_with_endpoint(PAIR_EDP, entry(fp_pong), stack_top(&raw const FP_PONG_STACK), true) });
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    for _ in 0..IPC_ROUNDS {
        quiet("FP ping send_empty", unsafe { sys_send_empty(PAIR_EDP) });
        quiet("FP ping receive_empty", unsafe { sys_receive_empty(PAIR_EDP) });
    }
    FP_IPC_CYCLES.store((unsafe { core::arch::x86_64::_rdtsc() } - start) / IPC_ROUNDS, Ordering::SeqCst);
    // The pong partner exits after its last send: it must be gone before the call timing.
    wait_yield("the FP pong partner to exit", || FP_INTACT.load(Ordering::SeqCst) == 1);
    for _ in 0..2 {
        unsafe { sys_schedule() };
    }
    quiet("new_thread_with_endpoint (FP call server)", unsafe { sys_new_thread_with_endpoint(PAIR_EDP, entry(fp_call_server), stack_top(&raw const FP_SERVER_STACK), true) });
    let start = unsafe { core::arch::x86_64::_rdtsc() };
    for i in 0..IPC_ROUNDS as usize {
        let reply = quiet_value("FP call_usize", unsafe { sys_call_usize(PAIR_EDP, i) });
        if reply != i + 1 {
            log::error!("FP call_usize({}) replied {}", i, reply);
            unsafe { sys_debug_exit(1) };
        }
    }
    FP_CALL_CYCLES.store((unsafe { core::arch::x86_64::_rdtsc() } - start) / IPC_ROUNDS, Ordering::SeqCst);
    let ret = unsafe { sys_send_empty(PAIR_EDP) };
    if error_name(ret) != "ErrorIpcTypeMismatch" {
        log::error!("FP client send_empty to the call server's receive_call wait -> {} ({})", ret, error_name(ret));
        unsafe { sys_debug_exit(1) };
    }
    wait_yield("the FP call server to exit", || FP_INTACT.load(Ordering::SeqCst) == 2);
    check_intact(0, "FP client");
    quiet("FP client send_empty (wake dom0)", unsafe { sys_send_empty(0) });
    exit_thread("FP client")
}

/// Creates a new endpoint in the highest free descriptor of dom0's thread from 31 down to 10 and returns it.
fn new_wake_endpoint() -> usize {
    for idx in (10..DESCRIPTORS).rev() {
        if unsafe { sys_new_endpoint(idx) } >= 0 {
            return idx;
        }
    }
    log::error!("FP timing: no free endpoint descriptor for dom0's wake-up endpoint");
    unsafe { sys_debug_exit(1) }
}

/// Times the IPC and call round trips between two FP threads on this CPU and returns their TSC cycles; dom0 blocks meanwhile.
pub(crate) fn time_fp_round_trips() -> (u64, u64) {
    fund("FP timing funding", 2);
    let wake = new_wake_endpoint();
    FP_INTACT.store(0, Ordering::SeqCst);
    quiet("new_thread_with_endpoint (FP client)", unsafe { sys_new_thread_with_endpoint(wake, entry(fp_client), stack_top(&raw const FP_CLIENT_STACK), true) });
    quiet("receive_empty (FP client done)", unsafe { sys_receive_empty(wake) });
    if FP_INTACT.load(Ordering::SeqCst) != 3 {
        log::error!("FP timing: {} of its 3 threads found their ymm contents intact", FP_INTACT.load(Ordering::SeqCst));
        unsafe { sys_debug_exit(1) };
    }
    let (ipc, call) = (FP_IPC_CYCLES.load(Ordering::SeqCst), FP_CALL_CYCLES.load(Ordering::SeqCst));
    log::info!("IPC round trip FP: {} TSC cycles (4 syscalls, 2 thread switches, both threads use AVX) over {} rounds", ipc, IPC_ROUNDS);
    log::info!("call round trip FP: {} TSC cycles (2 syscalls, 2 direct switches, both threads use AVX) over {} rounds", call, IPC_ROUNDS);
    (ipc, call)
}
