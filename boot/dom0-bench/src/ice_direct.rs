//! The E810 (ice) `direct` benchmark (feature `ice-direct`, `ICE_DIRECT=1 boot/bench/run.sh`, on a kernel without the
//! timer for the reason the line-rate benchmark gives): the structure and per-packet work of the DPDK baseline
//! (`baremetal/linux-baselines/dpdk-bench.c` of the artifact) on this driver, in dom0 alone. Worker k is dom0's thread on
//! CPU k (worker 0 is dom0's first thread), owns queue pair k, polls only Rx queue k and calls the queue functions
//! itself through `ice::direct::run_direct` (no channel, no IPC, no second process). Modes `tx`, `rx`, `fwd` and
//! `maglev` as dpdk-bench's: see `boot/ice/src/direct.rs`.
//!
//! The device comes up once with one queue pair per CPU. Per mode, burst B and worker count n, workers 0..n run one
//! round over one shared TSC window after a warm-up; the others idle. Rx queue k receives what the switch rules steer
//! to it: with `VERIFLAT_ICE_STEER=mac` (default) the frames to steering MAC k, with `promisc` every frame (no RSS hash
//! without a DDP package, so everything lands in queue 0: the one-worker case of a generator spreading its frames over
//! all steering MACs). Lines per round:
//!
//! - `ice_direct mode=<m> batch=<B> n=<n> total=<pps> min=<pps> max=<pps> overlap=0.<xx> pairs=<pps>,..` with pps the
//!   frames each worker moved: taken by its Tx queue (tx), received (rx), forwarded (fwd, maglev), as the chan lines;
//! - `ice_direct worker <k> cpu <k>: tx <pps> pps, rx <pps> pps, dropped <pps> pps, completed <pps> pps; frames tx <n>
//!   rx <n> dropped <n> completed <n> rx_errors <n> holdoffs <n> cycles <n>` per worker;
//! - `ice_direct total: mode <m> cores <n> burst <B>: tx <pps> pps, rx <pps> pps, dropped <pps> pps, holdoffs <n>`
//!   (dpdk-bench's `total:` line), and `ice port: ..` with the port counters over the round.
//!
//! Build-time settings: `VERIFLAT_ICE_MODE` (`tx,rx,fwd,maglev`), `VERIFLAT_ICE_BATCH` (`1,32`; 1..64),
//! `VERIFLAT_ICE_QUEUES` (worker counts; default 1, 2, 4, .. and every CPU), `VERIFLAT_ICE_DESC` (Tx and Rx descriptors
//! per ring, 512 as the chan harness; a multiple of 32 up to 8160, 2048 as dpdk-bench), `VERIFLAT_ICE_HOLDOFF` (Rx
//! hold-off in TSC cycles, `ice::direct::RX_HOLDOFF_CYCLES` = 4000 by default, 0 for none as dpdk-bench),
//! `VERIFLAT_ICE_WINDOW_MS` (1000), `VERIFLAT_ICE_WARMUP_MS` (a quarter window), `VERIFLAT_ICE_FRAME` (64, with CRC),
//! `VERIFLAT_ICE_DST` (mode tx's destination, else `VERIFLAT_ICE_PEER`'s steering MACs, else broadcast),
//! `VERIFLAT_ICE_FWD_DST` (destination of forwarded frames, needed for fwd and maglev), `VERIFLAT_ICE_STEER`,
//! `VERIFLAT_ICE_BDF`, `VERIFLAT_ICE_LINK_SECS`. With feature `ice-direct-mock` the device is `ice::mock`: mode tx's
//! frames and forwarded frames go to the worker's own queue (a fwd round after a tx round forwards the frames the tx
//! round left in the Rx rings, over and over); numbers of the model, not a NIC.

use crate::ice_bench::{bar_va, count_cpus, env_list, env_mac, env_num, fail, find_e810, pick, MAX_WORKERS};
use crate::ice_xproc::XPlatform;
use crate::nvme::time::{rdtsc, tsc_rate};
use crate::{check, current_cpu, entry, fund, quiet, wait_for};
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::alloc::Layout;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use ice::direct::{run_direct, BufPool, DirectResult, Mode, Work, MAX_BURST, RX_HOLDOFF_CYCLES};
use ice::maglev::{populate_lut, Maglev, CACHE_ENTRIES, TABLE_SIZE};
use ice::packet::{steering_mac, UdpFrame};
use ice::{Config, Device, Mac, RxQueue, RxSteering, TxQueue};
use vsys::*;

const MOCK: bool = cfg!(feature = "mock-device");
const STACK_BYTES: usize = 64 * 1024;
/// Descriptors per ring by default: the chan harness's `TX_RING` and `RX_RING`.
const DEFAULT_DESC: usize = 512;
const RX_BUF: usize = 2048;

/// Worker k's queue pair, Tx buffers, frame and flow cache, reached only through `WORKERS[k]`.
struct Worker {
    tx: TxQueue<'static, XPlatform>,
    rx: RxQueue<'static, XPlatform>,
    pool: BufPool,
    frame: Vec<u8>,
    fwd_dst: [u8; 6],
    cache: &'static mut [[u64; 2]],
}

/// One worker's phase control and result, on cache lines of its own.
#[repr(C, align(128))]
struct Slot {
    cpu: AtomicUsize,
    go: AtomicUsize,
    done: AtomicUsize,
    result: [AtomicU64; 8],
}

impl Slot {
    const fn new() -> Slot {
        Slot { cpu: AtomicUsize::new(0), go: AtomicUsize::new(0), done: AtomicUsize::new(0), result: [const { AtomicU64::new(0) }; 8] }
    }

    fn store(&self, r: &DirectResult) {
        for (a, v) in self.result.iter().zip([r.tx, r.completed, r.rx, r.rx_errors, r.dropped, r.holdoffs, r.begin, r.cycles]) {
            a.store(v, Ordering::SeqCst);
        }
    }

    fn load(&self) -> DirectResult {
        let v: [u64; 8] = core::array::from_fn(|i| self.result[i].load(Ordering::SeqCst));
        DirectResult { tx: v[0], completed: v[1], rx: v[2], rx_errors: v[3], dropped: v[4], holdoffs: v[5], begin: v[6], cycles: v[7] }
    }
}

static SLOTS: [Slot; MAX_WORKERS] = [const { Slot::new() }; MAX_WORKERS];
static WORKERS: [AtomicUsize; MAX_WORKERS] = [const { AtomicUsize::new(0) }; MAX_WORKERS];
static NEXT_WORKER: AtomicUsize = AtomicUsize::new(0);
static PLATFORM: AtomicUsize = AtomicUsize::new(0);
/// The shared maglev lookup table (`TABLE_SIZE` bytes), the port's MAC (6 bytes in a u64), the Rx hold-off.
static LUT: AtomicUsize = AtomicUsize::new(0);
static MAC: AtomicU64 = AtomicU64::new(0);
static HOLDOFF: AtomicU64 = AtomicU64::new(0);
/// The round dom0 releases the workers into: mode, burst, window.
static PH_MODE: AtomicUsize = AtomicUsize::new(0);
static PH_BURST: AtomicUsize = AtomicUsize::new(1);
static PH_START: AtomicU64 = AtomicU64::new(0);
static PH_END: AtomicU64 = AtomicU64::new(0);

fn mac_of(word: u64) -> [u8; 6] {
    let b = word.to_le_bytes();
    [b[0], b[1], b[2], b[3], b[4], b[5]]
}

fn word_of(mac: [u8; 6]) -> u64 {
    let mut b = [0u8; 8];
    b[..6].copy_from_slice(&mac);
    u64::from_le_bytes(b)
}

fn worker(k: usize) -> &'static mut Worker {
    unsafe { &mut *(WORKERS[k].load(Ordering::SeqCst) as *mut Worker) }
}

/// Runs worker k's part of round `phase` on CPU k.
fn run_worker(k: usize, phase: usize) {
    let w = worker(k);
    let p = unsafe { &*(PLATFORM.load(Ordering::SeqCst) as *const XPlatform) };
    let mode = Mode::ALL[PH_MODE.load(Ordering::SeqCst)];
    let work = Work {
        mode,
        burst: PH_BURST.load(Ordering::SeqCst),
        holdoff_cycles: HOLDOFF.load(Ordering::SeqCst),
        frame: &w.frame,
        src: mac_of(MAC.load(Ordering::SeqCst)),
        dst: w.fwd_dst,
    };
    let lut = unsafe { core::slice::from_raw_parts(LUT.load(Ordering::SeqCst) as *const i8, TABLE_SIZE) };
    let mut mg = (mode == Mode::Maglev).then(|| Maglev::new(lut, &mut *w.cache));
    let r = run_direct(p, &mut w.tx, &mut w.rx, &mut w.pool, mg.as_mut(), &work, PH_START.load(Ordering::SeqCst), PH_END.load(Ordering::SeqCst));
    if current_cpu() != k {
        log::error!("ice_direct worker {} moved to CPU {}", k, current_cpu());
        unsafe { sys_debug_exit(1) };
    }
    SLOTS[k].store(&r);
    SLOTS[k].done.store(phase, Ordering::SeqCst);
}

/// Worker k > 0: records its CPU, then runs every round dom0 releases it into.
extern "C" fn worker_thread() -> ! {
    let k = NEXT_WORKER.load(Ordering::SeqCst);
    let slot = &SLOTS[k];
    slot.cpu.store(current_cpu() + 1, Ordering::SeqCst);
    let mut last = 0;
    loop {
        let phase = slot.go.load(Ordering::SeqCst);
        if phase != last {
            last = phase;
            run_worker(k, phase);
        }
        core::hint::spin_loop();
    }
}

fn parse_modes() -> Vec<usize> {
    option_env!("VERIFLAT_ICE_MODE")
        .unwrap_or("tx,rx,fwd,maglev")
        .split(',')
        .map(|m| match Mode::parse(m.trim()).and_then(|m| Mode::ALL.iter().position(|&x| x == m)) {
            Some(i) => i,
            None => {
                log::error!("ice_direct: mode {} is not tx, rx, fwd or maglev", m);
                unsafe { sys_debug_exit(1) }
            }
        })
        .collect()
}

/// The benchmark (feature `ice-direct`): skipped without an E810 function unless it runs on the device model.
pub fn run() {
    crate::slab_alloc::init();
    let f = if MOCK {
        None
    } else {
        let Some(f) = pick(&find_e810()) else {
            log::info!("ice direct bench skipped: no E810 function recorded");
            return;
        };
        Some(f)
    };
    let Some((hz, source)) = tsc_rate() else {
        log::error!("ice direct bench: no CPUID source gives the TSC rate; build dom0 with VERIFLAT_TSC_MHZ set to it");
        unsafe { sys_debug_exit(1) };
    };
    let workers = count_cpus();
    let modes = parse_modes();
    let batches: Vec<usize> = match option_env!("VERIFLAT_ICE_BATCH") {
        Some(v) => env_list("VERIFLAT_ICE_BATCH", Some(v), 1).into_iter().map(|b| (b as usize).clamp(1, MAX_BURST)).collect(),
        None => alloc::vec![1, 32],
    };
    let counts: Vec<usize> = match option_env!("VERIFLAT_ICE_QUEUES") {
        Some(v) => env_list("VERIFLAT_ICE_QUEUES", Some(v), 1).into_iter().map(|c| c as usize).filter(|&c| 0 < c && c <= workers).collect(),
        None => {
            let mut v: Vec<usize> = core::iter::successors(Some(1usize), |c| Some(c * 2)).take_while(|&c| c < workers).collect();
            v.push(workers);
            v
        }
    };
    let desc = env_num("VERIFLAT_ICE_DESC", option_env!("VERIFLAT_ICE_DESC"), DEFAULT_DESC as u64) as usize;
    if desc % 32 != 0 || !(64..=8160).contains(&desc) {
        log::error!("ice_direct: VERIFLAT_ICE_DESC={} is not a multiple of 32 in 64..8160 (the driver's ring limits)", desc);
        unsafe { sys_debug_exit(1) };
    }
    let holdoff = env_num("VERIFLAT_ICE_HOLDOFF", option_env!("VERIFLAT_ICE_HOLDOFF"), RX_HOLDOFF_CYCLES);
    let window_ms = env_num("VERIFLAT_ICE_WINDOW_MS", option_env!("VERIFLAT_ICE_WINDOW_MS"), 1000).max(1);
    let warmup_ms = env_num("VERIFLAT_ICE_WARMUP_MS", option_env!("VERIFLAT_ICE_WARMUP_MS"), window_ms / 4);
    let frame_len = env_num("VERIFLAT_ICE_FRAME", option_env!("VERIFLAT_ICE_FRAME"), 64) as usize;
    if !(64..=1518).contains(&frame_len) {
        log::error!("ice_direct: VERIFLAT_ICE_FRAME must be 64..1518");
        unsafe { sys_debug_exit(1) };
    }
    let steering = match option_env!("VERIFLAT_ICE_STEER").unwrap_or("mac") {
        "mac" => RxSteering::PerQueueMac,
        "promisc" => RxSteering::Promiscuous,
        s => {
            log::error!("ice_direct: VERIFLAT_ICE_STEER={} is not mac or promisc", s);
            unsafe { sys_debug_exit(1) }
        }
    };
    let dst = env_mac("VERIFLAT_ICE_DST", option_env!("VERIFLAT_ICE_DST"));
    let peer = env_mac("VERIFLAT_ICE_PEER", option_env!("VERIFLAT_ICE_PEER"));
    let peer_queues = env_num("VERIFLAT_ICE_PEER_QUEUES", option_env!("VERIFLAT_ICE_PEER_QUEUES"), workers as u64).max(1) as usize;
    let fwd_dst = env_mac("VERIFLAT_ICE_FWD_DST", option_env!("VERIFLAT_ICE_FWD_DST"));
    let link_secs = env_num("VERIFLAT_ICE_LINK_SECS", option_env!("VERIFLAT_ICE_LINK_SECS"), 15);
    if (modes.contains(&2) || modes.contains(&3)) && !MOCK && fwd_dst.is_none() {
        log::error!("ice_direct: modes fwd and maglev need VERIFLAT_ICE_FWD_DST, the MAC forwarded frames go to");
        unsafe { sys_debug_exit(1) };
    }
    let what = match f {
        Some(f) => alloc::format!("E810 {:02x}:{:02x}.{} device {:04x}, BAR0 {:#x}", f.bus, f.dev, f.fun, f.device, f.bar_phys),
        None => alloc::string::String::from("the software device model (numbers of the model, not a NIC)"),
    };
    log::info!(
        "ice_direct: {}, {} CPUs, {} queue pairs, worker counts {:?}, bursts {:?}, desc rx {} tx {}, {}-byte frames, Rx hold-off {} cycles, warm-up {} ms, {} ms windows, TSC {} MHz from {}",
        what, workers, workers, counts, batches, desc, desc, frame_len, holdoff, warmup_ms, window_ms, hz / 1_000_000, source
    );

    let bar = f.map_or(0, |f| bar_va(&f));
    if let Some(f) = f {
        crate::bar::claim("ice pci_claim", f.bus, f.dev, f.fun);
        crate::bar::map_bar0("ice map BAR0", f.bus, f.dev, f.fun);
        check("ice pci_attach_dma", unsafe { sys_pci_attach_dma(f.bus, f.dev, f.fun) });
    }
    let p = XPlatform::new(bar, hz);
    PLATFORM.store(p as *const XPlatform as usize, Ordering::SeqCst);
    let config = Config { queues: workers, tx_ring: desc, rx_ring: desc, tx_batch: 32, rx_buf: RX_BUF, steering, ..Default::default() };
    let mut dev = Device::new(p, config).unwrap_or_else(|e| fail("bring-up", e));
    let link = dev.bring_link_up(link_secs * 1000).unwrap_or_else(|e| fail("link", e));
    if link.up {
        log::info!("ice: link up at {} Mb/s, max frame {}", link.speed_mbps, link.max_frame);
    } else {
        log::warn!("ice: link still down after {} s: frames will not reach the wire", link_secs);
    }
    let mac = dev.info.mac;
    MAC.store(word_of(mac), Ordering::SeqCst);
    HOLDOFF.store(holdoff, Ordering::SeqCst);
    let lut = Box::leak(alloc::vec![0i8; TABLE_SIZE].into_boxed_slice());
    populate_lut(lut);
    LUT.store(lut.as_ptr() as usize, Ordering::SeqCst);
    let pool_size = BufPool::dpdk_size(desc);
    for (k, (tx, rx)) in dev.take_queues().into_iter().enumerate() {
        // dpdk-bench's frame: from the port's MAC; on the model to the worker's own queue.
        let to = match (MOCK, dst, peer) {
            (true, _, _) => steering_mac(mac, k),
            (false, Some(d), _) => d,
            (false, None, Some(peer)) => steering_mac(peer, k % peer_queues),
            (false, None, None) => [0xff; 6],
        };
        let uf = UdpFrame {
            dst_mac: to, src_mac: mac, src_ip: [10, 10, 0, 1 + k as u8], dst_ip: [10, 10, 1, 1 + k as u8], src_port: 1024 + k as u16,
            dst_port: 5000 + k as u16, len: frame_len - 4,
        };
        let mut frame = alloc::vec![0u8; uf.len];
        uf.write(&mut frame);
        let pool = BufPool::new(p, pool_size).unwrap_or_else(|e| fail("Tx buffer pool", e));
        let cache = Box::leak(alloc::vec![[0u64; 2]; CACHE_ENTRIES].into_boxed_slice());
        let fwd_dst = if MOCK { steering_mac(mac, k) } else { fwd_dst.unwrap_or([0xff; 6]) };
        WORKERS[k].store(Box::into_raw(Box::new(Worker { tx, rx, pool, frame, fwd_dst, cache })) as usize, Ordering::SeqCst);
    }
    log::info!(
        "ice_direct: port {}, {} Tx buffers of {} bytes per worker, forwarded frames to {}",
        Mac(mac), pool_size, BufPool::SLOT, fwd_dst.map_or(alloc::string::String::from("-"), |d| alloc::format!("{}", Mac(d)))
    );

    // Worker k > 0: a new thread on CPU 0's shard, which CPU k pulls when it comes online.
    fund("ice_direct worker funding", 2 * workers);
    SLOTS[0].cpu.store(1, Ordering::SeqCst);
    for k in 1..workers {
        NEXT_WORKER.store(k, Ordering::SeqCst);
        let stack = unsafe { alloc::alloc::alloc(Layout::from_size_align(STACK_BYTES, 4096).unwrap()) } as usize;
        if stack == 0 {
            log::error!("ice_direct: no memory for worker stacks");
            unsafe { sys_debug_exit(1) };
        }
        quiet("ice_direct new_thread (worker)", unsafe { sys_new_thread(entry(worker_thread), stack + STACK_BYTES - 8, false) });
        quiet("ice_direct cpu_online (worker)", unsafe { sys_cpu_online(k) });
        wait_for("an ice_direct worker to start", || SLOTS[k].cpu.load(Ordering::SeqCst) != 0);
        if SLOTS[k].cpu.load(Ordering::SeqCst) - 1 != k {
            log::error!("ice_direct: worker {} runs on CPU {}", k, SLOTS[k].cpu.load(Ordering::SeqCst) - 1);
            unsafe { sys_debug_exit(1) };
        }
    }

    let (window, warmup) = (window_ms * hz / 1000, warmup_ms * hz / 1000);
    let mut phase = 0;
    for &mode in &modes {
        for &burst in &batches {
            for &n in &counts {
                phase += 1;
                PH_MODE.store(mode, Ordering::SeqCst);
                PH_BURST.store(burst, Ordering::SeqCst);
                let start = rdtsc() + warmup;
                PH_START.store(start, Ordering::SeqCst);
                PH_END.store(start + window, Ordering::SeqCst);
                let before = dev.port_stats();
                for slot in &SLOTS[1..n] {
                    slot.go.store(phase, Ordering::SeqCst);
                }
                run_worker(0, phase);
                for slot in &SLOTS[1..n] {
                    wait_for("the ice_direct workers", || slot.done.load(Ordering::SeqCst) == phase);
                }
                let stats = dev.port_stats().since(&before);
                report(Mode::ALL[mode], burst, n, hz, &stats);
            }
        }
    }
    if let Err(e) = dev.shutdown() {
        log::warn!("ice: PF reset after ice_direct: {}", e);
    }
    if let Some(f) = f {
        crate::bar::unmap_bar0("ice unmap BAR0", f.bus, f.dev, f.fun);
    }
    log::info!("ice direct bench passed");
}

fn report(mode: Mode, burst: usize, n: usize, hz: u64, stats: &ice::PortStats) {
    let pps = |frames: u64, cycles: u64| ice::bench::rate(frames, cycles, hz);
    let (mut total, mut min, mut max) = (0u64, u64::MAX, 0u64);
    let (mut tx, mut rx, mut dropped, mut holdoffs) = (0u64, 0u64, 0u64, 0u64);
    let (mut max_begin, mut min_finish, mut min_begin, mut max_finish) = (0, u64::MAX, u64::MAX, 0);
    let mut list = alloc::string::String::new();
    for k in 0..n {
        let r = SLOTS[k].load();
        let (begin, finish) = (r.begin, r.begin + r.cycles);
        (max_begin, min_finish, min_begin, max_finish) = (max_begin.max(begin), min_finish.min(finish), min_begin.min(begin), max_finish.max(finish));
        let (t, x, d, c) = (pps(r.tx, r.cycles), pps(r.rx, r.cycles), pps(r.dropped, r.cycles), pps(r.completed, r.cycles));
        let moved = if mode == Mode::Rx { x } else { t };
        (total, min, max) = (total + moved, min.min(moved), max.max(moved));
        (tx, rx, dropped, holdoffs) = (tx + t, rx + x, dropped + d, holdoffs + r.holdoffs);
        if k > 0 {
            list.push(',');
        }
        let _ = core::fmt::write(&mut list, format_args!("{}", moved));
        log::info!(
            "ice_direct worker {} cpu {}: tx {} pps, rx {} pps, dropped {} pps, completed {} pps; frames tx {} rx {} dropped {} completed {} rx_errors {} holdoffs {} cycles {}",
            k, k, t, x, d, c, r.tx, r.rx, r.dropped, r.completed, r.rx_errors, r.holdoffs, r.cycles
        );
    }
    // The share of the span of all windows that every worker counted in (as the chan lines).
    let overlap = if max_begin < min_finish { (100 * (min_finish - max_begin)) / (max_finish - min_begin).max(1) } else { 0 };
    log::info!(
        "ice_direct mode={} batch={} n={} total={} min={} max={} overlap=0.{:02} pairs={}",
        mode.name(), burst, n, total, min, max, overlap.min(99), list
    );
    log::info!(
        "ice_direct total: mode {} cores {} burst {}: tx {} pps, rx {} pps, dropped {} pps, holdoffs {}",
        mode.name(), n, burst, tx, rx, dropped, holdoffs
    );
    log::info!(
        "ice port: rx {} unicast {} multicast {} broadcast {} bytes, tx {} unicast {} multicast {} broadcast {} bytes, {} CRC errors, flow control rx xoff {} xon {} pfc xoff {} tx xoff {}, rx drops no-desc {} buffer {}",
        stats.rx_unicast, stats.rx_multicast, stats.rx_broadcast, stats.rx_bytes, stats.tx_unicast, stats.tx_multicast,
        stats.tx_broadcast, stats.tx_bytes, stats.crc_errors, stats.rx_xoff, stats.rx_xon, stats.rx_pfc_xoff, stats.tx_xoff, stats.rx_no_desc, stats.rx_buf_drops
    );
}
