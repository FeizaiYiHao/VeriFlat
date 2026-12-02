//! The `direct` benchmark loop: the structure and per-packet work of the DPDK baseline (the artifact's
//! `baremetal/linux-baselines/dpdk-bench.c`) on this driver's queues. One worker per core; worker k owns queue pair k,
//! polls only its own Rx queue and calls the queue functions itself (no channel, no IPC). Per burst of B:
//!
//! - `tx`: B buffers from the worker's own pool (`BufPool`, a free stack, as `rte_pktmbuf_alloc_bulk`), the frame
//!   copied into each, one `TxQueue::send_frames`; frames the queue does not take go back to the pool and count as
//!   dropped. Sent buffers return to the pool once the device reports their batch done.
//! - `rx`: up to B received frames taken, packet data not touched, the descriptors re-armed (`take` + `give_back`).
//! - `fwd`: up to B frames taken, source MAC = port MAC and destination MAC = `dst` written, transmitted from their Rx
//!   buffers (zero copy); frames the Tx queue does not take count as dropped. An Rx buffer is re-armed after the Tx
//!   completion of its burst: every Rx descriptor keeps its own buffer, so a dropped frame's descriptor goes back with
//!   the frames taken before it (`give_back_to` re-arms in take order), not at once as `rte_pktmbuf_free`.
//! - `maglev`: `fwd` with `Maglev::process` per frame, the MACs rewritten only when the frame has a backend.
//!
//! As dpdk-bench, the worker reads the TSC once per `ITERS_PER_TSC` bursts, and counts from the first TSC read at or
//! after `start` to the first at or after `end`. The one difference in control flow is the Rx hold-off of
//! `bench::run_queue_pair` and `bench::run_forwarder` (dpdk-bench has none): after a poll that took fewer than
//! `min(B, RX_HOLDOFF_MIN)` frames the worker spins `holdoff_cycles` (`RX_HOLDOFF_CYCLES` by default; 0: none) before it
//! polls again, and counts how often it did.

use crate::maglev::{Maglev, NO_BACKEND};
use crate::queue::{RxQueue, TxQueue};
use crate::{DmaRegion, Error, Platform, Result};
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use core::ptr;

/// The largest burst (dpdk-bench's `MAX_BURST`).
pub const MAX_BURST: usize = 64;
/// Bursts between TSC reads (dpdk-bench's inner loop).
pub const ITERS_PER_TSC: usize = 64;
/// The Rx hold-off of `bench::run_queue_pair`: TSC cycles spun after a poll that took fewer than
/// `min(B, RX_HOLDOFF_MIN)` frames.
pub const RX_HOLDOFF_CYCLES: u64 = 4000;
pub const RX_HOLDOFF_MIN: usize = 32;
/// Mode tx reclaims sent descriptors once fewer than this many are free (DPDK's default `tx_free_thresh`).
pub const TX_FREE_THRESH: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Tx,
    Rx,
    Fwd,
    Maglev,
}

impl Mode {
    pub const ALL: [Mode; 4] = [Mode::Tx, Mode::Rx, Mode::Fwd, Mode::Maglev];

    pub fn parse(s: &str) -> Option<Mode> {
        Mode::ALL.into_iter().find(|m| m.name() == s)
    }

    pub fn name(self) -> &'static str {
        match self {
            Mode::Tx => "tx",
            Mode::Rx => "rx",
            Mode::Fwd => "fwd",
            Mode::Maglev => "maglev",
        }
    }

    /// Whether the mode receives (and so has the Rx hold-off).
    pub fn polls(self) -> bool {
        self != Mode::Tx
    }
}

/// A worker's Tx buffers: `SLOT` bytes each, a free stack and the buffers queued for transmission in queue order.
pub struct BufPool {
    /// VA and IOVA of buffer i.
    bufs: Vec<(*mut u8, u64)>,
    free: Vec<u32>,
    /// A ring of `mask + 1` entries: buffers queued on the Tx queue, oldest at `head`.
    flight: Vec<u32>,
    head: usize,
    queued: usize,
    mask: usize,
}

// A pool belongs to one worker, which takes it to its CPU.
unsafe impl Send for BufPool {}

impl BufPool {
    /// Bytes per buffer (DPDK's default mbuf data room is 2048 bytes after a 128-byte headroom).
    pub const SLOT: usize = 2048;
    /// Bytes per DMA region the pool asks for (the most a front end must give in one region).
    const CHUNK: usize = 2 << 20;

    /// `count` buffers.
    pub fn new(p: &impl Platform, count: usize) -> Result<BufPool> {
        let per_chunk = Self::CHUNK / Self::SLOT;
        let mut bufs = Vec::with_capacity(count);
        while bufs.len() < count {
            let n = per_chunk.min(count - bufs.len());
            let r: DmaRegion = p.dma_alloc(n * Self::SLOT, 4096).ok_or(Error::NoDmaMemory)?;
            bufs.extend((0..n).map(|i| (unsafe { r.va.add(i * Self::SLOT) }, r.iova + (i * Self::SLOT) as u64)));
        }
        let size = count.next_power_of_two();
        Ok(BufPool { bufs, free: (0..count as u32).rev().collect(), flight: alloc::vec![0; size], head: 0, queued: 0, mask: size - 1 })
    }

    /// The pool dpdk-bench gives a worker for its Tx ring of `tx_ring` descriptors: the ring, two bursts and DPDK's
    /// mempool cache slack (its pool also fills the Rx ring, which here has buffers of its own).
    pub fn dpdk_size(tx_ring: usize) -> usize {
        tx_ring + 2 * MAX_BURST + 512 - 1
    }

    pub fn count(&self) -> usize {
        self.bufs.len()
    }

    pub fn available(&self) -> usize {
        self.free.len()
    }

    /// The device reported the oldest `n` queued buffers sent.
    #[inline(always)]
    fn sent(&mut self, n: usize) {
        debug_assert!(n <= self.queued);
        for _ in 0..n {
            self.free.push(self.flight[self.head]);
            self.head = (self.head + 1) & self.mask;
        }
        self.queued -= n;
    }

    #[inline(always)]
    fn queue(&mut self, i: u32) {
        self.flight[(self.head + self.queued) & self.mask] = i;
        self.queued += 1;
    }

    /// Every queued buffer back to the free stack (end of a round: their descriptors may still be queued, but they are
    /// only read by the device, and every buffer holds the same frame).
    fn reset(&mut self) {
        let n = self.queued;
        self.sent(n);
    }
}

/// What a round's worker does.
#[derive(Clone, Copy, Debug)]
pub struct Work<'a> {
    pub mode: Mode,
    /// 1..=`MAX_BURST`.
    pub burst: usize,
    /// The Rx hold-off; 0 disables it.
    pub holdoff_cycles: u64,
    /// Mode tx's frame.
    pub frame: &'a [u8],
    /// Modes fwd and maglev: the MACs written into forwarded frames (source = the port's MAC).
    pub src: [u8; 6],
    pub dst: [u8; 6],
}

/// What one worker counted in the window.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DirectResult {
    /// Frames the Tx queue took (dpdk-bench's `tx`, the frames `rte_eth_tx_burst` accepted).
    pub tx: u64,
    /// Frames the device reported sent (whole batches of `tx_batch`).
    pub completed: u64,
    /// Good frames received.
    pub rx: u64,
    pub rx_errors: u64,
    /// Frames the Tx queue did not take.
    pub dropped: u64,
    /// Rx hold-offs spun.
    pub holdoffs: u64,
    /// The first TSC read at or after `start`, and TSC cycles from it to the last.
    pub begin: u64,
    pub cycles: u64,
}

impl DirectResult {
    fn minus(&self, s: &DirectResult) -> DirectResult {
        DirectResult {
            tx: self.tx - s.tx,
            completed: self.completed - s.completed,
            rx: self.rx - s.rx,
            rx_errors: self.rx_errors - s.rx_errors,
            dropped: self.dropped - s.dropped,
            holdoffs: self.holdoffs - s.holdoffs,
            begin: 0,
            cycles: 0,
        }
    }
}

#[inline(always)]
fn holdoff<P: Platform>(p: &P, got: usize, burst: usize, cycles: u64, count: &mut u64) {
    if cycles != 0 && got < burst.min(RX_HOLDOFF_MIN) {
        let until = p.tsc() + cycles;
        while p.tsc() < until {
            core::hint::spin_loop();
        }
        *count += 1;
    }
}

/// Runs one worker on its queue pair from now until the first TSC read at or after `end`, counting from the first at
/// or after `start`. `pool` is mode tx's (untouched otherwise), `maglev` mode maglev's state.
#[allow(clippy::too_many_arguments)]
pub fn run_direct<P: Platform>(
    p: &P,
    tx: &mut TxQueue<'_, P>,
    rx: &mut RxQueue<'_, P>,
    pool: &mut BufPool,
    mut maglev: Option<&mut Maglev<'_>>,
    w: &Work<'_>,
    start: u64,
    end: u64,
) -> DirectResult {
    assert!((1..=MAX_BURST).contains(&w.burst) && (w.mode != Mode::Maglev || maglev.is_some()));
    let b = w.burst;
    let flen = w.frame.len();
    assert!(w.mode != Mode::Tx || (60..=BufPool::SLOT).contains(&flen));
    let mut c = DirectResult::default();
    // Descriptors queued before this round complete first: their completions free nothing of this round.
    let mut foreign = tx.in_flight();
    let completed0 = tx.completed;
    let rx0 = rx.counts;
    // Mode fwd/maglev: per forwarded burst, the completion count that frees it and the Rx position to hand back to.
    let mut queued = tx.completed + tx.in_flight() as u64;
    let mut held: VecDeque<(u64, usize)> = VecDeque::with_capacity(if w.mode.polls() { rx.size() + 1 } else { 0 });
    let mut frames = [(0u64, 0u16); MAX_BURST];
    let mut idx = [0u32; MAX_BURST];
    let (src, dst) = (w.src, w.dst);
    let mut snap: Option<(DirectResult, u64)> = None;
    let mut now = p.tsc();
    while now < end {
        if snap.is_none() && now >= start {
            c.completed = tx.completed - completed0;
            c.rx = rx.counts.packets - rx0.packets;
            c.rx_errors = rx.counts.errors - rx0.errors;
            snap = Some((c, now));
        }
        for _ in 0..ITERS_PER_TSC {
            match w.mode {
                Mode::Tx => {
                    if tx.room() < TX_FREE_THRESH {
                        let done = tx.clean();
                        let skip = done.min(foreign);
                        foreign -= skip;
                        pool.sent(done - skip);
                    }
                    if pool.free.len() < b {
                        continue;
                    }
                    for i in 0..b {
                        let k = pool.free.pop().unwrap_or(0);
                        let (va, iova) = pool.bufs[k as usize];
                        unsafe {
                            if flen == 60 {
                                ptr::copy_nonoverlapping(w.frame.as_ptr(), va, 60);
                            } else {
                                ptr::copy_nonoverlapping(w.frame.as_ptr(), va, flen);
                            }
                        }
                        idx[i] = k;
                        frames[i] = (iova, flen as u16);
                    }
                    let s = tx.send_frames(&frames[..b]);
                    for &k in &idx[..s] {
                        pool.queue(k);
                    }
                    for &k in idx[s..b].iter().rev() {
                        pool.free.push(k);
                    }
                    c.tx += s as u64;
                    c.dropped += (b - s) as u64;
                }
                Mode::Rx => {
                    let got = rx.take(b, |_| {});
                    rx.give_back();
                    holdoff(p, got, b, w.holdoff_cycles, &mut c.holdoffs);
                }
                Mode::Fwd | Mode::Maglev => {
                    tx.clean();
                    while let Some(&(done, pos)) = held.front() {
                        if tx.completed < done {
                            break;
                        }
                        rx.give_back_to(pos);
                        held.pop_front();
                    }
                    let mut n = 0;
                    let got = rx.take(b, |f| {
                        let va = f.va as *mut u8;
                        let rewrite = match maglev.as_deref_mut() {
                            Some(m) if w.mode == Mode::Maglev => {
                                m.process(unsafe { core::slice::from_raw_parts(va, f.len as usize) }) != NO_BACKEND
                            }
                            _ => true,
                        };
                        if rewrite {
                            unsafe {
                                ptr::copy_nonoverlapping(src.as_ptr(), va.add(6), 6);
                                ptr::copy_nonoverlapping(dst.as_ptr(), va, 6);
                            }
                        }
                        frames[n] = (f.iova, f.len);
                        n += 1;
                    });
                    if got != 0 {
                        let s = tx.send_frames(&frames[..n]);
                        queued += s as u64;
                        held.push_back((queued, rx.position()));
                        c.tx += s as u64;
                        c.dropped += (n - s) as u64;
                    }
                    holdoff(p, got, b, w.holdoff_cycles, &mut c.holdoffs);
                }
            }
        }
        now = p.tsc();
    }
    c.completed = tx.completed - completed0;
    c.rx = rx.counts.packets - rx0.packets;
    c.rx_errors = rx.counts.errors - rx0.errors;
    // Leave the queues for the next round: every pool buffer free, every Rx descriptor re-armed (a frame still queued
    // for Tx may then go out with the bytes of a newer one, which only the receiver sees).
    pool.reset();
    if w.mode.polls() {
        let pos = rx.position();
        rx.give_back_to(pos);
    }
    match snap {
        Some((s, t)) => DirectResult { begin: t, cycles: now - t, ..c.minus(&s) },
        None => DirectResult::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::maglev::{populate_lut, CACHE_ENTRIES, TABLE_SIZE};
    use crate::mock::Mock;
    use crate::packet::{steering_mac, UdpFrame};
    use crate::{Config, Device};

    #[test]
    fn modes_on_the_model() {
        let m = Mock::new(true);
        let mut dev = Device::new(&m, Config { queues: 2, tx_ring: 512, rx_ring: 512, ..Default::default() }).unwrap();
        let mac = dev.info.mac;
        let mut qs = dev.take_queues();
        let (tx, rx) = &mut qs[0];
        let mut pool = BufPool::new(&m, BufPool::dpdk_size(512)).unwrap();
        let f = UdpFrame { dst_mac: steering_mac(mac, 0), src_mac: mac, src_ip: [10, 10, 0, 1], dst_ip: [10, 10, 1, 1], src_port: 1024, dst_port: 5000, len: 60 };
        let mut frame = [0u8; 60];
        f.write(&mut frame);
        let mut lut = alloc::vec![0i8; TABLE_SIZE];
        populate_lut(&mut lut);
        let mut cache = alloc::vec![[0u64; 2]; CACHE_ENTRIES];
        let mut mg = Maglev::new(&lut, &mut cache);
        let mut work = Work { mode: Mode::Tx, burst: 32, holdoff_cycles: 0, frame: &frame, src: mac, dst: steering_mac(mac, 0) };
        for &(mode, burst) in &[(Mode::Tx, 32), (Mode::Fwd, 32), (Mode::Maglev, 1), (Mode::Tx, 1), (Mode::Rx, 32), (Mode::Rx, 1)] {
            work.mode = mode;
            work.burst = burst;
            let t = m.tsc();
            let r = run_direct(&m, tx, rx, &mut pool, Some(&mut mg), &work, t, t + 2_000_000);
            assert!(r.cycles > 0, "{:?}", mode);
            match mode {
                Mode::Tx => assert!(r.tx > 0 && r.completed > 0 && r.rx == 0),
                Mode::Rx => assert!(r.tx == 0 && r.dropped == 0 && (burst == 1 || r.rx > 0)),
                _ => assert!(r.rx > 0 && r.tx + r.dropped == r.rx && r.completed > 0, "{:?} {:?}", mode, r),
            }
            assert_eq!(r.rx_errors, 0);
            assert_eq!(pool.available(), pool.count());
        }
    }
}
