//! A user-level pager: one thread serving the page faults that several processes forward on one endpoint. It tells the faulting
//! processes apart by `caller_pcid`, the PCID of the faulting thread's process, which serves as the bookkeeping key. A PCID names one
//! live process of the container, except that `new_process_share_pcid` gives a child its creator's PCID: such processes share one
//! record set here, so one pager must not serve a process and a child that shares its PCID. A process created after one dies may get
//! its PCID again. A fault is served by filling a fresh page of the pager's own and sharing it into the faulting process, keeping at
//! most `resident` pages of the lazy window mapped in each process.
//!
//! The pager keeps no page of a client. The window's content is what `fill` writes, a client's writes to a lazy page are lost when the
//! page is evicted, and a process that inherits a dead client's PCID inherits records, never data. A record whose page is gone (the
//! client unmapped it, or its PCID now names another process) is forgotten when its eviction fails.
//!
//! Since a PCID is reused after its process ends, what `fill` derives from a PCID passes to the next process with that PCID: a pager
//! must not bind secret content to a PCID.
use crate::*;

/// The most pages a pager keeps mapped in one process.
pub const MAX_RESIDENT: usize = 64;
/// The 4K quota the pager thread moves to itself, from its container through its process, when a syscall finds it short.
const QUOTA_STEP: usize = 16;

/// What the pager did with one call on its endpoint, or with its table. The pager reports it while the caller is still blocked,
/// then answers.
#[derive(Clone, Copy)]
pub enum Served {
    /// Page `index` was shared into the process with PCID `pcid`, after `evicted` was unmapped from it; `shared` pages have been
    /// shared into that process since its record was made, this one included. The faulting thread resumes.
    Shared { pcid: usize, index: usize, evicted: Option<usize>, shared: usize },
    /// The process with PCID `pcid` already maps page `index` (another of its threads faulted on it first); the faulting thread
    /// resumes.
    AlreadyMapped { pcid: usize, index: usize },
    /// A fault outside the window or a protection fault: the faulting thread ends. A plain call on the endpoint reads as a fault at
    /// address 0, outside every window, and gets its own value back. Neither touches the records, so `caller_pcid` is not called.
    Ended { error_code: usize, addr: usize },
    /// `share_caller_4k` refused page `index` for the process with PCID `pcid` with `ret`, for example `ErrorNoQuota` when the
    /// faulting thread cannot pay a missing page table: the faulting thread ends with that value.
    Refused { pcid: usize, index: usize, ret: isize },
    /// `caller_pcid` refused a fault on page `index` with `ret`: the client was killed meanwhile (`ErrorIpcCallerKilled`,
    /// `ErrorIpcPeerKilled`) or the faulting thread is in the pager's own process (`ErrorIpcSameProcess`). The faulting thread ends
    /// with that value; the dangling thread of a killed client is reclaimed by the answer.
    Unidentified { index: usize, ret: isize },
    /// The table was full: the records of the least recently served process `pcid`, `records` pages, were forgotten to make room.
    /// Those pages stay mapped there.
    Forgotten { pcid: usize, records: usize },
    /// A syscall of the pager failed with `ret`; a faulting thread being served ends with that value.
    Failed { what: &'static str, ret: isize },
}

/// What every process the pager serves gets: a lazy window of `pages` 4K pages from `start`, a user address, of which at most
/// `resident` stay mapped in each process. `fill(pcid, index, page)` writes page `index` for the process with PCID `pcid` through
/// `page`, the pager's own page at `staging`, a free address of its process; the next process with that PCID gets the same content.
/// `report` sees everything the pager does.
pub struct Config {
    pub start: usize, pub pages: usize, pub resident: usize, pub staging: usize,
    pub fill: fn(usize, usize, *mut u64), pub report: fn(Served),
}

/// The records of one process: the pages of the window the pager mapped there, oldest first. `last` is the pager's clock at the
/// process's latest fault, 0 for an empty entry.
#[derive(Clone, Copy)]
struct Client { pcid: usize, last: u64, shared: usize, ring: [usize; MAX_RESIDENT], head: usize, len: usize }

impl Client {
    const EMPTY: Client = Client { pcid: 0, last: 0, shared: 0, ring: [0; MAX_RESIDENT], head: 0, len: 0 };
}

/// The state of a pager thread: its endpoint, descriptor `ep`, and the records of at most `CLIENTS` (at least 1) processes, keyed by
/// PCID. A pager with many clients keeps it in a static: each entry takes about 550 bytes.
pub struct Pager<const CLIENTS: usize> {
    pub ep: usize, config: &'static Config, clients: [Client; CLIENTS], clock: u64,
}

impl<const CLIENTS: usize> Pager<CLIENTS> {
    pub const fn new(ep: usize, config: &'static Config) -> Self {
        Pager { ep, config, clients: [Client::EMPTY; CLIENTS], clock: 0 }
    }

    /// Takes the next call on the endpoint, serves it, reports it and answers it.
    pub fn serve_next(&mut self) -> Served {
        let fault = unsafe { syscall1(NR_RECEIVE_CALL, self.ep) };
        if fault.rax < 0 {
            // No call was taken, so there is nothing to answer.
            return self.report(Served::Failed { what: "receive_call", ret: fault.rax });
        }
        let (error_code, addr, window) = (fault.rax as usize, fault.rdx, self.config);
        if error_code & 1 != 0 || addr < window.start || addr >= window.start + window.pages * 4096 {
            return self.answer(Served::Ended { error_code, addr });
        }
        let index = (addr - window.start) / 4096;
        let ret = unsafe { sys_caller_pcid() };
        if ret < 0 {
            return self.answer(Served::Unidentified { index, ret });
        }
        let pcid = ret as usize;
        let slot = self.client(pcid);
        let evicted = self.evict_if_full(slot);
        let staging = window.staging;
        let ret = with_quota(|| unsafe { sys_mmap_4k(staging, 1) });
        if ret < 0 {
            return self.answer(Served::Failed { what: "mmap_4k", ret });
        }
        (window.fill)(pcid, index, staging as *mut u64);
        let shared = unsafe { sys_share_caller_4k(staging, window.start + index * 4096, 1) };
        let own = unsafe { sys_unmap_4k(staging, 1) };
        if own < 0 {
            return self.answer(Served::Failed { what: "unmap_4k", ret: own });
        }
        if shared < 0 && error_name(shared) == "ErrorVaInUse" {
            return self.answer(Served::AlreadyMapped { pcid, index });
        }
        if shared < 0 {
            return self.answer(Served::Refused { pcid, index, ret: shared });
        }
        let resident = self.resident();
        let client = &mut self.clients[slot];
        client.ring[(client.head + client.len) % resident] = index;
        client.len += 1;
        client.shared += 1;
        let shared = client.shared;
        self.answer(Served::Shared { pcid, index, evicted, shared })
    }

    /// The entry of `pcid`: its own, else an empty one, else the least recently served one, whose records are forgotten.
    fn client(&mut self, pcid: usize) -> usize {
        self.clock += 1;
        let slot = match self.clients.iter().position(|c| c.last != 0 && c.pcid == pcid) {
            Some(slot) => slot,
            None => {
                let slot = (0..CLIENTS).min_by_key(|&i| self.clients[i].last).unwrap_or(0);
                let old = self.clients[slot];
                if old.last != 0 {
                    self.report(Served::Forgotten { pcid: old.pcid, records: old.len });
                }
                self.clients[slot] = Client { pcid, ..Client::EMPTY };
                slot
            }
        };
        self.clients[slot].last = self.clock;
        slot
    }

    /// When the process of entry `slot`, the faulting thread's, has `resident` pages recorded, unmaps the oldest from it and forgets
    /// it, also when the unmap fails because the page is gone.
    fn evict_if_full(&mut self, slot: usize) -> Option<usize> {
        let (resident, start) = (self.resident(), self.config.start);
        let client = &mut self.clients[slot];
        if client.len < resident {
            return None;
        }
        let old = client.ring[client.head];
        client.head = (client.head + 1) % resident;
        client.len -= 1;
        let ret = unsafe { sys_unmap_caller_4k(start + old * 4096, 1) };
        if ret < 0 { None } else { Some(old) }
    }

    fn resident(&self) -> usize {
        self.config.resident.clamp(1, MAX_RESIDENT)
    }

    fn report(&self, served: Served) -> Served {
        (self.config.report)(served);
        served
    }

    /// Reports `served`, then answers the call: a bare reply resumes the faulting thread, a usize reply ends it. The reply's own
    /// result is not needed: it is `ErrorIpcCallerKilled` when the client was killed meanwhile, and the reply then reclaims the
    /// dangling thread.
    fn answer(&self, served: Served) -> Served {
        self.report(served);
        let _ = unsafe {
            match served {
                Served::Shared { .. } | Served::AlreadyMapped { .. } => sys_reply(),
                Served::Ended { error_code, .. } => sys_reply_usize(error_code),
                Served::Refused { ret, .. } | Served::Unidentified { ret, .. } | Served::Failed { ret, .. } => sys_reply_usize(ret as usize),
                Served::Forgotten { .. } => 0,
            }
        };
        served
    }
}

/// Runs `syscall`; when it fails with `ErrorNoQuota`, moves `QUOTA_STEP` 4K quota from the container through this process to this
/// thread and runs it once more.
fn with_quota(syscall: impl Fn() -> isize) -> isize {
    let ret = syscall();
    if ret >= 0 || error_name(ret) != "ErrorNoQuota" {
        return ret;
    }
    unsafe {
        sys_alloc_quota_4k(QUOTA_STEP);
        sys_alloc_thread_quota_4k(QUOTA_STEP);
    }
    syscall()
}

/// Serves the page faults forwarded on descriptor `ep` forever in the calling thread, keeping records of at most `CLIENTS` processes.
pub fn serve<const CLIENTS: usize>(ep: usize, config: &'static Config) -> ! {
    let mut pager = Pager::<CLIENTS>::new(ep, config);
    loop {
        pager.serve_next();
    }
}
