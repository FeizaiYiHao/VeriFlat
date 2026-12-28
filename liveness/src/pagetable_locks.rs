//! Round 3, generalized to every call that holds page tables across steps: who holds the pagetable lock and the 2M window
//! locks of a process, and which steps a cpu inside `mmap_4k` or `unmap_4k` has enabled. A cpu holds one table as a table op
//! (`table_op`: the 4K, 2M and 1G map and unmap calls, the IOMMU map, the four PCI BAR calls, and `unmap_caller_4k`) or two
//! tables as a sharer (`table_sharer`: process and container creation, `share_caller_4k`, and a pages rendezvous between
//! locking and unlocking its tables). Explicit-index style.
use vstd::prelude::*;
use crate::*;
use crate::trace::*;
use crate::frame::*;
use crate::family_kill::{victim_cpus_held, progress_cpu_self_held};
use veriflat_map_4k::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;
use veriflat_syscall_new_thread::syscall_new_endpoint::syscall_new_endpoint_spec::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::syscall_alloc_quota_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::mmap_2m_page_unmapped;
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::mmap_1g_page_unmapped;

verus! {
/// The progress of a call that holds one page table across steps: the 4K, 2M and 1G map and unmap calls, the IOMMU map, the
/// four PCI BAR calls, and `unmap_caller_4k`.
pub open spec fn table_op_progress(p: SyscallProgress) -> bool {
    ||| p is Mmap4k || p is Unmap4k || p is Mmap2m || p is Unmap2m || p is Mmap1g || p is Unmap1g || p is IommuMap4k
    ||| p is MapPciBar4k || p is MapPciBar2m || p is UnmapPciBar4k || p is UnmapPciBar2m || p is UnmapCaller4k
}

/// `c` is inside a call that holds one page table, past its enter step: its cpu is write-locked and its running thread
/// records the call's progress.
pub open spec fn table_op(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& table_op_progress(cur_thread(u, c).syscall_progress->Some_0)
}

pub open spec fn table_progress(u: KernelU, c: CpuId) -> SyscallProgress { cur_thread(u, c).syscall_progress->Some_0 }

/// `c` write-holds its table for the whole call: the 1G calls and the four PCI BAR calls.
pub open spec fn table_writing(u: KernelU, c: CpuId) -> bool {
    let p = table_progress(u, c);
    p is Mmap1g || p is Unmap1g || p is MapPciBar4k || p is MapPciBar2m || p is UnmapPciBar4k || p is UnmapPciBar2m
}

/// `c` is in the fill phase of `mmap_4k` or `mmap_2m`.
pub open spec fn table_filling(u: KernelU, c: CpuId) -> bool {
    let p = table_progress(u, c);
    p is Mmap4k && p->Mmap4k_phase is Fill || p is Mmap2m && p->Mmap2m_phase is Fill
}

/// The table op `c` write-holds its table: it fills it or writes it for the whole call.
pub open spec fn table_op_writes(u: KernelU, c: CpuId) -> bool { table_filling(u, c) || table_writing(u, c) }

/// The peer of the pages rendezvous `c` records.
pub open spec fn ipc_pages_peer(u: KernelU, c: CpuId) -> RwLockThreadPtr {
    let p = table_progress(u, c);
    if p is IpcPages { p->IpcPages_peer } else { p->Share4k_origin->IpcPages_peer }
}

/// The pages rendezvous on `c` sends: its peer was dequeued while receiving.
pub open spec fn ipc_pages_sends(u: KernelU, c: CpuId) -> bool { u.thrd_mp[ipc_pages_peer(u, c)].state->IPC_TRANSIT_wait is Receive }

/// The process the pages rendezvous on `c` shares from: the sender's.
pub open spec fn ipc_pages_source(u: KernelU, c: CpuId) -> RwLockProcessPtr {
    if ipc_pages_sends(u, c) { cur_thread(u, c).owning_prc } else { u.thrd_mp[ipc_pages_peer(u, c)].owning_prc }
}

/// The process the pages rendezvous on `c` shares into: the receiver's.
pub open spec fn ipc_pages_target(u: KernelU, c: CpuId) -> RwLockProcessPtr {
    if ipc_pages_sends(u, c) { u.thrd_mp[ipc_pages_peer(u, c)].owning_prc } else { cur_thread(u, c).owning_prc }
}

/// The process `share_caller_4k` on `c` shares into: its recorded caller's.
pub open spec fn pager_target(u: KernelU, c: CpuId) -> RwLockProcessPtr { u.thrd_mp[cur_thread(u, c).caller->Some_0].owning_prc }

/// The process whose pagetable `c` works on, or, sharing, shares from: the recorded caller's inside `unmap_caller_4k`, the
/// sender's inside a pages rendezvous, and the running thread's otherwise.
pub open spec fn table_proc(u: KernelU, c: CpuId) -> RwLockProcessPtr {
    let p = table_progress(u, c);
    if p is UnmapCaller4k { u.thrd_mp[cur_thread(u, c).caller->Some_0].owning_prc }
    else if p is IpcPages || p is Share4k && p->Share4k_origin is IpcPages { ipc_pages_source(u, c) }
    else { cur_thread(u, c).owning_prc }
}

/// The 4K range `c` records in the table of `table_proc`: its range, the 4K pages of a 2M or 1G range, the one page of a BAR
/// call, the VA range of an IOMMU map, the recorded range of a creation, or the source range of another share.
pub open spec fn table_range(u: KernelU, c: CpuId) -> VaRange4k {
    match table_progress(u, c) {
        SyscallProgress::Mmap4k { range, .. } => range,
        SyscallProgress::Unmap4k { range, .. } => range,
        SyscallProgress::UnmapCaller4k { range, .. } => range,
        SyscallProgress::Mmap2m { range, .. } => range.covering_4k_range(),
        SyscallProgress::Unmap2m { range, .. } => range.covering_4k_range(),
        SyscallProgress::IommuMap4k { va_range, .. } => va_range,
        SyscallProgress::MapPciBar4k { va, .. } => spec_va_range_4k(va, 1),
        SyscallProgress::MapPciBar2m { va, .. } => spec_va_range_4k(va, 1),
        SyscallProgress::UnmapPciBar4k { va, .. } => spec_va_range_4k(va, 1),
        SyscallProgress::UnmapPciBar2m { va, .. } => spec_va_range_4k(va, 1),
        SyscallProgress::NewProcess(r) => r.range,
        SyscallProgress::NewContainer(r) => r.range,
        SyscallProgress::Share4k { source_range, origin, .. } => match origin {
            Share4kOrigin::NewProcess(r) => r.range,
            Share4kOrigin::NewContainer(r) => r.range,
            _ => source_range,
        },
        SyscallProgress::IpcPages { source_range, .. } => source_range,
        _ => spec_va_range_4k(0, 0),
    }
}

/// The 4K range sharer `c` shares into: the recorded range of a creation, the target range of another share.
pub open spec fn sharer_target_range(u: KernelU, c: CpuId) -> VaRange4k {
    match table_progress(u, c) {
        SyscallProgress::Share4k { target_range, origin, .. } => match origin {
            Share4kOrigin::NewProcess(r) => r.range,
            Share4kOrigin::NewContainer(r) => r.range,
            _ => target_range,
        },
        SyscallProgress::IpcPages { target_range, .. } => target_range,
        _ => table_range(u, c),
    }
}

/// `c` write-holds the existing 2M windows of its recorded ranges: every table op but the 1G calls and the BAR unmaps, and
/// every sharer but a pages rendezvous before its check whose ranges are not both user ranges.
pub open spec fn table_windowed(u: KernelU, c: CpuId) -> bool {
    let p = table_progress(u, c);
    &&& !(p is Mmap1g || p is Unmap1g || p is UnmapPciBar4k || p is UnmapPciBar2m)
    &&& p is IpcPages ==> user_va_range(u, p->IpcPages_source_range) && user_va_range(u, p->IpcPages_target_range)
}

/// Every 2M window of the range of table op `c` exists: a 4K or 2M map outside its fill phase, or a 4K or 2M unmap.
pub open spec fn table_windows_required(u: KernelU, c: CpuId) -> bool {
    let p = table_progress(u, c);
    (p is Mmap4k || p is Mmap2m) && !table_filling(u, c) || p is Unmap4k || p is Unmap2m || p is UnmapCaller4k
}

/// `p` records process or container creation, a share of any origin, or a pages rendezvous between locking and checking its
/// page tables.
pub open spec fn sharer_progress(p: SyscallProgress) -> bool {
    ||| p is NewProcess || p is NewContainer || p is Share4k
    ||| p is IpcPages && (p->IpcPages_phase is Read || p->IpcPages_phase is Fill) && p->IpcPages_result is None
}

/// `x` holds two page tables across steps: it is inside `new_process` or `new_container` (`creation_sharer`), inside
/// `share_caller_4k` past its enter step (`pager_sharer`), or inside a pages rendezvous between locking and unlocking both
/// tables (`ipc_pages_tables_holder`). It read-holds its source table and write-holds or reads the table it shares into.
pub open spec fn table_sharer(u: KernelU, x: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, x)
    &&& u.cpu_arr[x as int].lock_state is WriteLocked
    &&& u.cpu_arr[x as int].current_thrd is Some
    &&& cur_thread(u, x).syscall_progress is Some
    &&& sharer_progress(table_progress(u, x))
}

/// `x` is inside `new_process` or `new_container`: before publishing the child, or sharing into it.
pub open spec fn creation_sharer(u: KernelU, x: CpuId) -> bool {
    let p = table_progress(u, x);
    &&& table_sharer(u, x)
    &&& p is NewProcess || p is NewContainer || p is Share4k && (p->Share4k_origin is NewProcess || p->Share4k_origin is NewContainer)
}

/// `x` is inside `share_caller_4k` past its enter step, sharing into its recorded caller's process.
pub open spec fn pager_sharer(u: KernelU, x: CpuId) -> bool {
    table_sharer(u, x) && table_progress(u, x) is Share4k && table_progress(u, x)->Share4k_origin is ShareCaller4k
}

/// `x` is inside a pages rendezvous between locking and unlocking both page tables.
pub open spec fn ipc_pages_tables_holder(u: KernelU, x: CpuId) -> bool {
    let p = table_progress(u, x);
    &&& table_sharer(u, x)
    &&& p is IpcPages || p is Share4k && p->Share4k_origin is IpcPages
}

/// Sharer `x` may read the table it shares into instead of write-holding it: a pager or a pages rendezvous, which downgrade
/// after filling.
pub open spec fn sharer_downgrades(u: KernelU, x: CpuId) -> bool { pager_sharer(u, x) || ipc_pages_tables_holder(u, x) }

/// The pager `c` fills its caller's table: it write-holds it, before downgrading. U records this phase only in the lock.
pub open spec fn pager_filling(u: KernelU, c: CpuId) -> bool { table_lock(u, pager_target(u, c)) is WriteLocked }

/// `x` shares into the root process of the child container it has published.
pub open spec fn sharer_into_child_container(u: KernelU, x: CpuId) -> bool {
    table_progress(u, x) is Share4k && table_progress(u, x)->Share4k_origin is NewContainer
}

/// The child container sharer `x` has published.
pub open spec fn sharer_child_container(u: KernelU, x: CpuId) -> RwLockContainerPtr { table_progress(u, x)->Share4k_origin->NewContainer_0.child_ctn->Some_0 }

/// The process sharer `x` shares into, if any: the published child of a creation, the root process of a published child
/// container, the receiver of a pages rendezvous, or a pager's caller.
pub open spec fn sharer_child(u: KernelU, x: CpuId) -> Option<RwLockProcessPtr> {
    let p = table_progress(u, x);
    if p is IpcPages { Some(ipc_pages_target(u, x)) }
    else if p is Share4k {
        match p->Share4k_origin {
            Share4kOrigin::NewProcess(r) => r.child,
            Share4kOrigin::NewContainer(r) => if u.ctn_mp.dom().contains(r.child_ctn->Some_0) { Some(u.ctn_mp[r.child_ctn->Some_0].root_prc) } else { None },
            Share4kOrigin::IpcPages { peer } => Some(ipc_pages_target(u, x)),
            Share4kOrigin::ShareCaller4k => Some(pager_target(u, x)),
        }
    } else { None }
}

pub open spec fn table_present(u: KernelU, p: RwLockProcessPtr) -> bool { u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some }

pub open spec fn table_lock(u: KernelU, p: RwLockProcessPtr) -> LockStateU { u.prc_mp[p].pt->Some_0.lock_state }

pub open spec fn table_windows(u: KernelU, p: RwLockProcessPtr) -> Map<WindowVa, LockStateU> { u.prc_mp[p].pt->Some_0.pt_window_locks }

/// What the lock invariants read of process `p`.
pub open spec fn table_view(u: KernelU, p: RwLockProcessPtr) -> (bool, LockStateU, Map<WindowVa, LockStateU>) { (table_present(u, p), table_lock(u, p), table_windows(u, p)) }

/// Window `w` of process `p` is not read-locked, and a cpu write-holding it holds windows and works on `p` with `w` among the
/// 2M windows of its range there, or shares into `p` with `w` among the 2M windows of the range it shares into.
pub open spec fn window_held_by_op(u: KernelU, p: RwLockProcessPtr, w: WindowVa) -> bool {
    let x = table_windows(u, p)[w]->WriteLocked_writer;
    &&& !(table_windows(u, p)[w] is ReadLocked)
    &&& table_windows(u, p)[w] is WriteLocked ==> table_windowed(u, x)
    &&& table_windows(u, p)[w] is WriteLocked ==> {
        ||| (table_op(u, x) || table_sharer(u, x)) && table_proc(u, x) == p && va_range_2m_windows(table_range(u, x)).contains(w)
        ||| table_sharer(u, x) && sharer_child(u, x) == Some(p) && va_range_2m_windows(sharer_target_range(u, x)).contains(w)
    }
}

/// `x` is inside `kill_process` at a reclaim or quota stage, where it write-holds its target's page table.
pub open spec fn table_killer(u: KernelU, x: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, x)
    &&& u.cpu_arr[x as int].lock_state is WriteLocked
    &&& u.cpu_arr[x as int].current_thrd is Some
    &&& cur_thread(u, x).syscall_progress is Some
    &&& {
        let prog = cur_thread(u, x).syscall_progress->Some_0;
        ||| prog is KillProcess && (prog->KillProcess_stage is Reclaim || prog->KillProcess_stage is Quota)
        ||| prog is KillContainer && prog->KillContainer_stage is Process
            && (prog->KillContainer_stage->Process_stage is Reclaim || prog->KillContainer_stage->Process_stage is Quota)
        ||| prog is ThreadExitReclaim || prog is ThreadExitQuota
    }
}

/// The target whose page table killer `x` holds.
pub open spec fn table_killer_proc(u: KernelU, x: CpuId) -> RwLockProcessPtr {
    let prog = cur_thread(u, x).syscall_progress->Some_0;
    if prog is KillProcess { prog->KillProcess_prc_ptr }
    else if prog is KillContainer { prog->KillContainer_stage->Process_prc_ptr }
    else { cur_thread(u, x).owning_prc }
}

/// Lock holder consistency of process `p`: the writer of its pagetable is a table op on `p` that fills it or writes it for
/// the whole call, a killer reclaiming it, or a sharer sharing into it; every reader is a reader of `reader_ok`; and every
/// window holds `window_held_by_op`.
pub open spec fn table_locks_held_by_ops_at(u: KernelU, p: RwLockProcessPtr) -> bool {
    &&& table_lock(u, p) is WriteLocked ==> {
        let x = table_lock(u, p)->WriteLocked_writer;
        ||| table_op(u, x) && table_proc(u, x) == p && table_op_writes(u, x)
        ||| table_killer(u, x) && table_killer_proc(u, x) == p
        ||| table_sharer(u, x) && sharer_child(u, x) == Some(p)
    }
    &&& forall|x: CpuId| #![trigger table_lock(u, p).readers().contains(x)] table_lock(u, p).readers().contains(x) ==> reader_ok(u, p, x)
    &&& forall|w: WindowVa| #![trigger table_windows(u, p).dom().contains(w)] table_windows(u, p).dom().contains(w) ==> window_held_by_op(u, p, w)
}

/// A reader `x` of the pagetable of `p` is a table op on `p` that neither fills nor writes it, a sharer sharing from `p`, or
/// a pager or pages rendezvous sharing into `p` after filling it.
pub open spec fn reader_ok(u: KernelU, p: RwLockProcessPtr, x: CpuId) -> bool {
    ||| table_op(u, x) && table_proc(u, x) == p && !table_op_writes(u, x)
    ||| table_sharer(u, x) && table_proc(u, x) == p
    ||| sharer_downgrades(u, x) && sharer_child(u, x) == Some(p)
}

/// The threads `c` names besides its running thread are write-held by it: the caller of `unmap_caller_4k` or of a pager,
/// which waits for its reply after a page fault, and the peer of a pages rendezvous, which is in transit with it.
pub open spec fn cpu_refs_held(u: KernelU, c: CpuId) -> bool {
    &&& table_op(u, c) && table_progress(u, c) is UnmapCaller4k || pager_sharer(u, c) ==> {
        let f = cur_thread(u, c).caller->Some_0;
        &&& cur_thread(u, c).caller is Some && u.thrd_mp.dom().contains(f)
        &&& u.thrd_mp[f].lock_state == (LockStateU::WriteLocked { writer: c })
        &&& u.thrd_mp[f].state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    }
    &&& ipc_pages_tables_holder(u, c) ==> {
        let peer = ipc_pages_peer(u, c);
        &&& u.thrd_mp.dom().contains(peer)
        &&& u.thrd_mp[peer].lock_state == (LockStateU::WriteLocked { writer: c })
        &&& u.thrd_mp[peer].state is IPC_TRANSIT
    }
}

/// What sharer `c` holds of the pagetables: its recorded source range is well formed and non-empty, it read-holds the
/// source pagetable and, holding windows, write-holds every existing 2M window of its range there; the table it shares into
/// belongs to another process and is write-held by it, or, for a pager or a pages rendezvous, read-held by it, which then,
/// holding windows, write-holds the existing windows of the target range there; and it write-holds the threads it names.
pub open spec fn sharer_holds_tables(u: KernelU, c: CpuId) -> bool {
    let p = table_proc(u, c);
    let ch = sharer_child(u, c)->Some_0;
    &&& table_range(u, c).wf() && table_range(u, c).len > 0
    &&& table_present(u, p) && table_lock(u, p).read_held_by(c)
    &&& op_holds_range_windows(u, c)
    &&& sharer_child(u, c) is Some ==> ch != p && table_present(u, ch)
    &&& sharer_child(u, c) is Some ==> table_lock(u, ch) == (LockStateU::WriteLocked { writer: c }) || sharer_downgrades(u, c) && table_lock(u, ch).read_held_by(c)
    &&& sharer_downgrades(u, c) && table_windowed(u, c) ==> sharer_holds_child_windows(u, c)
    &&& sharer_downgrades(u, c) ==> sharer_target_range(u, c).wf() && sharer_target_range(u, c).len == table_range(u, c).len
    &&& cpu_refs_held(u, c)
    &&& downgrader_fill_ok(u, c)
}

/// The thread whose 4K quota pays for the directory pages sharer `c` installs into the table it shares into: a pager's
/// caller, or the receiver of a pages rendezvous (the peer when `c` sends, its running thread otherwise).
pub open spec fn sharer_payer(u: KernelU, c: CpuId) -> RwLockThreadPtr {
    if pager_sharer(u, c) { cur_thread(u, c).caller->Some_0 }
    else if ipc_pages_sends(u, c) { ipc_pages_peer(u, c) }
    else { u.cpu_arr[c as int].current_thrd->Some_0 }
}

/// The 4K quota of `sharer_payer`.
pub open spec fn sharer_payer_quota(u: KernelU, c: CpuId) -> usize { u.thrd_mp[sharer_payer(u, c)].quota_4k }

/// A sharer that downgrades (a pager or a pages rendezvous) has shared at most its range, and nothing while it still
/// write-holds the table it shares into; holding windows and reading that table it finds every 2M window of its target range
/// there; sharing and write-holding it, it finds them or its payer has 4K quota left for a directory page; a pages
/// rendezvous before its check write-holds the target exactly when it locked it to fill.
pub open spec fn downgrader_fill_ok(u: KernelU, c: CpuId) -> bool {
    let ch = sharer_child(u, c)->Some_0;
    let prog = table_progress(u, c);
    &&& sharer_downgrades(u, c) ==> sharer_shared(u, c) <= table_range(u, c).len
    &&& sharer_downgrades(u, c) && table_lock(u, ch) is WriteLocked ==> sharer_shared(u, c) == 0
    &&& sharer_downgrades(u, c) && table_windowed(u, c) && table_lock(u, ch).read_held_by(c)
        ==> pagetable_range_windows_exist(table_windows(u, ch), sharer_target_range(u, c))
    &&& sharer_downgrades(u, c) && prog is Share4k && table_lock(u, ch) is WriteLocked
        ==> pagetable_range_windows_exist(table_windows(u, ch), sharer_target_range(u, c)) || sharer_payer_quota(u, c) > 0
    &&& prog is IpcPages ==> (table_lock(u, ch) is WriteLocked <==> prog->IpcPages_phase is Fill)
}

/// A downgrading sharer `c` keeps how much it has shared and the quota of its payer.
pub open spec fn sharer_counts_same(u: KernelU, u2: KernelU, c: CpuId) -> bool {
    &&& pager_sharer(u2, c) == pager_sharer(u, c)
    &&& table_sharer(u, c) ==> table_progress(u2, c) == table_progress(u, c)
    &&& sharer_downgrades(u, c) ==> sharer_shared(u2, c) == sharer_shared(u, c) && sharer_payer(u2, c) == sharer_payer(u, c)
        && sharer_payer_quota(u2, c) == sharer_payer_quota(u, c)
}

/// Sharer `c` write-holds every existing 2M window of the range it shares into, in the table it shares into.
pub open spec fn sharer_holds_child_windows(u: KernelU, c: CpuId) -> bool {
    forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u, c)).contains(w)] va_range_2m_windows(sharer_target_range(u, c)).contains(w)
        && table_windows(u, sharer_child(u, c)->Some_0).dom().contains(w) ==> table_windows(u, sharer_child(u, c)->Some_0)[w] == (LockStateU::WriteLocked { writer: c })
}

/// The pages sharer `c` has shared: none before it shares.
pub open spec fn sharer_shared(u: KernelU, c: CpuId) -> int { if table_progress(u, c) is Share4k { table_progress(u, c)->Share4k_shared as int } else { 0 } }

/// Once past its checks, the source pages sharer `c` has still to share are mapped in its source and, once it shares into a
/// process, their target pages are not mapped there.
pub open spec fn sharer_vas(u: KernelU, c: CpuId) -> bool {
    let r = table_range(u, c);
    let rt = sharer_target_range(u, c);
    let ch = sharer_child(u, c)->Some_0;
    &&& !(table_progress(u, c) is IpcPages) ==> forall|k: int| #![trigger r.view()[k]] sharer_shared(u, c) <= k < r.len ==> table_mapping(u, c).dom().contains(r.view()[k])
    &&& !(table_progress(u, c) is IpcPages) && sharer_child(u, c) is Some ==> forall|k: int| #![trigger rt.view()[k]] #![trigger r.view()[k]] sharer_shared(u, c) <= k < r.len
        ==> !u.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k])
}

/// Every creation sharer write-holds the process of the child it has published.
pub open spec fn sharer_children_held(u: KernelU) -> bool {
    forall|c: CpuId| #![trigger table_sharer(u, c)] table_sharer(u, c) && creation_sharer(u, c) && sharer_child(u, c) is Some
        ==> u.prc_mp[sharer_child(u, c)->Some_0].lock_state == (LockStateU::WriteLocked { writer: c })
}

/// The table op `c` keeps its thread write-locked and, holding windows, a well-formed non-empty range, and its progress is in
/// range: at most every page done, no directory recorded once every page is mapped, quota left for a leaf of every page
/// still to map, no page mapped in a fill phase, and the flush recorded only once every page is cleared.
pub open spec fn table_op_shape(u: KernelU, c: CpuId) -> bool {
    let prog = table_progress(u, c);
    let t = cur_thread(u, c);
    &&& t.lock_state is WriteLocked
    &&& table_windowed(u, c) ==> table_range(u, c).wf() && table_range(u, c).len > 0
    &&& prog is Mmap4k ==> prog->Mmap4k_mapped <= prog->Mmap4k_range.len && (prog->Mmap4k_mapped == prog->Mmap4k_range.len ==> prog->Mmap4k_directory is None)
    &&& prog is Mmap4k ==> t.quota_4k >= prog->Mmap4k_range.len - prog->Mmap4k_mapped
    &&& prog is Mmap4k && prog->Mmap4k_phase is Fill ==> prog->Mmap4k_mapped == 0
    &&& prog is Unmap4k ==> prog->Unmap4k_unmapped <= prog->Unmap4k_range.len && (prog->Unmap4k_flushed ==> prog->Unmap4k_unmapped == prog->Unmap4k_range.len)
    &&& prog is UnmapCaller4k ==> prog->UnmapCaller4k_unmapped <= prog->UnmapCaller4k_range.len
        && (prog->UnmapCaller4k_flushed ==> prog->UnmapCaller4k_unmapped == prog->UnmapCaller4k_range.len)
    &&& prog is Mmap2m ==> prog->Mmap2m_range.wf() && prog->Mmap2m_mapped <= prog->Mmap2m_range.len
        && (prog->Mmap2m_mapped == prog->Mmap2m_range.len ==> prog->Mmap2m_directory is None)
    &&& prog is Mmap2m ==> t.quota_2m >= prog->Mmap2m_range.len - prog->Mmap2m_mapped && (prog->Mmap2m_phase is Fill ==> prog->Mmap2m_mapped == 0)
    &&& prog is Unmap2m ==> prog->Unmap2m_range.wf() && prog->Unmap2m_unmapped <= prog->Unmap2m_range.len
        && (prog->Unmap2m_flushed ==> prog->Unmap2m_unmapped == prog->Unmap2m_range.len)
    &&& prog is Mmap1g ==> prog->Mmap1g_range.wf() && prog->Mmap1g_range.len > 0 && prog->Mmap1g_mapped <= prog->Mmap1g_range.len
        && (prog->Mmap1g_mapped == prog->Mmap1g_range.len ==> !prog->Mmap1g_directory) && t.quota_1g >= prog->Mmap1g_range.len - prog->Mmap1g_mapped
    &&& prog is Unmap1g ==> prog->Unmap1g_range.wf() && prog->Unmap1g_range.len > 0 && prog->Unmap1g_unmapped <= prog->Unmap1g_range.len
        && (prog->Unmap1g_flushed ==> prog->Unmap1g_unmapped == prog->Unmap1g_range.len)
    &&& prog is IommuMap4k ==> prog->IommuMap4k_iova_range.wf() && prog->IommuMap4k_iova_range.len == prog->IommuMap4k_va_range.len
        && prog->IommuMap4k_mapped <= prog->IommuMap4k_va_range.len && (prog->IommuMap4k_mapped == prog->IommuMap4k_va_range.len ==> prog->IommuMap4k_directory is None)
}

/// The table op `c` holds the pagetable of `table_proc`, for writing while it fills or writes it and for reading otherwise;
/// holding windows, it write-holds every existing 2M window of its range; a reading 4K or 2M map or unmap finds every such
/// window in place; and it write-holds the threads it names.
pub open spec fn table_op_holds_locks(u: KernelU, c: CpuId) -> bool {
    &&& table_present(u, table_proc(u, c))
    &&& table_op_writes(u, c) ==> table_lock(u, table_proc(u, c)) == (LockStateU::WriteLocked { writer: c })
    &&& !table_op_writes(u, c) ==> table_lock(u, table_proc(u, c)).read_held_by(c)
    &&& op_holds_range_windows(u, c)
    &&& table_windows_required(u, c) ==> pagetable_range_windows_exist(table_windows(u, table_proc(u, c)), table_range(u, c))
    &&& cpu_refs_held(u, c)
}

/// Holding windows, `c` write-holds every existing 2M window of its range in the table of `table_proc`.
pub open spec fn op_holds_range_windows(u: KernelU, c: CpuId) -> bool {
    forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u, c)).contains(w)] table_windowed(u, c) && va_range_2m_windows(table_range(u, c)).contains(w)
        && table_windows(u, table_proc(u, c)).dom().contains(w) ==> table_windows(u, table_proc(u, c))[w] == (LockStateU::WriteLocked { writer: c })
}

/// The 4K mapping of the pagetable `c` works on.
pub open spec fn table_mapping(u: KernelU, c: CpuId) -> Map<VAddr, MapEntry> { u.prc_mp[table_proc(u, c)].pt->Some_0.mapping_4k }

/// The pagetable `c` works on.
pub open spec fn table_pagetable(u: KernelU, c: CpuId) -> PageTableU { u.prc_mp[table_proc(u, c)].pt->Some_0 }

/// The pages the table op `c` has still to map are free for its leaf, and those it has still to clear are mapped to RAM;
/// an IOMMU map's pages still to map are mapped to RAM in the pagetable and unmapped in the IOMMU table.
pub open spec fn table_op_vas(u: KernelU, c: CpuId) -> bool {
    let prog = table_progress(u, c);
    let pt = table_pagetable(u, c);
    &&& prog is Mmap4k ==> forall|k: int| #![trigger prog->Mmap4k_range.view()[k]] prog->Mmap4k_mapped <= k < prog->Mmap4k_range.len
        ==> !table_mapping(u, c).dom().contains(prog->Mmap4k_range.view()[k])
    &&& prog is Unmap4k ==> forall|k: int| #![trigger prog->Unmap4k_range.view()[k]] prog->Unmap4k_unmapped <= k < prog->Unmap4k_range.len
        ==> table_mapping(u, c).dom().contains(prog->Unmap4k_range.view()[k]) && !table_mapping(u, c)[prog->Unmap4k_range.view()[k]].is_io
    &&& prog is UnmapCaller4k ==> forall|k: int| #![trigger prog->UnmapCaller4k_range.view()[k]] prog->UnmapCaller4k_unmapped <= k < prog->UnmapCaller4k_range.len
        ==> table_mapping(u, c).dom().contains(prog->UnmapCaller4k_range.view()[k]) && !table_mapping(u, c)[prog->UnmapCaller4k_range.view()[k]].is_io
    &&& prog is Mmap2m ==> forall|k: int| #![trigger prog->Mmap2m_range.view()[k]] prog->Mmap2m_mapped <= k < prog->Mmap2m_range.len
        ==> mmap_2m_page_unmapped(pt, prog->Mmap2m_range.view()[k])
    &&& prog is Unmap2m ==> forall|k: int| #![trigger prog->Unmap2m_range.view()[k]] prog->Unmap2m_unmapped <= k < prog->Unmap2m_range.len
        ==> pt.mapping_2m.dom().contains(prog->Unmap2m_range.view()[k]) && !pt.mapping_2m[prog->Unmap2m_range.view()[k]].is_io
    &&& prog is Mmap1g ==> forall|k: int| #![trigger prog->Mmap1g_range.view()[k]] prog->Mmap1g_mapped <= k < prog->Mmap1g_range.len
        ==> mmap_1g_page_unmapped(pt, prog->Mmap1g_range.view()[k])
    &&& prog is Unmap1g ==> forall|k: int| #![trigger prog->Unmap1g_range.view()[k]] prog->Unmap1g_unmapped <= k < prog->Unmap1g_range.len
        ==> pt.mapping_1g.dom().contains(prog->Unmap1g_range.view()[k])
    &&& prog is IommuMap4k ==> forall|k: int| #![trigger prog->IommuMap4k_va_range.view()[k]] prog->IommuMap4k_mapped <= k < prog->IommuMap4k_va_range.len
        ==> table_mapping(u, c).dom().contains(prog->IommuMap4k_va_range.view()[k]) && !table_mapping(u, c)[prog->IommuMap4k_va_range.view()[k]].is_io
            && !u.prc_mp[table_proc(u, c)].it->Some_0.mapping_4k.dom().contains(prog->IommuMap4k_iova_range.view()[k])
}

/// VA progress of every cpu inside.
pub open spec fn table_ops_vas(u: KernelU) -> bool {
    &&& forall|c: CpuId| #![trigger table_op(u, c)] table_op(u, c) ==> table_op_vas(u, c)
    &&& forall|c: CpuId| #![trigger table_sharer(u, c)] table_sharer(u, c) ==> sharer_vas(u, c)
}

/// Pagetable lock consistency: every pagetable and window lock is held only as `table_locks_held_by_ops_at` allows, every
/// table op holds its table in the mode of its phase, and every sharer holds its tables.
pub open spec fn pagetable_locks_consistent(u: KernelU) -> bool {
    &&& forall|p: RwLockProcessPtr| #![trigger table_present(u, p)] table_present(u, p) ==> table_locks_held_by_ops_at(u, p)
    &&& forall|c: CpuId| #![trigger table_op(u, c)] table_op(u, c) ==> table_op_holds_locks(u, c) && table_op_shape(u, c)
    &&& forall|c: CpuId| #![trigger table_sharer(u, c)] table_sharer(u, c) ==> sharer_holds_tables(u, c)
}

/// No cpu is a table op, and every pagetable and window is unlocked.
pub open spec fn pagetables_quiescent(u: KernelU) -> bool {
    &&& forall|c: CpuId| #![trigger table_op(u, c)] !table_op(u, c)
    &&& forall|p: RwLockProcessPtr| #![trigger table_present(u, p)] table_present(u, p) ==> {
        &&& table_lock(u, p) is Unlocked
        &&& forall|w: WindowVa| #![trigger table_windows(u, p).dom().contains(w)] table_windows(u, p).dom().contains(w) ==> table_windows(u, p)[w] is Unlocked
    }
}

/// `c` has the same status in `u` and `u2`: whether and how it holds tables, which tables, which ranges, and the threads it names.
pub open spec fn table_status_same(u: KernelU, u2: KernelU, c: CpuId) -> bool {
    &&& table_sharer(u2, c) == table_sharer(u, c)
    &&& table_sharer(u, c) ==> table_proc(u2, c) == table_proc(u, c) && table_range(u2, c) == table_range(u, c) && sharer_child(u2, c) == sharer_child(u, c)
        && sharer_target_range(u2, c) == sharer_target_range(u, c) && creation_sharer(u2, c) == creation_sharer(u, c)
        && sharer_downgrades(u2, c) == sharer_downgrades(u, c) && table_windowed(u2, c) == table_windowed(u, c)
    &&& table_op(u2, c) == table_op(u, c)
    &&& table_op(u, c) ==> table_proc(u2, c) == table_proc(u, c) && table_filling(u2, c) == table_filling(u, c) && table_writing(u2, c) == table_writing(u, c)
        && table_range(u2, c) == table_range(u, c) && table_windowed(u2, c) == table_windowed(u, c) && table_windows_required(u2, c) == table_windows_required(u, c)
    &&& table_killer(u2, c) == table_killer(u, c)
    &&& table_killer(u, c) ==> table_killer_proc(u2, c) == table_killer_proc(u, c)
    &&& cpu_refs_held(u2, c) == cpu_refs_held(u, c)
}

pub open spec fn other_cpu_unchanged(u: KernelU, u2: KernelU, x: CpuId) -> bool {
    table_status_same(u, u2, x) && (table_op(u, x) ==> table_op_shape(u2, x) == table_op_shape(u, x)) && sharer_counts_same(u, u2, x)
}

/// A step of `d` leaves every other cpu's status and shape alone.
pub open spec fn others_unchanged(u: KernelU, u2: KernelU, d: CpuId) -> bool { forall|x: CpuId| #![trigger other_cpu_unchanged(u, u2, x)] x != d ==> other_cpu_unchanged(u, u2, x) }

/// Window `w` of `p` after a step of `d` keeps its value, or is new on a table `d` write-holds and works on or shares into,
/// held by `d` exactly when `d` holds windows and its range there covers `w`.
pub open spec fn window_kept_or_new(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr, w: WindowVa) -> bool {
    ||| table_windows(u, p).dom().contains(w) && table_windows(u2, p)[w] == table_windows(u, p)[w]
    ||| !table_windows(u, p).dom().contains(w) && table_lock(u, p) == (LockStateU::WriteLocked { writer: d }) && table_op(u, d) && table_proc(u, d) == p
        && table_windows(u2, p)[w] == (if table_windowed(u, d) && va_range_2m_windows(table_range(u, d)).contains(w) { LockStateU::WriteLocked { writer: d } } else { LockStateU::Unlocked })
    ||| !table_windows(u, p).dom().contains(w) && table_lock(u, p) == (LockStateU::WriteLocked { writer: d }) && table_sharer(u, d) && sharer_child(u, d) == Some(p)
        && table_windows(u2, p)[w]
            == (if table_windowed(u, d) && va_range_2m_windows(sharer_target_range(u, d)).contains(w) { LockStateU::WriteLocked { writer: d } } else { LockStateU::Unlocked })
}

/// The mappings the VA progress reads of process `p`: its pagetable's 4K, 2M and 1G mappings and its IOMMU table's 4K mapping.
pub open spec fn table_maps(u: KernelU, p: RwLockProcessPtr) -> (Map<VAddr, MapEntry>, Map<VAddr, MapEntry>, Map<VAddr, MapEntry>, Map<VAddr, MapEntry>) {
    let pt = u.prc_mp[p].pt->Some_0;
    (pt.mapping_4k, pt.mapping_2m, pt.mapping_1g, u.prc_mp[p].it->Some_0.mapping_4k)
}

/// What the status of a cpu other than `d` reads beyond its own entry and running thread stays: a thread that a cpu other
/// than `d` write-holds and that runs nowhere keeps its lock, process, and state; a cpu other than `d` sharing into a child
/// container finds it in the container map exactly when it was, with the same root process; and the user-VA bound stays.
pub open spec fn holder_refs_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].lock_state is WriteLocked
        && u.thrd_mp[t].lock_state->WriteLocked_writer != d && !(u.thrd_mp[t].state is RUNNING)
        ==> u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].lock_state == u.thrd_mp[t].lock_state && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc
            && u2.thrd_mp[t].state == u.thrd_mp[t].state && u2.thrd_mp[t].quota_4k == u.thrd_mp[t].quota_4k
    &&& forall|x: CpuId| #![trigger table_sharer(u, x)] x != d && table_sharer(u, x) && sharer_into_child_container(u, x)
        ==> u2.ctn_mp.dom().contains(sharer_child_container(u, x)) == u.ctn_mp.dom().contains(sharer_child_container(u, x))
            && (u.ctn_mp.dom().contains(sharer_child_container(u, x))
                ==> u2.ctn_mp[sharer_child_container(u, x)].root_prc == u.ctn_mp[sharer_child_container(u, x)].root_prc)
    &&& u2.kernel_l4_end == u.kernel_l4_end
}

/// A quiescent state, as after boot, has consistent pagetable locks.
pub proof fn pagetables_quiescent_implies_locks_consistent(u: KernelU)
    requires pagetables_quiescent(u), forall|c: CpuId| #![trigger table_sharer(u, c)] !table_sharer(u, c),
    ensures pagetable_locks_consistent(u), table_ops_vas(u),
{
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u, p)] table_present(u, p) implies table_locks_held_by_ops_at(u, p) by {
        assert forall|w: WindowVa| #![trigger table_windows(u, p).dom().contains(w)] table_windows(u, p).dom().contains(w) implies window_held_by_op(u, p, w) by {};
    };
}

/// A kept cpu other than `d` whose named threads and child container keep what its status reads keeps its status and shape.
pub proof fn cpu_and_refs_kept_implies_other_cpu_unchanged(u: KernelU, u2: KernelU, d: CpuId, x: CpuId)
    requires pagetable_locks_consistent(u), x != d, cpu_kept(u, u2, x), holder_refs_kept(u, u2, d),
    ensures other_cpu_unchanged(u, u2, x),
{
    if table_op(u, x) { assert(table_op_holds_locks(u, x)); }
    if table_sharer(u, x) {
        assert(sharer_holds_tables(u, x));
        if sharer_downgrades(u, x) {
            let y = sharer_payer(u, x);
            if pager_sharer(u, x) || ipc_pages_sends(u, x) { assert(u2.thrd_mp[y].quota_4k == u.thrd_mp[y].quota_4k); }
            assert(u2.thrd_mp[ipc_pages_peer(u, x)].state == u.thrd_mp[ipc_pages_peer(u, x)].state || !ipc_pages_tables_holder(u, x));
        }
    }
}

/// Every kept cpu other than `d`, whose named threads and child container keep what its status reads, keeps its status and
/// shape.
pub proof fn cpus_and_refs_kept_implies_others_unchanged(u: KernelU, u2: KernelU, d: CpuId)
    requires pagetable_locks_consistent(u), others_kept(u, u2, d), holder_refs_kept(u, u2, d),
    ensures others_unchanged(u, u2, d),
{
    assert forall|x: CpuId| #![trigger other_cpu_unchanged(u, u2, x)] x != d implies other_cpu_unchanged(u, u2, x) by {
        if index_valid(NUM_CPUS, x) {
            // The cpu of `d`'s running victim runs no thread with progress before or after: it has no table status.
            if victim_cpu_step(u, u2, x, d) { assert(!table_op(u, x) && !table_op(u2, x) && !table_sharer(u, x) && !table_sharer(u2, x)); }
            else { cpu_and_refs_kept_implies_other_cpu_unchanged(u, u2, d, x); }
        }
    };
}

/// A step whose lock reads are unchanged but for windows that stay or are new on a table `d` write-holds, while `d` keeps its
/// status and shape, keeps pagetable lock consistency.
pub proof fn table_frame_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), table_status_same(u, u2, d), table_op(u, d) ==> table_op_shape(u2, d),
        table_sharer(u2, d) ==> downgrader_fill_ok(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
            && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())),
        forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
            table_present(u2, p) && table_windows(u2, p).dom().contains(w) ==> window_kept_or_new(u, u2, d, p, w),
    ensures pagetable_locks_consistent(u2),
{
    if table_op(u, d) { assert(table_op_holds_locks(u, d)); }
    if table_sharer(u, d) { assert(sharer_holds_tables(u, d)); }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        assert(table_locks_held_by_ops_at(u, p));
        let lk = table_lock(u, p);
        if lk is WriteLocked && lk->WriteLocked_writer != d { assert(other_cpu_unchanged(u, u2, lk->WriteLocked_writer)); }
        assert forall|x: CpuId| #![trigger table_lock(u2, p).readers().contains(x)] table_lock(u2, p).readers().contains(x)
            implies reader_ok(u2, p, x) by {
            assert(table_lock(u, p).readers().contains(x));
            if x != d { assert(other_cpu_unchanged(u, u2, x)); }
        };
        assert forall|w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)] table_windows(u2, p).dom().contains(w) implies window_held_by_op(u2, p, w) by {
            assert(window_kept_or_new(u, u2, d, p, w));
            if table_windows(u, p).dom().contains(w) {
                assert(window_held_by_op(u, p, w));
                let x = table_windows(u, p)[w]->WriteLocked_writer;
                if table_windows(u, p)[w] is WriteLocked && x != d { assert(other_cpu_unchanged(u, u2, x)); }
            }
        };
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        if c != d { assert(other_cpu_unchanged(u, u2, c)); }
        assert(table_op(u, c) && table_op_holds_locks(u, c));
        let p = table_proc(u, c);
        let rc = table_range(u, c);
        assert(table_present(u2, p));
        assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] table_windowed(u2, c) && va_range_2m_windows(table_range(u2, c)).contains(w)
            && table_windows(u2, p).dom().contains(w) implies table_windows(u2, p)[w] == (LockStateU::WriteLocked { writer: c }) by {
            assert(window_kept_or_new(u, u2, d, p, w) && va_range_2m_windows(rc).contains(w));
            if !table_windows(u, p).dom().contains(w) && c != d && !table_op_writes(u, c) { assert(table_lock(u, p).read_held_by(c)); }
        };
        if table_windows_required(u2, c) {
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                implies table_windows(u2, p).dom().contains(w) by { assert(va_range_2m_windows(rc).contains(w) && table_windows(u, p).dom().contains(w)); };
        }
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        if c != d { assert(other_cpu_unchanged(u, u2, c)); }
        assert(table_sharer(u, c) && sharer_holds_tables(u, c));
        let p = table_proc(u, c);
        assert(table_present(u2, p));
        assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] table_windowed(u2, c) && va_range_2m_windows(table_range(u2, c)).contains(w)
            && table_windows(u2, p).dom().contains(w) implies table_windows(u2, p)[w] == (LockStateU::WriteLocked { writer: c }) by {
            assert(window_kept_or_new(u, u2, d, p, w) && va_range_2m_windows(table_range(u, c)).contains(w));
            if !table_windows(u, p).dom().contains(w) { assert(table_lock(u, p).read_held_by(c)); }
        };
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            assert(table_present(u2, ch));
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                && table_windows(u2, ch).dom().contains(w) && sharer_downgrades(u2, c) && table_windowed(u2, c)
                implies table_windows(u2, ch)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(window_kept_or_new(u, u2, d, ch, w) && va_range_2m_windows(sharer_target_range(u, c)).contains(w));
                if !table_windows(u, ch).dom().contains(w) && c != d && !(table_lock(u, ch) is WriteLocked) { assert(table_lock(u, ch).read_held_by(c)); }
            };
        }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// A sharer `c` other than the stepping cpu keeps `downgrader_fill_ok` when its counts and status stay and the table it
/// shares into keeps its lock, or stays read-held by `c`, and keeps at least its windows.
pub proof fn other_downgrader_fill_ok_kept(u: KernelU, u2: KernelU, c: CpuId)
    requires
        table_sharer(u, c), downgrader_fill_ok(u, c), sharer_counts_same(u, u2, c), table_status_same(u, u2, c),
        sharer_child(u, c) is Some ==> (table_lock(u2, sharer_child(u, c)->Some_0) == table_lock(u, sharer_child(u, c)->Some_0)
            || table_lock(u, sharer_child(u, c)->Some_0).read_held_by(c) && table_lock(u2, sharer_child(u, c)->Some_0).read_held_by(c))
            && table_windows(u, sharer_child(u, c)->Some_0).dom().subset_of(table_windows(u2, sharer_child(u, c)->Some_0).dom()),
    ensures downgrader_fill_ok(u2, c),
{
    if sharer_downgrades(u, c) {
        let ch = sharer_child(u, c)->Some_0;
        let rt = sharer_target_range(u, c);
        if pagetable_range_windows_exist(table_windows(u, ch), rt) {
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(rt).contains(w)] va_range_2m_windows(rt).contains(w) implies table_windows(u2, ch).dom().contains(w) by {};
        }
    }
}

/// A step that keeps every lock read keeps pagetable lock consistency while `d` keeps its status and shape.
pub proof fn table_views_same_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), table_status_same(u, u2, d), table_op(u, d) ==> table_op_shape(u2, d),
        table_sharer(u2, d) ==> downgrader_fill_ok(u2, d), forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] table_view(u2, p) == table_view(u, p),
    ensures pagetable_locks_consistent(u2),
{
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
        && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())) by {
        assert(table_view(u2, p) == table_view(u, p));
    };
    assert forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
        table_present(u2, p) && table_windows(u2, p).dom().contains(w) implies window_kept_or_new(u, u2, d, p, w) by {
        assert(table_view(u2, p) == table_view(u, p));
    };
    table_frame_implies_locks_consistent_kept(u, u2, d);
}

/// Process `p`, whose lock reads a step keeps, keeps its holders while its holder `d` keeps its status.
pub proof fn table_view_same_implies_held_by_ops_kept(u: KernelU, u2: KernelU, d: CpuId, p: RwLockProcessPtr)
    requires
        table_locks_held_by_ops_at(u, p), table_view(u2, p) == table_view(u, p), others_unchanged(u, u2, d), !table_killer(u, d),
        (table_op(u, d) || table_sharer(u, d)) && (table_proc(u, d) == p || sharer_child(u, d) == Some(p)) ==> table_status_same(u, u2, d),
    ensures table_locks_held_by_ops_at(u2, p),
{
    let lk = table_lock(u, p);
    if lk is WriteLocked && lk->WriteLocked_writer != d { assert(other_cpu_unchanged(u, u2, lk->WriteLocked_writer)); }
    assert forall|x: CpuId| #![trigger table_lock(u2, p).readers().contains(x)] table_lock(u2, p).readers().contains(x)
        implies reader_ok(u2, p, x) by {
        assert(table_lock(u, p).readers().contains(x));
        if x != d { assert(other_cpu_unchanged(u, u2, x)); }
    };
    assert forall|w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)] table_windows(u2, p).dom().contains(w) implies window_held_by_op(u2, p, w) by {
        assert(table_windows(u, p).dom().contains(w) && window_held_by_op(u, p, w));
        let x = table_windows(u, p)[w]->WriteLocked_writer;
        if table_windows(u, p)[w] is WriteLocked && x != d { assert(other_cpu_unchanged(u, u2, x)); }
    };
}

/// A table op on a process other than `p0`, whose lock reads a step keeps, keeps its holds and shape.
pub proof fn other_table_op_kept(u: KernelU, u2: KernelU, d: CpuId, c: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), c != d, table_op(u2, c), table_proc(u2, c) != p0,
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 && u.prc_mp.dom().contains(p) ==> table_view(u2, p) == table_view(u, p),
    ensures table_op(u, c), table_op_holds_locks(u, c), table_op_holds_locks(u2, c), table_op_shape(u2, c),
{
    assert(other_cpu_unchanged(u, u2, c));
    assert(table_op(u, c) && table_op_holds_locks(u, c));
    assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
}

/// An enter step of `d`, which becomes a table op on `p0` for range `r`, write-holding the table (`write`) or reading it, and
/// write-holding the free existing 2M windows of `r`, keeps pagetable lock consistency.
pub proof fn table_enter_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr, r: VaRange4k, write: bool)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), !table_killer(u, d), !table_op(u, d), !table_sharer(u, d),
        table_op(u2, d), table_proc(u2, d) == p0, table_op_writes(u2, d) == write, table_range(u2, d) == r, table_windowed(u2, d), table_op_shape(u2, d),
        cpu_refs_held(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 ==> table_view(u2, p) == table_view(u, p),
        table_present(u, p0), table_present(u2, p0),
        write ==> table_lock(u, p0) is Unlocked && table_lock(u2, p0) == (LockStateU::WriteLocked { writer: d }),
        !write ==> !(table_lock(u, p0) is WriteLocked) && table_lock(u2, p0) == table_lock(u, p0).with_reader(d),
        pagetable_range_windows_unlocked(table_windows(u, p0), r), table_windows_required(u2, d) ==> pagetable_range_windows_exist(table_windows(u, p0), r),
        table_windows(u2, p0) == pagetable_window_locks_after_locking_range(table_windows(u, p0), r, d),
    ensures pagetable_locks_consistent(u2),
{
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p0 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            assert(table_locks_held_by_ops_at(u, p0));
            assert forall|x: CpuId| #![trigger table_lock(u2, p0).readers().contains(x)] table_lock(u2, p0).readers().contains(x)
                implies reader_ok(u2, p0, x) by {
                if x != d {
                    assert(table_lock(u, p0).readers().contains(x));
                    assert(other_cpu_unchanged(u, u2, x));
                }
            };
            assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies window_held_by_op(u2, p0, w) by {
                assert(table_windows(u, p0).dom().contains(w));
                if !va_range_2m_windows(r).contains(w) {
                    assert(window_held_by_op(u, p0, w));
                    if table_windows(u, p0)[w] is WriteLocked { assert(other_cpu_unchanged(u, u2, table_windows(u, p0)[w]->WriteLocked_writer)); }
                }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        if c == d {
            if table_windows_required(u2, d) {
                assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, d)).contains(w)] va_range_2m_windows(table_range(u2, d)).contains(w)
                    implies table_windows(u2, p0).dom().contains(w) by { assert(va_range_2m_windows(r).contains(w)); };
            }
        } else if table_proc(u2, c) != p0 {
            other_table_op_kept(u, u2, d, c, p0);
        } else {
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_holds_locks(u, c));
            if !table_op_writes(u, c) { assert(table_lock(u, p0).readers().contains(c)); }
            let rc = table_range(u, c);
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p0).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if va_range_2m_windows(r).contains(w) { assert(table_windows(u, p0)[w] is Unlocked); }
            };
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows_required(u2, c) implies table_windows(u2, p0).dom().contains(w) by { assert(va_range_2m_windows(rc).contains(w)); };
        }
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c) && sharer_holds_tables(u, c));
        let p = table_proc(u, c);
        let rc = table_range(u, c);
        if p != p0 { assert(table_view(u2, p) == table_view(u, p)); }
        else {
            assert(table_lock(u, p0).readers().contains(c));
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p0).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if va_range_2m_windows(r).contains(w) { assert(table_windows(u, p0)[w] is Unlocked); }
            };
        }
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            if ch != p0 { assert(table_view(u2, ch) == table_view(u, ch)); }
            else {
                assert(table_lock(u, p0).readers().contains(c));
                assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                    && table_windows(u2, p0).dom().contains(w) && sharer_downgrades(u2, c) && table_windowed(u2, c)
                    implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: c }) by {
                    assert(va_range_2m_windows(rt).contains(w));
                    if va_range_2m_windows(r).contains(w) { assert(table_windows(u, p0)[w] is Unlocked); }
                };
            }
        }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// The downgrade step of table op `d` in `p0`, all of whose range windows exist, which turns its write hold into a read hold,
/// keeps pagetable lock consistency.
pub proof fn table_downgrade_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), !table_killer(u, d), table_op(u, d), table_op_writes(u, d), table_proc(u, d) == p0,
        table_op(u2, d), !table_op_writes(u2, d), table_proc(u2, d) == p0, table_range(u2, d) == table_range(u, d), table_windowed(u2, d) == table_windowed(u, d),
        table_op_shape(u2, d), cpu_refs_held(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 ==> table_view(u2, p) == table_view(u, p),
        table_present(u2, p0), table_windows(u2, p0) == table_windows(u, p0), table_lock(u2, p0) == table_lock(u, p0).with_reader(d),
        pagetable_range_windows_exist(table_windows(u, p0), table_range(u, d)),
    ensures pagetable_locks_consistent(u2),
{
    assert(table_op_holds_locks(u, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p0 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            assert(table_locks_held_by_ops_at(u, p0));
            assert forall|x: CpuId| #![trigger table_lock(u2, p0).readers().contains(x)] table_lock(u2, p0).readers().contains(x)
                implies reader_ok(u2, p0, x) by {};
            assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies window_held_by_op(u2, p0, w) by {
                assert(window_held_by_op(u, p0, w));
                let x = table_windows(u, p0)[w]->WriteLocked_writer;
                if table_windows(u, p0)[w] is WriteLocked && x != d { assert(other_cpu_unchanged(u, u2, x)); }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        if c == d {
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, d)).contains(w)] va_range_2m_windows(table_range(u2, d)).contains(w)
                implies table_windows(u2, p0).dom().contains(w) by { assert(va_range_2m_windows(table_range(u, d)).contains(w)); };
        } else if table_proc(u2, c) != p0 {
            other_table_op_kept(u, u2, d, c, p0);
        } else {
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_holds_locks(u, c));
        }
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c) && sharer_holds_tables(u, c));
        assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
        if sharer_child(u, c) is Some { assert(table_view(u2, sharer_child(u, c)->Some_0) == table_view(u, sharer_child(u, c)->Some_0)); }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// The exit step of table op `d` from `p0`, which reads it, drops its read hold and the windows of its range there, and keeps
/// pagetable lock consistency.
pub proof fn table_exit_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), !table_killer(u, d), table_op(u, d), !table_op_writes(u, d), table_proc(u, d) == p0, !table_op(u2, d),
        !table_sharer(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 ==> table_view(u2, p) == table_view(u, p),
        table_present(u2, p0), table_lock(u2, p0) == table_lock(u, p0).without_reader(d),
        table_windows(u2, p0) == pagetable_window_locks_after_unlocking_range(table_windows(u, p0), table_range(u, d)),
    ensures pagetable_locks_consistent(u2),
{
    assert(table_op_holds_locks(u, d));
    let rs = table_lock(u, p0).readers();
    let rd = table_range(u, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p0 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            assert(table_locks_held_by_ops_at(u, p0));
            assert forall|x: CpuId| #![trigger table_lock(u2, p0).readers().contains(x)] table_lock(u2, p0).readers().contains(x)
                implies reader_ok(u2, p0, x) by {
                assert(rs.contains(x) && x != d);
                assert(table_lock(u, p0).readers().contains(x));
                assert(other_cpu_unchanged(u, u2, x));
            };
            assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies window_held_by_op(u2, p0, w) by {
                assert(table_windows(u, p0).dom().contains(w));
                if !va_range_2m_windows(rd).contains(w) {
                    assert(window_held_by_op(u, p0, w));
                    if table_windows(u, p0)[w] is WriteLocked { assert(other_cpu_unchanged(u, u2, table_windows(u, p0)[w]->WriteLocked_writer)); }
                }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        if table_proc(u2, c) != p0 {
            other_table_op_kept(u, u2, d, c, p0);
        } else {
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_holds_locks(u, c));
            assert(rs.contains(c) && rs.remove(d).contains(c));
            assert(!rs.remove(d).is_empty());
            let rc = table_range(u, c);
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p0).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if va_range_2m_windows(rd).contains(w) && table_windowed(u, d) { assert(table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d })); }
            };
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows_required(u2, c) implies table_windows(u2, p0).dom().contains(w) by { assert(va_range_2m_windows(rc).contains(w)); };
        }
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c) && sharer_holds_tables(u, c));
        let p = table_proc(u, c);
        let rc = table_range(u, c);
        if p != p0 { assert(table_view(u2, p) == table_view(u, p)); }
        else {
            assert(rs.contains(c) && rs.remove(d).contains(c));
            assert(!rs.remove(d).is_empty());
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p0).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if va_range_2m_windows(rd).contains(w) && table_windowed(u, d) { assert(table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d })); }
            };
        }
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            if ch != p0 { assert(table_view(u2, ch) == table_view(u, ch)); }
            else {
                assert(rs.contains(c) && rs.remove(d).contains(c));
                assert(!rs.remove(d).is_empty());
                assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                    && table_windows(u2, p0).dom().contains(w) && sharer_downgrades(u2, c) && table_windowed(u2, c)
                    implies table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: c }) by {
                    assert(va_range_2m_windows(rt).contains(w));
                    if va_range_2m_windows(rd).contains(w) && table_windowed(u, d) { assert(table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d })); }
                };
            }
        }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// A traced step changes no thread but the running thread of `d`, keeping its process and state, no container's root
/// process, and not the user-VA bound.
proof fn traced_step_implies_holder_refs_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures holder_refs_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_arr[d as int];
    if index_valid(NUM_CPUS, d) && ud.current_thrd is Some && u.thrd_mp.dom().contains(ud.current_thrd->Some_0) {
        assert(u.thrd_mp[ud.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: d }));
    }
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Unmap4kEnter { range } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger table_sharer(u, x)] x != d && table_sharer(u, x) && sharer_into_child_container(u, x)
        implies u2.ctn_mp.dom().contains(sharer_child_container(u, x)) == u.ctn_mp.dom().contains(sharer_child_container(u, x))
            && (u.ctn_mp.dom().contains(sharer_child_container(u, x))
                ==> u2.ctn_mp[sharer_child_container(u, x)].root_prc == u.ctn_mp[sharer_child_container(u, x)].root_prc) by {
        let cc = sharer_child_container(u, x);
        if l is Unmap4kRefund && u.ctn_mp.dom().contains(cc) && u2.ctn_mp[cc] != u.ctn_mp[cc] {
            assert(u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]).contains(cc));
        }
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `ContainerLock`.
proof fn container_lock_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is ContainerLock,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    held_label_step_implies_thread_idle(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(container_lock_step_pre); reveal(container_lock_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `ContainerRelease`.
proof fn container_release_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is ContainerRelease,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    held_label_step_implies_thread_idle(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(container_release_step_pre); reveal(container_release_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `NewEndpointEnter`.
proof fn new_endpoint_enter_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is NewEndpointEnter,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `NewEndpointFinish`.
proof fn new_endpoint_finish_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is NewEndpointFinish,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `AllocQuota4k`.
proof fn alloc_quota_4k_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is AllocQuota4k,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    held_label_step_implies_thread_idle(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Mmap4kHold`.
proof fn mmap_4k_hold_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Mmap4kHold,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Mmap4kRelease`.
proof fn mmap_4k_release_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Mmap4kRelease,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_release_step_pre); reveal(mmap_release_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Mmap4kLeaf`.
proof fn mmap_4k_leaf_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Mmap4kLeaf,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step);
    assert(table_op(u, d));
    assert(table_op_shape(u, d));
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kLeaf`.
proof fn unmap_4k_leaf_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kLeaf,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step);
    assert(table_op(u, d));
    assert(table_op_shape(u, d));
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kTlbFlush`.
proof fn unmap_4k_tlb_flush_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kTlbFlush,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kTlbVaFlush`.
proof fn unmap_4k_tlb_va_flush_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kTlbVaFlush,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kFlushed`.
proof fn unmap_4k_flushed_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kFlushed,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kRefund`.
proof fn unmap_4k_refund_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kRefund,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Mmap4kEnter`.
proof fn mmap_4k_enter_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Mmap4kEnter,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    let pd = cur_thread(u, d).owning_prc;
    let range = l->Mmap4kEnter_range;
    let phase = l->Mmap4kEnter_phase;
    reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step);
    table_enter_implies_locks_consistent_kept(u, u2, d, pd, range, phase is Fill);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kEnter`.
proof fn unmap_4k_enter_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kEnter,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    let pd = cur_thread(u, d).owning_prc;
    let range = l->Unmap4kEnter_range;
    reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step);
    table_enter_implies_locks_consistent_kept(u, u2, d, pd, range, false);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Mmap4kDowngrade`.
proof fn mmap_4k_downgrade_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Mmap4kDowngrade,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    let pd = cur_thread(u, d).owning_prc;
    reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step);
    assert(table_op(u, d));
    assert(table_op_shape(u, d));
    table_downgrade_implies_locks_consistent_kept(u, u2, d, pd);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Mmap4kExit`.
proof fn mmap_4k_exit_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Mmap4kExit,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    let pd = cur_thread(u, d).owning_prc;
    reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); table_exit_implies_locks_consistent_kept(u, u2, d, pd);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Unmap4kExit`.
proof fn unmap_4k_exit_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Unmap4kExit,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    let pd = cur_thread(u, d).owning_prc;
    reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); table_exit_implies_locks_consistent_kept(u, u2, d, pd);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// `traced_step_implies_pagetable_locks_consistent_kept` for the label `Map4kDirectory`.
proof fn map_4k_directory_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), others_unchanged(u, u2, d), l is Map4kDirectory,
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    reveal(kernel_u_cpu_ownership_wf);
    let pd = cur_thread(u, d).owning_prc;
    reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step);
    assert(table_op(u, d));
    assert(table_op_shape(u, d));
    assert(table_op_holds_locks(u, d));
    let old_w = table_windows(u, pd);
    let new_w = table_windows(u2, pd);
    if cur_thread(u2, d).syscall_progress->Some_0->Mmap4k_directory is L3 {
        if !table_filling(u, d) { assert(false); }
        assert(!new_w.dom().subset_of(old_w.dom()));
        let w0 = choose|w0: WindowVa| new_w.dom().contains(w0) && !old_w.dom().contains(w0);
        assert(new_w == pagetable_window_locks_after_new_l2_page(old_w, spec_v2l4index(w0.va), spec_v2l3index(w0.va), table_range(u, d), d));
    }
    assert(old_w.dom().subset_of(new_w.dom()));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
        && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())) by {};
    assert forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
        table_present(u2, p) && table_windows(u2, p).dom().contains(w) implies window_kept_or_new(u, u2, d, p, w) by {};
    table_frame_implies_locks_consistent_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)]
        table_present(u, p) implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
}

/// Every traced step keeps pagetable lock consistency, one label at a time.
pub proof fn traced_step_implies_pagetable_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), traced_label(l), labeled_step(l, u, u2, d), pagetable_locks_consistent(u),
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_windows(u2, p)]
            table_present(u, p) ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    reveal(kernel_u_cpu_ownership_wf);
    traced_step_implies_holder_refs_kept(u, u2, l, d);
    assert forall|x: CpuId| #![trigger other_cpu_unchanged(u, u2, x)] x != d implies other_cpu_unchanged(u, u2, x) by {
        if index_valid(NUM_CPUS, x) {
            traced_other_step_implies_cpu_slice_unchanged(u, u2, l, d, x);
            cpu_and_refs_kept_implies_other_cpu_unchanged(u, u2, d, x);
        }
    };
    if l is ContainerLock { container_lock_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is ContainerRelease { container_release_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is NewEndpointEnter { new_endpoint_enter_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is NewEndpointFinish { new_endpoint_finish_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is AllocQuota4k { alloc_quota_4k_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Mmap4kHold { mmap_4k_hold_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Mmap4kRelease { mmap_4k_release_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Mmap4kLeaf { mmap_4k_leaf_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kLeaf { unmap_4k_leaf_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kTlbFlush { unmap_4k_tlb_flush_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kTlbVaFlush { unmap_4k_tlb_va_flush_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kFlushed { unmap_4k_flushed_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kRefund { unmap_4k_refund_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Mmap4kEnter { mmap_4k_enter_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kEnter { unmap_4k_enter_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Mmap4kDowngrade { mmap_4k_downgrade_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Mmap4kExit { mmap_4k_exit_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else if l is Unmap4kExit { unmap_4k_exit_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
    else { map_4k_directory_step_implies_pagetable_locks_consistent_kept(u, u2, l, d); }
}
/// Every cpu other than `d` that is write-locked before or after keeps its cpu entry and running thread.
pub open spec fn others_slices_same(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        && (u.cpu_arr[x as int].lock_state is WriteLocked || u2.cpu_arr[x as int].lock_state is WriteLocked)
        ==> u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x))
}

/// A step that changes no mapping keeps the VA progress of every cpu inside but `d`, and of `d` when given.
pub proof fn table_mappings_same_implies_vas_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_op(u2, d) ==> table_op_vas(u2, d), table_sharer(u2, d) ==> sharer_vas(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] table_maps(u2, p) == table_maps(u, p),
    ensures table_ops_vas(u2),
{
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_sharer(u, c));
            assert(sharer_vas(u, c) && table_progress(u2, c) == table_progress(u, c) && table_proc(u2, c) == table_proc(u, c));
            assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c)));
            let r = table_range(u, c);
            assert forall|k: int| #![trigger r.view()[k]] sharer_shared(u2, c) <= k < r.len && !(table_progress(u2, c) is IpcPages)
                implies table_mapping(u2, c).dom().contains(r.view()[k]) by {
                assert(table_mapping(u, c).dom().contains(r.view()[k]));
            };
            if sharer_child(u, c) is Some {
                let ch = sharer_child(u, c)->Some_0;
                let rt = sharer_target_range(u, c);
                assert(table_maps(u2, ch) == table_maps(u, ch));
                assert forall|k: int| #![trigger rt.view()[k]] sharer_shared(u2, c) <= k < r.len && !(table_progress(u2, c) is IpcPages)
                    implies !u2.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                    assert(!u.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]));
                };
            }
            assert(sharer_vas(u2, c));
        } else { assert(sharer_vas(u2, d)); }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c));
            assert(table_op_vas(u, c));
            assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c)));
        }
    };
}

/// The next page index of `c`: mapped pages inside `mmap_4k`, cleared pages inside `unmap_4k`.
pub open spec fn table_index(u: KernelU, c: CpuId) -> usize {
    if table_progress(u, c) is Mmap4k { table_progress(u, c)->Mmap4k_mapped } else { table_progress(u, c)->Unmap4k_unmapped }
}

/// The 4K page at `va`, inside the 2M window at `va2m` of the same pagetable, lies in that window.
pub proof fn page_in_2m_window_implies_window_of(va2m: VAddr, l1i: L1Index)
    requires spec_va_2m_valid(va2m), pei_valid(l1i),
    ensures window_of(spec_index2va((spec_v2l4index(va2m), spec_v2l3index(va2m), spec_v2l2index(va2m), l1i))) == (WindowVa { va: va2m }),
{
    let idx = (spec_v2l4index(va2m), spec_v2l3index(va2m), spec_v2l2index(va2m), l1i);
    spec_va_2m_valid_index_roundtrip(va2m);
    spec_va_4k_index_roundtrip_at(spec_index2va(idx), idx.0, idx.1, idx.2, l1i);
}

/// The 2M window of page `k` of a 2M range is among the 2M windows of its 4K pages.
pub proof fn range_2m_page_implies_covering_window(r: VaRange2m, k: int)
    requires r.wf(), 0 <= k < r.len, r.covering_4k_range().wf(),
    ensures va_range_2m_windows(r.covering_4k_range()).contains(WindowVa { va: r.view()[k] }),
{
    let c = r.covering_4k_range();
    let j = k * 512;
    assert(r.len * 512 <= usize::MAX) by (nonlinear_arith) requires r.len <= usize::MAX / 0x200000;
    assert(0 <= j < c.len) by (nonlinear_arith) requires 0 <= k < r.len, c.len == r.len * 512, j == k * 512;
    va_range_2m_windows_contains_window_of_first_n_pages(c, c.len as int);
    r.wf_implies_view_index_is_start_plus_offset();
    c.wf_implies_view_index_is_start_plus_offset();
    assert(r.view()[k] == spec_va_add_range_2m(r.start, k as usize));
    assert(c.view()[j] == spec_va_add_range_4k(c.start, j as usize));
    assert(c.view()[j] == r.view()[k]);
    spec_va_2m_valid_index_roundtrip(r.view()[k]);
}

/// The sharers' part of `table_leaf_implies_vas_kept`: no sharer from or into the table of `d` has the VA of the leaf in a
/// range it still shares, since both hold its 2M window.
proof fn table_leaf_implies_sharers_vas_kept(u: KernelU, u2: KernelU, d: CpuId, map: bool)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_op(u, d), !table_filling(u, d),
        table_progress(u, d) is Mmap4k || table_progress(u, d) is Unmap4k, table_index(u, d) < table_range(u, d).len, map == table_progress(u, d) is Mmap4k,
        map ==> !table_mapping(u, d).dom().contains(table_range(u, d).view()[table_index(u, d) as int]),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != table_proc(u, d) ==> table_maps(u2, p) == table_maps(u, p),
        u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_2m == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_2m,
        u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_1g == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_1g,
        u2.prc_mp[table_proc(u, d)].it == u.prc_mp[table_proc(u, d)].it,
        map ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom()
            == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom().insert(table_range(u, d).view()[table_index(u, d) as int]),
        !map ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom()
            == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom().remove(table_range(u, d).view()[table_index(u, d) as int]),
        forall|va: VAddr| #![trigger u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va]] va != table_range(u, d).view()[table_index(u, d) as int]
            ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va] == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va],
        table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
    ensures forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) ==> sharer_vas(u2, c),
{
    assert(table_op_holds_locks(u, d) && table_op_shape(u, d));
    let p0 = table_proc(u, d);
    let rd = table_range(u, d);
    let v = rd.view()[table_index(u, d) as int];
    va_range_2m_windows_contains_window_of_first_n_pages(rd, rd.len as int);
    assert(va_range_2m_windows(rd).contains(window_of(v)));
    assert(table_lock(u, p0).read_held_by(d));
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c));
        assert(sharer_vas(u, c) && sharer_holds_tables(u, c));
        let p = table_proc(u, c);
        let rc = table_range(u, c);
        if p != p0 { assert(table_maps(u2, p) == table_maps(u, p)); }
        else if !map {
            va_range_2m_windows_contains_window_of_first_n_pages(rc, rc.len as int);
            assert forall|k: int| #![trigger rc.view()[k]] 0 <= k < rc.len && table_windowed(u, c) implies rc.view()[k] != v by {
                if rc.view()[k] == v {
                    assert(va_range_2m_windows(rc).contains(window_of(v)));
                    assert(table_windows(u, p0).dom().contains(window_of(v)));
                    assert(table_windows(u, p0)[window_of(v)] == (LockStateU::WriteLocked { writer: d }));
                }
            };
        }
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            if ch != p0 { assert(table_maps(u2, ch) == table_maps(u, ch)); }
            else if map && !(table_progress(u, c) is IpcPages) {
                assert(table_lock(u, p0).read_held_by(c));
                assert(sharer_downgrades(u, c) && table_windowed(u, c));
                va_range_2m_windows_contains_window_of_first_n_pages(rt, rt.len as int);
                assert forall|k: int| #![trigger rt.view()[k]] 0 <= k < rt.len implies rt.view()[k] != v by {
                    if rt.view()[k] == v {
                        assert(va_range_2m_windows(rt).contains(window_of(v)));
                        assert(table_windows(u, p0).dom().contains(window_of(v)));
                        assert(table_windows(u, p0)[window_of(v)] == (LockStateU::WriteLocked { writer: d }));
                    }
                };
            }
        }
    };
}

/// The table ops' part of `table_leaf_implies_vas_kept`: no other table op on the table of `d` has the VA of the leaf in a
/// range it maps or clears, since both hold its 2M window.
proof fn table_leaf_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, d: CpuId, map: bool)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_op(u, d), !table_filling(u, d),
        table_progress(u, d) is Mmap4k || table_progress(u, d) is Unmap4k, table_index(u, d) < table_range(u, d).len, map == table_progress(u, d) is Mmap4k,
        map ==> !table_mapping(u, d).dom().contains(table_range(u, d).view()[table_index(u, d) as int]),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != table_proc(u, d) ==> table_maps(u2, p) == table_maps(u, p),
        u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_2m == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_2m,
        u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_1g == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_1g,
        u2.prc_mp[table_proc(u, d)].it == u.prc_mp[table_proc(u, d)].it,
        map ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom()
            == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom().insert(table_range(u, d).view()[table_index(u, d) as int]),
        !map ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom()
            == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom().remove(table_range(u, d).view()[table_index(u, d) as int]),
        forall|va: VAddr| #![trigger u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va]] va != table_range(u, d).view()[table_index(u, d) as int]
            ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va] == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va],
        table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
    ensures forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) ==> table_op_vas(u2, c),
{
    assert(table_op_holds_locks(u, d) && table_op_shape(u, d));
    let p0 = table_proc(u, d);
    let rd = table_range(u, d);
    let v = rd.view()[table_index(u, d) as int];
    va_range_2m_windows_contains_window_of_first_n_pages(rd, rd.len as int);
    assert(va_range_2m_windows(rd).contains(window_of(v)));
    assert(table_lock(u, p0).read_held_by(d));
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c));
            assert(table_op_vas(u, c));
            assert(table_op_holds_locks(u, c));
            assert(table_op_shape(u, c));
            if table_proc(u, c) != p0 { assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c))); }
            else {
                assert(table_lock(u, p0).read_held_by(c));
                let rc = table_range(u, c);
                let prog = table_progress(u, c);
                va_range_2m_windows_contains_window_of_first_n_pages(rc, rc.len as int);
                assert forall|k: int| #![trigger rc.view()[k]] 0 <= k < rc.len implies rc.view()[k] != v by {
                    if rc.view()[k] == v {
                        assert(va_range_2m_windows(rc).contains(window_of(v)));
                        assert(table_windows(u, p0).dom().contains(window_of(v)));
                        assert(table_windows(u, p0)[window_of(v)] == (LockStateU::WriteLocked { writer: d }));
                    }
                };
                if prog is Mmap2m && map {
                    let r2 = prog->Mmap2m_range;
                    assert forall|k: int| #![trigger r2.view()[k]] prog->Mmap2m_mapped <= k < r2.len
                        implies mmap_2m_page_unmapped(u2.prc_mp[p0].pt->Some_0, r2.view()[k]) by {
                        let va2m = r2.view()[k];
                        let idx = spec_va2index(va2m);
                        assert(mmap_2m_page_unmapped(u.prc_mp[p0].pt->Some_0, va2m));
                        range_2m_page_implies_covering_window(r2, k);
                        assert forall|l1i: L1Index| #![trigger u2.prc_mp[p0].pt->Some_0.mapping_4k.dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i)))]
                            pei_valid(l1i) implies !u2.prc_mp[p0].pt->Some_0.mapping_4k.dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i))) by {
                            if spec_index2va((idx.0, idx.1, idx.2, l1i)) == v {
                                page_in_2m_window_implies_window_of(va2m, l1i);
                                assert(table_windows(u, p0)[window_of(v)] == (LockStateU::WriteLocked { writer: c }));
                            }
                        };
                    };
                }
            }
        }
    };
}

/// A leaf step of `d`, mapping (`map`) or clearing the next VA of its range, keeps the VA progress of every other cpu
/// inside: another cpu reading the same table never has that VA in a range it maps, clears, or shares into, since both hold
/// its 2M window, and no cpu writes a table `d` reads.
proof fn table_leaf_implies_vas_kept(u: KernelU, u2: KernelU, d: CpuId, map: bool)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_op(u, d), !table_filling(u, d),
        table_progress(u, d) is Mmap4k || table_progress(u, d) is Unmap4k, table_index(u, d) < table_range(u, d).len, map == table_progress(u, d) is Mmap4k,
        map ==> !table_mapping(u, d).dom().contains(table_range(u, d).view()[table_index(u, d) as int]),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != table_proc(u, d) ==> table_maps(u2, p) == table_maps(u, p),
        u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_2m == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_2m,
        u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_1g == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_1g,
        u2.prc_mp[table_proc(u, d)].it == u.prc_mp[table_proc(u, d)].it,
        map ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom()
            == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom().insert(table_range(u, d).view()[table_index(u, d) as int]),
        !map ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom()
            == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k.dom().remove(table_range(u, d).view()[table_index(u, d) as int]),
        forall|va: VAddr| #![trigger u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va]] va != table_range(u, d).view()[table_index(u, d) as int]
            ==> u2.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va] == u.prc_mp[table_proc(u, d)].pt->Some_0.mapping_4k[va],
        table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
    ensures table_ops_vas(u2),
{
    table_leaf_implies_sharers_vas_kept(u, u2, d, map);
    table_leaf_implies_table_ops_vas_kept(u, u2, d, map);
}

/// A reading table op `c` on `p` keeps its VA progress across a step that keeps `c`'s entry and running thread and changes,
/// of `p`'s mappings, only the 4K entry at `v`, a page outside `c`'s range when `c` holds windows; when the step maps `v`,
/// the window of `v` exists and `c` does not hold it.
pub proof fn table_op_vas_kept_off_page(u: KernelU, u2: KernelU, c: CpuId, p: RwLockProcessPtr, v: VAddr, map: bool)
    requires
        table_op(u, c), table_op_vas(u, c), table_op_holds_locks(u, c), table_op_shape(u, c), table_proc(u, c) == p, !table_op_writes(u, c),
        table_op(u2, c), table_progress(u2, c) == table_progress(u, c), table_proc(u2, c) == p,
        forall|k: int| #![trigger table_range(u, c).view()[k]] 0 <= k < table_range(u, c).len && table_windowed(u, c) ==> table_range(u, c).view()[k] != v,
        u2.prc_mp[p].pt->Some_0.mapping_2m == u.prc_mp[p].pt->Some_0.mapping_2m,
        u2.prc_mp[p].pt->Some_0.mapping_1g == u.prc_mp[p].pt->Some_0.mapping_1g,
        u2.prc_mp[p].it == u.prc_mp[p].it,
        map ==> u2.prc_mp[p].pt->Some_0.mapping_4k.dom() == u.prc_mp[p].pt->Some_0.mapping_4k.dom().insert(v),
        !map ==> u2.prc_mp[p].pt->Some_0.mapping_4k.dom() == u.prc_mp[p].pt->Some_0.mapping_4k.dom().remove(v),
        forall|va: VAddr| #![trigger u2.prc_mp[p].pt->Some_0.mapping_4k[va]] va != v
            ==> u2.prc_mp[p].pt->Some_0.mapping_4k[va] == u.prc_mp[p].pt->Some_0.mapping_4k[va],
        map ==> table_windows(u, p).dom().contains(window_of(v)) && table_windows(u, p)[window_of(v)] != (LockStateU::WriteLocked { writer: c }),
    ensures table_op_vas(u2, c),
{
    let prog = table_progress(u, c);
    let m1 = u.prc_mp[p].pt->Some_0.mapping_4k;
    let m2 = u2.prc_mp[p].pt->Some_0.mapping_4k;
    assert(table_mapping(u, c) == m1 && table_mapping(u2, c) == m2);
    if prog is Mmap4k {
        let r = prog->Mmap4k_range;
        assert forall|k: int| #![trigger r.view()[k]] prog->Mmap4k_mapped <= k < r.len implies !m2.dom().contains(r.view()[k]) by { assert(!m1.dom().contains(r.view()[k])); };
    } else if prog is Unmap4k {
        let r = prog->Unmap4k_range;
        assert forall|k: int| #![trigger r.view()[k]] prog->Unmap4k_unmapped <= k < r.len implies m2.dom().contains(r.view()[k]) && !m2[r.view()[k]].is_io by {
            assert(m1.dom().contains(r.view()[k]) && r.view()[k] != v);
        };
    } else if prog is UnmapCaller4k {
        let r = prog->UnmapCaller4k_range;
        assert forall|k: int| #![trigger r.view()[k]] prog->UnmapCaller4k_unmapped <= k < r.len implies m2.dom().contains(r.view()[k]) && !m2[r.view()[k]].is_io by {
            assert(m1.dom().contains(r.view()[k]) && r.view()[k] != v);
        };
    } else if prog is IommuMap4k {
        let r = prog->IommuMap4k_va_range;
        assert forall|k: int| #![trigger r.view()[k]] prog->IommuMap4k_mapped <= k < r.len implies m2.dom().contains(r.view()[k]) && !m2[r.view()[k]].is_io by {
            assert(m1.dom().contains(r.view()[k]) && r.view()[k] != v);
        };
    } else if prog is Mmap2m {
        let r2 = prog->Mmap2m_range;
        assert forall|k: int| #![trigger r2.view()[k]] prog->Mmap2m_mapped <= k < r2.len
            implies mmap_2m_page_unmapped(u2.prc_mp[p].pt->Some_0, r2.view()[k]) by {
            let va2m = r2.view()[k];
            let idx = spec_va2index(va2m);
            assert(mmap_2m_page_unmapped(u.prc_mp[p].pt->Some_0, va2m));
            if map {
                range_2m_page_implies_covering_window(r2, k);
                assert forall|l1i: L1Index| #![trigger m2.dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i)))]
                    pei_valid(l1i) implies !m2.dom().contains(spec_index2va((idx.0, idx.1, idx.2, l1i))) by {
                    if spec_index2va((idx.0, idx.1, idx.2, l1i)) == v {
                        page_in_2m_window_implies_window_of(va2m, l1i);
                        assert(table_windows(u, p)[window_of(v)] == (LockStateU::WriteLocked { writer: c }));
                    }
                };
            }
        };
    } else if prog is Unmap2m {
    } else {
        assert(!(prog is Mmap1g) && !(prog is Unmap1g));
    }
}

/// `traced_step_implies_table_ops_vas_kept` for the label `ContainerLock`, which changes no mapping.
proof fn container_lock_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is ContainerLock,
    ensures table_ops_vas(u2),
{
    held_label_step_implies_thread_idle(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(container_lock_step_pre); reveal(container_lock_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `ContainerRelease`, which changes no mapping.
proof fn container_release_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is ContainerRelease,
    ensures table_ops_vas(u2),
{
    held_label_step_implies_thread_idle(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(container_release_step_pre); reveal(container_release_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `NewEndpointEnter`, which changes no mapping.
proof fn new_endpoint_enter_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is NewEndpointEnter,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `NewEndpointFinish`, which changes no mapping.
proof fn new_endpoint_finish_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is NewEndpointFinish,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `AllocQuota4k`, which changes no mapping.
proof fn alloc_quota_4k_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is AllocQuota4k,
    ensures table_ops_vas(u2),
{
    held_label_step_implies_thread_idle(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Mmap4kHold`, which changes no mapping.
proof fn mmap_4k_hold_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Mmap4kHold,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Mmap4kRelease`, which changes no mapping.
proof fn mmap_4k_release_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Mmap4kRelease,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_release_step_pre); reveal(mmap_release_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Mmap4kEnter`, which changes no mapping.
proof fn mmap_4k_enter_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Mmap4kEnter,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kEnter`, which changes no mapping.
proof fn unmap_4k_enter_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kEnter,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Map4kDirectory`, which changes no mapping.
proof fn map_4k_directory_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Map4kDirectory,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Mmap4kDowngrade`, which changes no mapping.
proof fn mmap_4k_downgrade_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Mmap4kDowngrade,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Mmap4kExit`, which changes no mapping.
proof fn mmap_4k_exit_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Mmap4kExit,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kTlbFlush`, which changes no mapping.
proof fn unmap_4k_tlb_flush_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kTlbFlush,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kTlbVaFlush`, which changes no mapping.
proof fn unmap_4k_tlb_va_flush_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kTlbVaFlush,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kFlushed`, which changes no mapping.
proof fn unmap_4k_flushed_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kFlushed,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kRefund`, which changes no mapping.
proof fn unmap_4k_refund_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kRefund,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kExit`, which changes no mapping.
proof fn unmap_4k_exit_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kExit,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step);
    table_mappings_same_implies_vas_kept(u, u2, d);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Mmap4kLeaf`.
proof fn mmap_4k_leaf_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Mmap4kLeaf,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step);
    let rd = table_range(u, d);
    let m = table_index(u, d) as int;
    assert forall|k: int| #![trigger rd.view()[k]] m + 1 <= k < rd.len implies !table_mapping(u2, d).dom().contains(rd.view()[k]) by { assert(rd.view()[k] != rd.view()[m]); };
    table_leaf_implies_vas_kept(u, u2, d, true);
}

/// `traced_step_implies_table_ops_vas_kept` for the label `Unmap4kLeaf`.
proof fn unmap_4k_leaf_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d),
        others_unchanged(u, u2, d), table_op(u, d) ==> table_op_vas(u, d) && table_op_shape(u, d), l is Unmap4kLeaf,
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step);
    let rd = table_range(u, d);
    let m = table_index(u, d) as int;
    assert forall|k: int| #![trigger rd.view()[k]] m + 1 <= k < rd.len
        implies table_mapping(u2, d).dom().contains(rd.view()[k]) && !table_mapping(u2, d)[rd.view()[k]].is_io by { assert(rd.view()[k] != rd.view()[m]); };
    table_leaf_implies_vas_kept(u, u2, d, false);
}

/// Every traced step keeps the VA progress of every cpu inside, one label at a time.
pub proof fn traced_step_implies_table_ops_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), traced_label(l), labeled_step(l, u, u2, d), pagetable_locks_consistent(u), table_ops_vas(u),
    ensures table_ops_vas(u2),
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    reveal(kernel_u_cpu_ownership_wf);
    traced_step_implies_holder_refs_kept(u, u2, l, d);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        traced_other_step_implies_cpu_slice_unchanged(u, u2, l, d, x);
    };
    assert forall|x: CpuId| #![trigger other_cpu_unchanged(u, u2, x)] x != d implies other_cpu_unchanged(u, u2, x) by {
        if index_valid(NUM_CPUS, x) { cpu_and_refs_kept_implies_other_cpu_unchanged(u, u2, d, x); }
    };
    if table_op(u, d) { assert(table_op_vas(u, d) && table_op_shape(u, d)); }
    if l is ContainerLock { container_lock_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is ContainerRelease { container_release_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is NewEndpointEnter { new_endpoint_enter_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is NewEndpointFinish { new_endpoint_finish_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is AllocQuota4k { alloc_quota_4k_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Mmap4kHold { mmap_4k_hold_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Mmap4kRelease { mmap_4k_release_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Mmap4kEnter { mmap_4k_enter_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Unmap4kEnter { unmap_4k_enter_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Map4kDirectory { map_4k_directory_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Mmap4kDowngrade { mmap_4k_downgrade_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Mmap4kExit { mmap_4k_exit_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Unmap4kTlbFlush { unmap_4k_tlb_flush_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Unmap4kTlbVaFlush { unmap_4k_tlb_va_flush_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Unmap4kFlushed { unmap_4k_flushed_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Unmap4kRefund { unmap_4k_refund_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Unmap4kExit { unmap_4k_exit_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else if l is Mmap4kLeaf { mmap_4k_leaf_step_implies_table_ops_vas_kept(u, u2, l, d); }
    else { unmap_4k_leaf_step_implies_table_ops_vas_kept(u, u2, l, d); }
}

/// Pagetable lock consistency and VA progress at `i` hold at every later index of a traced behaviour.
pub proof fn traced_behavior_implies_table_invariants_kept(b: Execution<Snap>, i: nat, k: nat)
    requires traced_behavior(b), i <= k, pagetable_locks_consistent(b(i).u), table_ops_vas(b(i).u),
    ensures pagetable_locks_consistent(b(k).u), table_ops_vas(b(k).u),
    decreases k - i,
{
    if k > i {
        let j = (k - 1) as nat;
        traced_behavior_implies_table_invariants_kept(b, i, j);
        assert(traced_step(b(j), b(j + 1)));
        traced_step_implies_table_ops_vas_kept(b(j).u, b(k).u, b(j).label, b(j).cpu);
        traced_step_implies_pagetable_locks_consistent_kept(b(j).u, b(k).u, b(j).label, b(j).cpu);
    }
}

/// Who can block a waiter on process `p`: a write hold on the pagetable belongs to a table op filling or writing it, a
/// killer reclaiming it, or a sharer sharing into it; a read hold to a table op on it neither filling nor writing it, a
/// sharer sharing from it, or a pager or pages rendezvous sharing into it; and a held window `w` to a cpu holding windows
/// that works on, shares from, or shares into `p` with `w` among the windows of the corresponding range.
pub proof fn pagetable_locks_consistent_implies_blockers_inside(u: KernelU, p: RwLockProcessPtr, x: CpuId, w: WindowVa)
    requires pagetable_locks_consistent(u), table_present(u, p),
    ensures
        table_lock(u, p) is WriteLocked ==> table_op(u, table_lock(u, p)->WriteLocked_writer) && table_proc(u, table_lock(u, p)->WriteLocked_writer) == p
            && table_op_writes(u, table_lock(u, p)->WriteLocked_writer)
            || table_killer(u, table_lock(u, p)->WriteLocked_writer) && table_killer_proc(u, table_lock(u, p)->WriteLocked_writer) == p
            || table_sharer(u, table_lock(u, p)->WriteLocked_writer) && sharer_child(u, table_lock(u, p)->WriteLocked_writer) == Some(p),
        table_lock(u, p).readers().contains(x) ==> reader_ok(u, p, x),
        table_windows(u, p).dom().contains(w) && !(table_windows(u, p)[w] is Unlocked) ==> table_windows(u, p)[w] is WriteLocked && window_held_by_op(u, p, w),
{
    assert(table_locks_held_by_ops_at(u, p));
    if table_windows(u, p).dom().contains(w) { assert(window_held_by_op(u, p, w)); }
}

/// Never blocked inside `unmap_4k`: the leaf step is enabled while pages remain, the flush steps once every page is
/// cleared, and the refund and exit steps, with the read hold on the pagetable that exiting drops, once the flush is recorded.
pub proof fn table_invariants_implies_unmap_4k_never_blocked(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), in_unmap_4k(u, c),
    ensures
        traced_next_pre(u, c),
        ({
            let prog = cur_thread(u, c).syscall_progress->Some_0;
            &&& prog->Unmap4k_unmapped < prog->Unmap4k_range.len && !prog->Unmap4k_flushed ==> unmap_4k_leaf_step_pre(u, c)
            &&& prog->Unmap4k_unmapped == prog->Unmap4k_range.len && !prog->Unmap4k_flushed ==> unmap_4k_flush_step_pre(u, c)
            &&& prog->Unmap4k_flushed ==> unmap_4k_refund_step_pre(u, c) && table_lock(u, table_proc(u, c)).read_held_by(c)
        }),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_refund_step_pre);
    assert(table_op(u, c));
    assert(table_op_holds_locks(u, c));
    assert(table_op_shape(u, c));
    assert(table_op_vas(u, c));
    assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0));
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog->Unmap4k_unmapped < prog->Unmap4k_range.len { assert(table_mapping(u, c).dom().contains(prog->Unmap4k_range.view()[prog->Unmap4k_unmapped as int])); }
}

/// The enabled steps inside `mmap_4k`: a held cpu can release, and a cpu reading or filled can map its next page while pages
/// remain and exit once every page is mapped. In the fill phase the downgrade step is enabled once every window of the range
/// exists, and a directory step while one is missing and the thread has more 4K quota than pages remain.
pub proof fn table_invariants_implies_mmap_4k_never_blocked_steps(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), in_mmap_4k(u, c),
    ensures ({
        let t = cur_thread(u, c);
        let prog = t.syscall_progress->Some_0;
        &&& t.syscall_progress is None ==> mmap_release_step_pre(u, c)
        &&& t.syscall_progress is Some && !(prog->Mmap4k_phase is Fill) ==> traced_next_pre(u, c)
        &&& t.syscall_progress is Some && !(prog->Mmap4k_phase is Fill) && prog->Mmap4k_mapped < prog->Mmap4k_range.len ==> mmap_4k_leaf_step_pre(u, c)
        &&& t.syscall_progress is Some && !(prog->Mmap4k_phase is Fill) && prog->Mmap4k_mapped == prog->Mmap4k_range.len ==> mmap_4k_exit_step_pre(u, c)
        &&& t.syscall_progress is Some && prog->Mmap4k_phase is Fill && pagetable_range_windows_exist(table_windows(u, table_proc(u, c)), prog->Mmap4k_range)
            ==> mmap_4k_downgrade_step_pre(u, c)
        &&& t.syscall_progress is Some && prog->Mmap4k_phase is Fill && !pagetable_range_windows_exist(table_windows(u, table_proc(u, c)), prog->Mmap4k_range)
            && t.quota_4k > prog->Mmap4k_range.len ==> mmap_4k_directory_step_pre(u, c)
    }),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_release_step_pre); reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_directory_step_pre);
    assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0));
    if cur_thread(u, c).syscall_progress is Some {
        assert(table_op(u, c));
        assert(table_op_holds_locks(u, c));
        assert(table_op_shape(u, c));
        assert(table_op_vas(u, c));
        let prog = cur_thread(u, c).syscall_progress->Some_0;
        if prog->Mmap4k_mapped < prog->Mmap4k_range.len { assert(!table_mapping(u, c).dom().contains(prog->Mmap4k_range.view()[prog->Mmap4k_mapped as int])); }
    }
}
} // verus!
