//! The 2M mapping calls `mmap_2m` and `unmap_2m`. `mmap_2m` enters to read
//! from an unlocked cpu, or to fill from the held state of `mmap_hold_step`, which `Mmap2mRelease` leaves and in which
//! the cpu is inside `mmap_4k` for `in_world`; `unmap_2m` enters to read. A reader read-holds the page table of its process
//! and write-holds every window of `range.covering_4k_range()`; a filler write-holds the table and the existing windows of
//! the range, adds windows by directory steps, and downgrades to read once every window exists. Its fill quota
//! (`fill_quota_2m`, design item N2) is two 4K quota per 2M page of the range whose window is missing, less one right after
//! an L4 directory, so while a window is missing a directory step is enabled.
//!
//! The enter steps need `range.covering_4k_range().wf()`, which `table_op_shape` needs after them; the kernel lemma
//! `VaRange2m::wf_implies_covering_4k_range_wf` gives it from the enter pre's `range.wf()` (`map_2m_enter_implies_covering_range_wf`;
//! G24 in `u_gaps.md`, closed by 0358fb3c).
use vstd::prelude::*;
use vstd::set_lib::*;
use crate::*;
use crate::family_new_container::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::fill_quota::*;
use crate::kill_frame::*;
use crate::family_kill::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::run_queue::*;
use crate::family_iommu::*;
use crate::trace::*;
use crate::family_traced::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;
use veriflat_syscall_unmap_2m::syscall_unmap_2m::syscall_unmap_2m_spec::*;

verus! {
pub open spec fn map_2m_label(l: StepLabel) -> bool {
    ||| l is Mmap2mHold || l is Mmap2mEnter || l is Map2mDirectory || l is Mmap2mDowngrade || l is Mmap2mFlush || l is Mmap2mFlushed || l is Mmap2mL1Reclaim
    ||| l is Mmap2mLeaf || l is Mmap2mExit || l is Mmap2mRelease
    ||| l is Unmap2mEnter || l is Unmap2mLeaf || l is Unmap2mTlbFlush || l is Unmap2mTlbVaFlush || l is Unmap2mFlushed || l is Unmap2mRefund || l is Unmap2mExit
}

/// `c` is inside `mmap_2m` or `unmap_2m` past its enter step: its cpu is write-locked and its running thread records the
/// call's progress. The held state before a fill enter is inside `mmap_4k` (`in_mmap_4k`).
pub open spec fn in_map_2m(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is Mmap2m || cur_thread(u, c).syscall_progress->Some_0 is Unmap2m
}

/// Some step of `c` inside a 2M call is enabled.
pub open spec fn map_2m_next_pre(u: KernelU, c: CpuId) -> bool {
    ||| mmap_2m_directory_step_pre(u, c) || mmap_2m_downgrade_step_pre(u, c) || mmap_2m_leaf_step_pre(u, c) || mmap_2m_exit_step_pre(u, c)
    ||| unmap_2m_leaf_step_pre(u, c) || unmap_2m_flush_step_pre(u, c) || unmap_2m_refund_step_pre(u, c)
}

/// One call with its arguments.
pub ghost enum Map2mCall { Mmap { va: VAddr, range: usize }, Unmap { va: VAddr, range: usize } }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: a success trace entering to read or to fill,
/// the hold-and-release failure trace, or nothing.
pub open spec fn map_2m_call_trace_ok(call: Map2mCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    match call {
        Map2mCall::Mmap { va, range } => {
            ||| t.len() == 0 || mmap_2m_syscall_trace(t, c, va, range, Map2mPhase::Read) || mmap_2m_syscall_trace(t, c, va, range, Map2mPhase::Fill)
            ||| mmap_2m_syscall_failure_trace(t, c, va, range)
        },
        Map2mCall::Unmap { va, range } => t.len() == 0 || unmap_2m_syscall_trace(t, c, va, range),
    }
}

pub open spec fn map_2m_call_bound(call: Map2mCall) -> nat {
    match call {
        Map2mCall::Mmap { va, range } => 4 * range as nat + NUM_CPUS as nat + 5,
        Map2mCall::Unmap { va, range } => range as nat + NUM_CPUS as nat + MAX_CONTAINER_TREE_DEPTH as nat + 4,
    }
}

pub proof fn map_2m_call_trace_ok_implies_len_bounded(call: Map2mCall, t: Seq<KernelStep>, c: CpuId)
    requires map_2m_call_trace_ok(call, t, c),
    ensures t.len() <= map_2m_call_bound(call),
{ reveal(mmap_2m_syscall_trace); reveal(mmap_2m_syscall_failure_trace); reveal(unmap_2m_syscall_trace); }

/// A 2M step of `d` keeps every other cpu and every object lock, and `d` is outside every syscall, held inside `mmap_4k`, or
/// inside a 2M call before and after it.
pub proof fn map_2m_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), map_2m_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        cpu_outside(u, d) || in_mmap_4k(u, d) && cur_thread(u, d).syscall_progress is None || in_map_2m(u, d),
        cpu_outside(u2, d) || in_mmap_4k(u2, d) && cur_thread(u2, d).syscall_progress is None || in_map_2m(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_arr[d as int];
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::Mmap2mHold { range_2m } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => { reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); },
        StepLabel::Mmap2mL1Reclaim => {
            reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap2mEnter { range_2m } => { reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); },
        StepLabel::Unmap2mRefund => {
            reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step); reveal(kernel_u_container_quota_2m_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && ux.current_thrd == ud.current_thrd { assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// A 2M step keeps the kill frame: it changes only its own cpu, thread, and process's page table, and the quotas and cpu set
/// of containers.
pub proof fn map_2m_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), map_2m_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_2m_step_implies_frame(u, u2, l, d);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    match l {
        StepLabel::Mmap2mHold { range_2m } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => { reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); },
        StepLabel::Mmap2mL1Reclaim => { reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap2mEnter { range_2m } => { reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); },
        StepLabel::Unmap2mRefund => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step); reveal(kernel_u_container_quota_2m_increased); },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
}

/// A 2M step touches no run queue and no cpu's running thread.
pub proof fn map_2m_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), map_2m_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::Mmap2mHold { range_2m } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => { reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); },
        StepLabel::Mmap2mL1Reclaim => {
            reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
                implies u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap2mEnter { range_2m } => { reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); },
        StepLabel::Unmap2mRefund => {
            reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step); reveal(kernel_u_container_quota_2m_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
                implies u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); },
        _ => {},
    }
}

/// A 2M step keeps the run-queue invariant and the cpu frame, and leaves every waiting thread where it was.
pub proof fn map_2m_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), map_2m_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    map_2m_step_implies_sched_frame(u, u2, l, d);
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// The 2M window of page `k` of a 2M range is among the 2M windows of its covering 4K range.
pub proof fn range_2m_page_implies_window_in_covering_range(r: VaRange2m, k: int)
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

/// Every 2M window of the covering 4K range of a 2M range is the window of one of its 2M pages, the returned one.
pub proof fn covering_range_window_implies_2m_page(r: VaRange2m, w: WindowVa) -> (k: int)
    requires r.wf(), r.len > 0, r.covering_4k_range().wf(), va_range_2m_windows(r.covering_4k_range()).contains(w),
    ensures 0 <= k < r.len, r.view()[k] == w.va,
{
    let c = r.covering_4k_range();
    assert(r.len * 512 <= usize::MAX) by (nonlinear_arith) requires r.len <= usize::MAX / 0x200000;
    let last = c.view()[c.len - 1];
    r.wf_implies_view_index_is_start_plus_offset();
    c.wf_implies_view_index_is_start_plus_offset();
    assert(last == spec_va_add_range_4k(r.start, (c.len - 1) as usize));
    spec_va_2m_valid_index_roundtrip(r.start);
    spec_va_4k_valid_index_roundtrip(last);
    let x = w.va;
    spec_va_2m_valid_index_roundtrip(x);
    let first = spec_va2index(r.start);
    let lst = spec_va2index(last);
    let xi = (spec_v2l4index(x), spec_v2l3index(x), spec_v2l2index(x), 0usize);
    spec_l4_index_path_le_implies_spec_index2va_le((first.0, first.1, first.2, 0usize), xi);
    spec_l4_index_path_le_implies_spec_index2va_le(xi, (lst.0, lst.1, lst.2, 0usize));
    spec_l4_index_path_le_implies_spec_index2va_le((lst.0, lst.1, lst.2, 0usize), lst);
    assert(r.start <= x && x <= last);
    let start = r.start;
    assert(x % 0x200000 == 0 && start % 0x200000 == 0) by (bit_vector) requires spec_va_2m_valid(x), spec_va_2m_valid(start);
    let k = ((x - start) / 0x200000) as int;
    assert(start + k * 0x200000 == x && 0 <= k < r.len) by (nonlinear_arith)
        requires x % 0x200000 == 0, start % 0x200000 == 0, start <= x, x <= start + (r.len * 512 - 1) * 4096, k == (x - start) / 0x200000, r.len >= 1;
    assert(r.view()[k] == spec_va_add_range_2m(start, k as usize));
    k
}

/// The 2M pages of `r` whose window `m` lacks.
pub open spec fn missing_windows_2m(m: Map<WindowVa, LockStateU>, r: VaRange2m) -> Set<int> {
    set_int_range(0, r.len as int).filter(|k: int| !m.dom().contains(WindowVa { va: r.view()[k] }))
}

/// A cpu filling inside `mmap_2m` has two 4K quota for every 2M page of its range whose window is missing, less one right
/// after an L4 directory.
pub open spec fn fill_quota_2m_at(u: KernelU, c: CpuId) -> bool {
    let prog = table_progress(u, c);
    prog is Mmap2m ==> cur_thread(u, c).quota_4k + (if prog->Mmap2m_directory is L4 { 1int } else { 0int })
        >= 2 * missing_windows_2m(table_windows(u, table_proc(u, c)), prog->Mmap2m_range).len()
}

/// Every filling cpu has its 2M fill quota.
pub open spec fn fill_quota_2m(u: KernelU) -> bool { forall|c: CpuId| #![trigger table_op(u, c)] table_op(u, c) && table_filling(u, c) ==> fill_quota_2m_at(u, c) }

/// At most every page of `r` is missing.
pub proof fn missing_windows_2m_len_le_range_len(m: Map<WindowVa, LockStateU>, r: VaRange2m)
    ensures missing_windows_2m(m, r).len() <= r.len,
{
    lemma_int_range(0, r.len as int);
    set_int_range(0, r.len as int).lemma_len_filter(|k: int| !m.dom().contains(WindowVa { va: r.view()[k] }));
}

/// More windows leave no more pages missing, and a new window of page `k` leaves fewer.
pub proof fn windows_grown_implies_missing_windows_2m_shrunk(m: Map<WindowVa, LockStateU>, m2: Map<WindowVa, LockStateU>, r: VaRange2m, k: int)
    requires m.dom().subset_of(m2.dom()),
    ensures
        missing_windows_2m(m2, r).len() <= missing_windows_2m(m, r).len(),
        0 <= k < r.len && !m.dom().contains(WindowVa { va: r.view()[k] }) && m2.dom().contains(WindowVa { va: r.view()[k] })
            ==> missing_windows_2m(m2, r).len() < missing_windows_2m(m, r).len(),
{
    lemma_int_range(0, r.len as int);
    let s = missing_windows_2m(m, r);
    let s2 = missing_windows_2m(m2, r);
    assert(s2.subset_of(s));
    lemma_len_subset(s2, s);
    if 0 <= k < r.len && !m.dom().contains(WindowVa { va: r.view()[k] }) && m2.dom().contains(WindowVa { va: r.view()[k] }) {
        assert(s.contains(k) && !s2.contains(k));
        assert(s2.subset_of(s.remove(k)));
        lemma_len_subset(s2, s.remove(k));
    }
}

/// A missing window of the covering range of `r` leaves some page missing.
pub proof fn window_missing_implies_missing_windows_2m_nonempty(m: Map<WindowVa, LockStateU>, r: VaRange2m)
    requires r.wf(), r.len > 0, r.covering_4k_range().wf(), !pagetable_range_windows_exist(m, r.covering_4k_range()),
    ensures missing_windows_2m(m, r).len() > 0,
{
    lemma_int_range(0, r.len as int);
    let s = missing_windows_2m(m, r);
    if s.len() == 0 {
        assert forall|w: WindowVa| #![trigger va_range_2m_windows(r.covering_4k_range()).contains(w)] va_range_2m_windows(r.covering_4k_range()).contains(w)
            implies m.dom().contains(w) by {
            let k = covering_range_window_implies_2m_page(r, w);
            if !m.dom().contains(w) {
                assert(s.contains(k));
                assert(s.remove(k).len() + 1 == s.len());
            }
        };
    }
}

/// A step that keeps every other cpu and grows the windows of every table, after which `d`, if filling, has both fill
/// quotas, keeps both fill quotas.
pub proof fn windows_grown_implies_fill_quotas_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), fill_quota(u), fill_quota_2m(u), others_kept(u, u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        table_op(u2, d) && table_filling(u2, d) ==> fill_quota_at(u2, d) && fill_quota_2m_at(u2, d),
    ensures fill_quota(u2), fill_quota_2m(u2),
{
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_at(u2, c) && fill_quota_2m_at(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(cur_thread(u2, c) == cur_thread(u, c));
            assert(table_op(u, c));
            assert(table_filling(u, c));
            assert(table_op_holds_locks(u, c));
            fill_quota_implies_fill_quota_at(u, c);
            assert(fill_quota_2m_at(u, c));
            let p = table_proc(u, c);
            assert(table_windows(u2, p) == table_windows(u2, p));
            windows_grown_implies_missing_pages_shrunk(table_windows(u, p), table_windows(u2, p), table_range(u, c), 0);
            windows_grown_implies_missing_windows_2m_shrunk(table_windows(u, p), table_windows(u2, p), table_progress(u, c)->Mmap2m_range, 0);
        }
    };
}

/// Every traced step keeps the 2M fill quota: it only grows the windows of every table, and `d` is not inside `mmap_2m`
/// after it.
pub proof fn traced_step_implies_fill_quota_2m_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), new_endpoint_locks_held(u), traced_label(l), held_step_allowed(u, l, d), labeled_step(l, u, u2, d), pagetable_locks_consistent(u),
        fill_quota_2m(u),
    ensures fill_quota_2m(u2),
{
    traced_step_implies_pagetable_locks_consistent_kept(u, u2, l, d);
    traced_step_implies_others_kept(u, u2, l, d);
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_2m_at(u2, c) by {
        if c != d {
            traced_other_step_implies_cpu_slice_unchanged(u, u2, l, d, c);
            assert(table_op(u, c));
            assert(table_filling(u, c));
            assert(table_op_holds_locks(u, c));
            assert(fill_quota_2m_at(u, c));
            let p = table_proc(u, c);
            windows_grown_implies_missing_windows_2m_shrunk(table_windows(u, p), table_windows(u2, p), table_progress(u, c)->Mmap2m_range, 0);
        }
    };
}

/// A step that only grows the windows of every pagetable, keeps every other cpu, and leaves `d` outside `mmap_2m` keeps the
/// 2M fill quota.
pub proof fn windows_grown_implies_fill_quota_2m_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), fill_quota_2m(u), others_slices_same(u, u2, d), !(table_op(u2, d) && table_progress(u2, d) is Mmap2m),
        forall|p: RwLockProcessPtr| #![trigger table_windows(u2, p)] table_present(u, p) ==> table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
    ensures fill_quota_2m(u2),
{
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_2m_at(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(table_op(u, c));
            assert(table_filling(u, c));
            assert(table_op_holds_locks(u, c));
            assert(fill_quota_2m_at(u, c));
            let p = table_proc(u, c);
            assert(table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()));
            windows_grown_implies_missing_windows_2m_shrunk(table_windows(u, p), table_windows(u2, p), table_progress(u, c)->Mmap2m_range, 0);
        }
    };
}

/// A step that keeps every other cpu and the lock reads of every process but `p0`, which no cpu but `d` write-holds, while
/// `d` fills no 2M range after it, keeps the 2M fill quota: a filling cpu write-holds the table it fills.
pub proof fn views_kept_off_writers_implies_fill_quota_2m_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), fill_quota_2m(u), others_kept(u, u2, d), table_op(u2, d) && table_filling(u2, d) ==> fill_quota_2m_at(u2, d),
        table_lock(u, p0) is WriteLocked ==> table_lock(u, p0)->WriteLocked_writer == d,
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 ==> table_view(u2, p) == table_view(u, p),
    ensures fill_quota_2m(u2),
{
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_2m_at(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(cur_thread(u2, c) == cur_thread(u, c));
            assert(table_op(u, c));
            assert(table_filling(u, c));
            assert(table_op_holds_locks(u, c));
            assert(fill_quota_2m_at(u, c));
            assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
        }
    };
}

/// A step that keeps every other cpu and every lock read keeps the 2M fill quota, given `d`'s after it.
pub proof fn tables_kept_implies_fill_quota_2m_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        fill_quota_2m(u), others_kept(u, u2, d), forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] table_view(u2, p) == table_view(u, p),
        table_op(u2, d) && table_filling(u2, d) ==> fill_quota_2m_at(u2, d),
    ensures fill_quota_2m(u2),
{
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_2m_at(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(cur_thread(u2, c) == cur_thread(u, c));
            assert(table_op(u, c) && table_filling(u, c));
            assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
        }
    };
}

/// An enter step of a 2M call has a range whose covering 4K range is well formed.
pub proof fn map_2m_enter_implies_covering_range_wf(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires labeled_step(l, u, u2, d),
    ensures
        l is Mmap2mEnter ==> l->Mmap2mEnter_range_2m.covering_4k_range().wf(), l is Unmap2mEnter ==> l->Unmap2mEnter_range_2m.covering_4k_range().wf(),
{
    match l {
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => { reveal(mmap_2m_enter_step_pre); range_2m.wf_implies_covering_4k_range_wf(); },
        StepLabel::Unmap2mEnter { range_2m } => { reveal(unmap_2m_enter_step_pre); range_2m.wf_implies_covering_4k_range_wf(); },
        _ => {},
    }
}

/// A 2M step keeps pagetable lock consistency and every IOMMU table, and only grows the windows of every table.
pub proof fn map_2m_step_implies_locks_consistent_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), map_2m_label(l), labeled_step(l, u, u2, d),
    ensures
        pagetable_locks_consistent(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_2m_enter_implies_covering_range_wf(u, u2, l, d);
    map_2m_step_implies_frame(u, u2, l, d);
    map_2m_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d)); }
    match l {
        StepLabel::Mmap2mHold { range_2m } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => {
            reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step);
            assert(range_2m.len * 512 <= usize::MAX) by (nonlinear_arith) requires range_2m.len <= usize::MAX / 0x200000;
            table_enter_implies_locks_consistent_kept(u, u2, d, p0, range_2m.covering_4k_range(), phase_2m is Fill);
        },
        StepLabel::Unmap2mEnter { range_2m } => {
            reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step);
            assert(range_2m.len * 512 <= usize::MAX) by (nonlinear_arith) requires range_2m.len <= usize::MAX / 0x200000;
            table_enter_implies_locks_consistent_kept(u, u2, d, p0, range_2m.covering_4k_range(), false);
        },
        StepLabel::Map2mDirectory => {
            reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step);
            let old_w = table_windows(u, p0);
            let new_w = table_windows(u2, p0);
            let r = table_range(u, d);
            if table_progress(u2, d)->Mmap2m_directory is L3 {
                assert(!new_w.dom().subset_of(old_w.dom()));
                let w0 = choose|w0: WindowVa| new_w.dom().contains(w0) && !old_w.dom().contains(w0);
                assert(new_w == pagetable_window_locks_after_new_l2_page(old_w, spec_v2l4index(w0.va), spec_v2l3index(w0.va), r, d));
            }
            assert(old_w.dom().subset_of(new_w.dom()));
            assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
                && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())) by {};
            assert forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
                table_present(u2, p) && table_windows(u2, p).dom().contains(w) implies window_kept_or_new(u, u2, d, p, w) by {};
            table_frame_implies_locks_consistent_kept(u, u2, d);
        },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); table_downgrade_implies_locks_consistent_kept(u, u2, d, p0); },
        StepLabel::Mmap2mFlush => {
            reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
        },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Mmap2mL1Reclaim => {
            reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
        },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); table_exit_implies_locks_consistent_kept(u, u2, d, p0); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Unmap2mTlbFlush => {
            reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
        },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_va_flush_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); table_views_same_implies_locks_consistent_kept(u, u2, d); },
        StepLabel::Unmap2mRefund => {
            reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step); reveal(kernel_u_container_quota_2m_increased);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
        },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); table_exit_implies_locks_consistent_kept(u, u2, d, p0); },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// A leaf step of `d` inside a 2M call, mapping (`map`) or clearing the next 2M page `v` of its range, keeps the VA progress
/// of every other cpu inside: another cpu reading the same table never has `v` among its 2M pages left, since both hold
/// the window of their pages, and no cpu writes a table `d` reads.
proof fn map_2m_leaf_implies_others_vas_kept(u: KernelU, u2: KernelU, d: CpuId, v: VAddr, map: bool)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_op(u, d), !table_filling(u, d),
        table_progress(u, d) is Mmap2m || table_progress(u, d) is Unmap2m, map == table_progress(u, d) is Mmap2m,
        map ==> v == table_progress(u, d)->Mmap2m_range.view()[table_progress(u, d)->Mmap2m_mapped as int] && table_progress(u, d)->Mmap2m_mapped < table_progress(u, d)->Mmap2m_range.len,
        !map ==> v == table_progress(u, d)->Unmap2m_range.view()[table_progress(u, d)->Unmap2m_unmapped as int] && table_progress(u, d)->Unmap2m_unmapped < table_progress(u, d)->Unmap2m_range.len,
        map ==> !table_pagetable(u, d).mapping_2m.dom().contains(v),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != table_proc(u, d) ==> table_maps(u2, p) == table_maps(u, p),
        table_pagetable(u2, d).mapping_4k == table_pagetable(u, d).mapping_4k, table_pagetable(u2, d).mapping_1g == table_pagetable(u, d).mapping_1g,
        u2.prc_mp[table_proc(u, d)].it == u.prc_mp[table_proc(u, d)].it, table_proc(u2, d) == table_proc(u, d),
        map ==> table_pagetable(u2, d).mapping_2m.dom() == table_pagetable(u, d).mapping_2m.dom().insert(v),
        !map ==> table_pagetable(u2, d).mapping_2m.dom() == table_pagetable(u, d).mapping_2m.dom().remove(v),
        forall|va: VAddr| #![trigger table_pagetable(u2, d).mapping_2m[va]] va != v ==> table_pagetable(u2, d).mapping_2m[va] == table_pagetable(u, d).mapping_2m[va],
        table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
    ensures table_ops_vas(u2),
{
    assert(table_op_holds_locks(u, d) && table_op_shape(u, d));
    let p0 = table_proc(u, d);
    let rd = if map { table_progress(u, d)->Mmap2m_range } else { table_progress(u, d)->Unmap2m_range };
    let kd = if map { table_progress(u, d)->Mmap2m_mapped as int } else { table_progress(u, d)->Unmap2m_unmapped as int };
    range_2m_page_implies_window_in_covering_range(rd, kd);
    assert(table_windows(u, p0)[WindowVa { va: v }] == (LockStateU::WriteLocked { writer: d }));
    assert(table_lock(u, p0).read_held_by(d));
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c));
        assert(sharer_vas(u, c) && table_progress(u2, c) == table_progress(u, c));
        let p = table_proc(u, c);
        let r = table_range(u, c);
        if p != p0 { assert(table_maps(u2, p) == table_maps(u, p)); }
        assert forall|k: int| #![trigger r.view()[k]] sharer_shared(u2, c) <= k < r.len && !(table_progress(u2, c) is IpcPages)
            implies table_mapping(u2, c).dom().contains(r.view()[k]) by { assert(table_mapping(u, c).dom().contains(r.view()[k])); };
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            if ch != p0 { assert(table_maps(u2, ch) == table_maps(u, ch)); }
            assert forall|k: int| #![trigger rt.view()[k]] sharer_shared(u2, c) <= k < r.len && !(table_progress(u2, c) is IpcPages)
                implies !u2.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                assert(!u.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]));
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_vas(u, c) && table_op_holds_locks(u, c) && table_op_shape(u, c));
            if table_proc(u, c) != p0 { assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c))); }
            else {
                assert(table_lock(u, p0).read_held_by(c));
                let prog = table_progress(u, c);
                if prog is Mmap2m {
                    let r2 = prog->Mmap2m_range;
                    assert forall|k: int| #![trigger r2.view()[k]] prog->Mmap2m_mapped <= k < r2.len implies mmap_2m_page_unmapped(table_pagetable(u2, c), r2.view()[k]) by {
                        assert(mmap_2m_page_unmapped(table_pagetable(u, c), r2.view()[k]));
                        if r2.view()[k] == v {
                            range_2m_page_implies_window_in_covering_range(r2, k);
                            assert(table_windows(u, p0)[WindowVa { va: v }] == (LockStateU::WriteLocked { writer: c }));
                        }
                    };
                }
                if prog is Unmap2m {
                    let r2 = prog->Unmap2m_range;
                    assert forall|k: int| #![trigger r2.view()[k]] prog->Unmap2m_unmapped <= k < r2.len
                        implies table_pagetable(u2, c).mapping_2m.dom().contains(r2.view()[k]) && !table_pagetable(u2, c).mapping_2m[r2.view()[k]].is_io by {
                        assert(table_pagetable(u, c).mapping_2m.dom().contains(r2.view()[k]));
                        if r2.view()[k] == v {
                            range_2m_page_implies_window_in_covering_range(r2, k);
                            assert(table_windows(u, p0)[WindowVa { va: v }] == (LockStateU::WriteLocked { writer: c }));
                        }
                    };
                }
            }
        }
    };
}

/// A 2M step keeps the VA progress of every cpu inside.
pub proof fn map_2m_step_implies_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), map_2m_label(l), labeled_step(l, u, u2, d),
    ensures table_ops_vas(u2),
{
    if l is Mmap2mLeaf || l is Unmap2mLeaf { map_2m_leaf_step_implies_vas_kept(u, u2, l, d); }
    else { map_2m_other_step_implies_vas_kept(u, u2, l, d); }
}

/// `map_2m_step_implies_vas_kept` for the two leaf steps.
proof fn map_2m_leaf_step_implies_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), l is Mmap2mLeaf || l is Unmap2mLeaf, labeled_step(l, u, u2, d),
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_2m_step_implies_frame(u, u2, l, d);
    map_2m_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    match l {
        StepLabel::Mmap2mLeaf => {
            reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step);
            let prog = table_progress(u, d);
            let r = prog->Mmap2m_range;
            let m = prog->Mmap2m_mapped as int;
            assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len implies mmap_2m_page_unmapped(table_pagetable(u2, d), r.view()[k]) by {
                assert(r.view()[k] != r.view()[m]);
                assert(mmap_2m_page_unmapped(table_pagetable(u, d), r.view()[k]));
            };
            assert(mmap_2m_page_unmapped(table_pagetable(u, d), r.view()[m]));
            map_2m_leaf_implies_others_vas_kept(u, u2, d, r.view()[m], true);
        },
        StepLabel::Unmap2mLeaf => {
            reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step);
            let prog = table_progress(u, d);
            let r = prog->Unmap2m_range;
            let m = prog->Unmap2m_unmapped as int;
            assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len
                implies table_pagetable(u2, d).mapping_2m.dom().contains(r.view()[k]) && !table_pagetable(u2, d).mapping_2m[r.view()[k]].is_io by {
                assert(r.view()[k] != r.view()[m]);
                assert(table_pagetable(u, d).mapping_2m.dom().contains(r.view()[k]));
            };
            map_2m_leaf_implies_others_vas_kept(u, u2, d, r.view()[m], false);
        },
        _ => {},
    }
}

/// `map_2m_step_implies_vas_kept` for the steps other than the leaf steps, which keep every mapping.
proof fn map_2m_other_step_implies_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), map_2m_label(l), !(l is Mmap2mLeaf || l is Unmap2mLeaf), labeled_step(l, u, u2, d),
    ensures table_ops_vas(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_2m_step_implies_frame(u, u2, l, d);
    map_2m_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    match l {
        StepLabel::Mmap2mHold { range_2m } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => { reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Unmap2mEnter { range_2m } => {
            reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step);
            let pt = table_pagetable(u2, d);
            assert forall|k: int| #![trigger range_2m.view()[k]] 0 <= k < range_2m.len implies pt.mapping_2m.dom().contains(range_2m.view()[k]) && !pt.mapping_2m[range_2m.view()[k]].is_io by {
                assert(u.prc_mp[cur_thread(u, d).owning_prc].pt->Some_0.mapping_2m.dom().contains(range_2m.view()[k]));
            };
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Mmap2mFlush => {
            reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Mmap2mL1Reclaim => {
            reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Unmap2mTlbFlush => {
            reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_va_flush_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        StepLabel::Unmap2mRefund => {
            reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step); reveal(kernel_u_container_quota_2m_increased);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); table_mappings_same_implies_vas_kept(u, u2, d); },
        _ => {},
    }
}

/// The 2M fill quota of `d` after a 2M step that leaves it filling: entering to fill finds at most every window missing,
/// an L4 directory keeps the sum, and an L3 directory adds a missing window of the range for its one 4K quota.
proof fn map_2m_own_step_implies_fill_quota_2m_at(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), pagetable_locks_consistent(u), fill_quota_2m(u), map_2m_label(l), labeled_step(l, u, u2, d), table_op(u2, d), table_filling(u2, d),
    ensures fill_quota_2m_at(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::Mmap2mHold { range_2m } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => {
            reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step);
            missing_windows_2m_len_le_range_len(table_windows(u2, table_proc(u2, d)), range_2m);
        },
        StepLabel::Map2mDirectory => {
            reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step);
            assert(u.thrd_mp.dom().contains(u.cpu_arr[d as int].current_thrd->Some_0));
            assert(table_op(u, d));
            assert(table_filling(u, d));
            assert(table_op_holds_locks(u, d));
            assert(table_op_shape(u, d));
            assert(fill_quota_2m_at(u, d));
            let p = table_proc(u, d);
            let r = table_progress(u, d)->Mmap2m_range;
            let old_w = table_windows(u, p);
            let new_w = table_windows(u2, p);
            assert(r.len * 512 <= usize::MAX) by (nonlinear_arith) requires r.len <= usize::MAX / 0x200000;
            if table_progress(u2, d)->Mmap2m_directory is L3 {
                let cov = r.covering_4k_range();
                assert(exists|w1: WindowVa| #![trigger new_w.dom().contains(w1)] new_w.dom().contains(w1) && va_range_2m_windows(cov).contains(w1) && !old_w.dom().contains(w1));
                let w1 = choose|w1: WindowVa| #![trigger new_w.dom().contains(w1)] new_w.dom().contains(w1) && va_range_2m_windows(cov).contains(w1) && !old_w.dom().contains(w1);
                assert(new_w == pagetable_window_locks_after_new_l2_page(old_w, spec_v2l4index(w1.va), spec_v2l3index(w1.va), cov, d));
                let k = covering_range_window_implies_2m_page(r, w1);
                assert(WindowVa { va: r.view()[k] } == w1);
                windows_grown_implies_missing_windows_2m_shrunk(old_w, new_w, r, k);
            } else {
                windows_grown_implies_missing_windows_2m_shrunk(old_w, new_w, r, 0);
            }
        },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); },
        StepLabel::Mmap2mL1Reclaim => { reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap2mEnter { range_2m } => { reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); },
        StepLabel::Unmap2mRefund => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_refund_step); reveal(kernel_u_container_quota_2m_increased); },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); },
        _ => {},
    }
}

/// A 2M step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and every IOMMU table.
pub proof fn map_2m_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u),
        map_2m_label(l), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    map_2m_enter_implies_covering_range_wf(u, u2, l, d);
    map_2m_step_implies_locks_consistent_kept(u, u2, l, d);
    map_2m_step_implies_frame(u, u2, l, d);
    map_2m_step_implies_vas_kept(u, u2, l, d);
    if table_op(u2, d) && table_filling(u2, d) {
        map_2m_own_step_implies_fill_quota_2m_at(u, u2, l, d);
        assert(in_map_2m(u2, d));
        assert(fill_quota_at(u2, d));
    }
    windows_grown_implies_fill_quotas_kept(u, u2, d);
}

/// Never blocked inside a 2M call: a filler can add a directory while a window is missing, which its fill quota pays for,
/// and downgrade once every window exists; a reader maps its next page, or exits once every page is mapped; an unmap clears
/// its next page, flushes, and exits.
pub proof fn table_invariants_implies_map_2m_never_blocked(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota_2m(u), in_map_2m(u, c),
    ensures map_2m_next_pre(u, c),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_exit_step_pre);
    reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_refund_step_pre);
    assert(table_op(u, c));
    assert(table_op_holds_locks(u, c) && table_op_shape(u, c));
    assert(table_op_vas(u, c));
    assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0));
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog is Mmap2m {
        let r = prog->Mmap2m_range;
        if prog->Mmap2m_phase is Fill {
            assert(table_filling(u, c));
            assert(fill_quota_2m_at(u, c));
            if !pagetable_range_windows_exist(table_windows(u, table_proc(u, c)), r.covering_4k_range()) {
                assert(r.len > 0);
                window_missing_implies_missing_windows_2m_nonempty(table_windows(u, table_proc(u, c)), r);
            }
        } else if prog->Mmap2m_mapped < r.len {
            assert(mmap_2m_page_unmapped(table_pagetable(u, c), r.view()[prog->Mmap2m_mapped as int]));
        }
    } else if prog->Unmap2m_unmapped < prog->Unmap2m_range.len {
        assert(table_pagetable(u, c).mapping_2m.dom().contains(prog->Unmap2m_range.view()[prog->Unmap2m_unmapped as int]));
    }
}
} // verus!
