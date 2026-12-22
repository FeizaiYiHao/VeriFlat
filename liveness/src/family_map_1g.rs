//! The 1G mapping calls `mmap_1g` and `unmap_1g`. Each call write-holds its cpu,
//! its running thread, and the page table of the thread's process from its enter step to its exit step and holds no window
//! (`table_writing`, not `table_windowed`); `Mmap1gHide` drops windows of that table. Every step past the enter step needs
//! only the call's own locks, its shape, and its VA progress, so a cpu inside always has its leaf or its exit step enabled
//! (or the unmap flush), and a call records at most the step count its trace specification states. The writer lemmas here
//! hold for any table op that write-holds its table for the whole call.
use vstd::prelude::*;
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
use crate::family_map_2m::*;
use crate::family_iommu::*;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::mmap_1g_install_directory_spec::*;
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::*;
use veriflat_syscall_unmap_1g::syscall_unmap_1g::syscall_unmap_1g_spec::*;

verus! {
pub open spec fn map_1g_label(l: StepLabel) -> bool {
    ||| l is Mmap1gEnter || l is Mmap1gHide || l is Mmap1gFlush || l is Mmap1gFlushed || l is Mmap1gReclaim || l is Mmap1gDirectory || l is Mmap1gLeaf
    ||| l is Mmap1gExit || l is Unmap1gEnter || l is Unmap1gLeaf || l is Unmap1gTlbFlush || l is Unmap1gFlushed || l is Unmap1gRefund || l is Unmap1gExit
}

/// `c` is inside `mmap_1g` or `unmap_1g`: its cpu is write-locked and its running thread records the call's progress.
pub open spec fn in_map_1g(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is Mmap1g || cur_thread(u, c).syscall_progress->Some_0 is Unmap1g
}

/// Some step of `c` inside a 1G call is enabled: a leaf while pages remain, the unmap flush, or the exit.
pub open spec fn map_1g_next_pre(u: KernelU, c: CpuId) -> bool {
    mmap_1g_leaf_step_pre(u, c) || mmap_1g_exit_step_pre(u, c) || unmap_1g_leaf_step_pre(u, c) || unmap_1g_flush_step_pre(u, c) || unmap_1g_refund_step_pre(u, c)
}

/// One call with its arguments.
pub ghost enum Map1gCall { Mmap { va: VAddr, range: usize }, Unmap { va: VAddr, range: usize } }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: the success trace, or nothing on failure.
pub open spec fn map_1g_call_trace_ok(call: Map1gCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    match call {
        Map1gCall::Mmap { va, range } => t.len() == 0 || mmap_1g_syscall_trace(t, c, va, range),
        Map1gCall::Unmap { va, range } => t.len() == 0 || unmap_1g_syscall_trace(t, c, va, range),
    }
}

pub open spec fn map_1g_call_bound(call: Map1gCall) -> nat {
    match call {
        Map1gCall::Mmap { va, range } => 516 * range as nat + NUM_CPUS as nat + 3,
        Map1gCall::Unmap { va, range } => range as nat + NUM_CPUS as nat + MAX_CONTAINER_TREE_DEPTH as nat + 4,
    }
}

pub proof fn map_1g_call_trace_ok_implies_len_bounded(call: Map1gCall, t: Seq<KernelStep>, c: CpuId)
    requires map_1g_call_trace_ok(call, t, c),
    ensures t.len() <= map_1g_call_bound(call),
{ reveal(mmap_1g_syscall_trace); reveal(unmap_1g_syscall_trace); }

/// A 1G step of `d` keeps every other cpu and every object lock, and `d` is outside every syscall or inside a 1G call before
/// and after it.
pub proof fn map_1g_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), map_1g_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        cpu_outside(u, d) || in_map_1g(u, d), cpu_outside(u2, d) || in_map_1g(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_sharer(u, d), !table_sharer(u2, d), !table_killer(u, d), !table_killer(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_arr[d as int];
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::Mmap1gEnter { range_1g } => { reveal(mmap_1g_enter_step_pre); reveal(mmap_1g_enter_step); },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step_pre); reveal(mmap_1g_hide_step); },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_flush_step_pre); reveal(mmap_1g_record_flush_step); },
        StepLabel::Mmap1gReclaim => {
            reveal(mmap_1g_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step_pre); reveal(mmap_1g_directory_step); },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_leaf_step); },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step_pre); reveal(mmap_1g_exit_step); },
        StepLabel::Unmap1gEnter { range_1g } => { reveal(unmap_1g_enter_step_pre); reveal(unmap_1g_enter_step); },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step_pre); reveal(unmap_1g_leaf_step); },
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_flush_step_pre); reveal(unmap_1g_record_flush_step); },
        StepLabel::Unmap1gRefund => {
            reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_refund_step); reveal(kernel_u_container_quota_1g_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && ux.current_thrd == ud.current_thrd { assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// A 1G step keeps the kill frame: it changes only its own cpu, thread, and process's page table, and the quotas and cpu set
/// of containers.
pub proof fn map_1g_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), map_1g_label(l), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_1g_step_implies_frame(u, u2, l, d);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    match l {
        StepLabel::Mmap1gEnter { range_1g } => { reveal(mmap_1g_enter_step_pre); reveal(mmap_1g_enter_step); },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step_pre); reveal(mmap_1g_hide_step); },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_flush_step_pre); reveal(mmap_1g_record_flush_step); },
        StepLabel::Mmap1gReclaim => { reveal(mmap_1g_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step_pre); reveal(mmap_1g_directory_step); },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_leaf_step); },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step_pre); reveal(mmap_1g_exit_step); },
        StepLabel::Unmap1gEnter { range_1g } => { reveal(unmap_1g_enter_step_pre); reveal(unmap_1g_enter_step); },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step_pre); reveal(unmap_1g_leaf_step); },
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_flush_step_pre); reveal(unmap_1g_record_flush_step); },
        StepLabel::Unmap1gRefund => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_refund_step); reveal(kernel_u_container_quota_1g_increased); },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_exit_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
}

/// A 1G step touches no run queue and no cpu's running thread.
pub proof fn map_1g_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), map_1g_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
    match l {
        StepLabel::Mmap1gEnter { range_1g } => { reveal(mmap_1g_enter_step_pre); reveal(mmap_1g_enter_step); },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step_pre); reveal(mmap_1g_hide_step); },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_flush_step_pre); reveal(mmap_1g_record_flush_step); },
        StepLabel::Mmap1gReclaim => {
            reveal(mmap_1g_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
                implies u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step_pre); reveal(mmap_1g_directory_step); },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_leaf_step); },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step_pre); reveal(mmap_1g_exit_step); },
        StepLabel::Unmap1gEnter { range_1g } => { reveal(unmap_1g_enter_step_pre); reveal(unmap_1g_enter_step); },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step_pre); reveal(unmap_1g_leaf_step); },
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_flush_step_pre); reveal(unmap_1g_record_flush_step); },
        StepLabel::Unmap1gRefund => {
            reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_refund_step); reveal(kernel_u_container_quota_1g_increased);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
                implies u2.ctn_mp[c].run_queues == u.ctn_mp[c].run_queues && u2.ctn_mp[c].cpu_set_killed == u.ctn_mp[c].cpu_set_killed by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_exit_step); },
        _ => {},
    }
}

/// A 1G step keeps the run-queue invariant and the cpu frame, and leaves every waiting thread where it was.
pub proof fn map_1g_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), map_1g_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    map_1g_step_implies_sched_frame(u, u2, l, d);
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// The page table of `p0` is unlocked or write-held by `d`, which shares no table: every window of `p0` is unlocked or
/// write-held by `d` as a table op on `p0` that holds the windows of its range there.
pub proof fn writer_or_unlocked_implies_windows_free(u: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), table_present(u, p0), !table_sharer(u, d),
        table_lock(u, p0) is Unlocked || table_lock(u, p0) == (LockStateU::WriteLocked { writer: d }),
    ensures
        forall|w: WindowVa| #![trigger table_windows(u, p0).dom().contains(w)] table_windows(u, p0).dom().contains(w) ==> table_windows(u, p0)[w] is Unlocked
            || table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d }) && table_op(u, d) && table_proc(u, d) == p0 && table_windowed(u, d)
                && va_range_2m_windows(table_range(u, d)).contains(w),
{
    assert(table_locks_held_by_ops_at(u, p0));
    assert forall|w: WindowVa| #![trigger table_windows(u, p0).dom().contains(w)] table_windows(u, p0).dom().contains(w) implies table_windows(u, p0)[w] is Unlocked
        || table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d }) && table_op(u, d) && table_proc(u, d) == p0 && table_windowed(u, d)
            && va_range_2m_windows(table_range(u, d)).contains(w) by {
        assert(window_held_by_op(u, p0, w));
        if table_windows(u, p0)[w] is WriteLocked {
            let x = table_windows(u, p0)[w]->WriteLocked_writer;
            if table_op(u, x) { assert(table_op_holds_locks(u, x)); }
            if table_sharer(u, x) { assert(sharer_holds_tables(u, x)); }
        }
    };
}

/// A step of `d` that changes the lock reads of no process but `p0`, while `d` write-holds the page table of `p0` as a table
/// op that writes it or holds no table and `p0` is unlocked, before and after, and every window of `p0` after it is unlocked
/// or write-held by `d` within its range, keeps pagetable lock consistency: no other cpu holds `p0` or its windows.
pub proof fn writer_step_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), !table_killer(u, d), !table_sharer(u, d), !table_sharer(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 ==> table_view(u2, p) == table_view(u, p),
        table_present(u, p0), table_present(u2, p0),
        table_lock(u, p0) == (if table_op(u, d) { LockStateU::WriteLocked { writer: d } } else { LockStateU::Unlocked }),
        table_op(u, d) ==> table_proc(u, d) == p0 && table_op_writes(u, d),
        table_lock(u2, p0) == (if table_op(u2, d) { LockStateU::WriteLocked { writer: d } } else { LockStateU::Unlocked }),
        table_op(u2, d) ==> table_proc(u2, d) == p0 && table_op_writes(u2, d) && table_op_shape(u2, d) && cpu_refs_held(u2, d) && op_holds_range_windows(u2, d)
            && (table_windows_required(u2, d) ==> pagetable_range_windows_exist(table_windows(u2, p0), table_range(u2, d))),
        forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) ==> table_windows(u2, p0)[w] is Unlocked
            || table_windows(u2, p0)[w] == (LockStateU::WriteLocked { writer: d }) && table_op(u2, d) && table_windowed(u2, d)
                && va_range_2m_windows(table_range(u2, d)).contains(w),
    ensures pagetable_locks_consistent(u2),
{
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p0 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies window_held_by_op(u2, p0, w) by {};
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        if c != d {
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_op(u, c) && table_op_holds_locks(u, c));
            other_table_op_kept(u, u2, d, c, p0);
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

/// A step of `d` that changes the mappings of no process but `p0`, which `d` write-holds or which is unlocked, keeps the VA
/// progress of every other cpu inside, since none works on, shares from, or shares into `p0`, and of `d` when given.
pub proof fn writer_step_implies_vas_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), table_present(u, p0), !table_sharer(u, d),
        table_lock(u, p0) is Unlocked || table_lock(u, p0) == (LockStateU::WriteLocked { writer: d }),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 ==> table_maps(u2, p) == table_maps(u, p),
        table_op(u2, d) ==> table_op_vas(u2, d), !table_sharer(u2, d),
    ensures table_ops_vas(u2),
{
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c));
        assert(sharer_vas(u, c) && sharer_holds_tables(u, c) && table_progress(u2, c) == table_progress(u, c));
        let p = table_proc(u, c);
        let r = table_range(u, c);
        assert(table_maps(u2, p) == table_maps(u, p));
        assert forall|k: int| #![trigger r.view()[k]] sharer_shared(u2, c) <= k < r.len && !(table_progress(u2, c) is IpcPages)
            implies table_mapping(u2, c).dom().contains(r.view()[k]) by { assert(table_mapping(u, c).dom().contains(r.view()[k])); };
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            assert(table_maps(u2, ch) == table_maps(u, ch));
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
            assert(table_op(u, c) && table_op_vas(u, c) && table_op_holds_locks(u, c));
            assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c)));
        }
    };
}

/// A step of `d` that keeps every other cpu, while `d` fills no table after it, and changes the windows of no table but one
/// that a cpu filling or writing it never works on, keeps the fill quota.
pub proof fn writer_step_implies_fill_quota_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), fill_quota(u), others_kept(u, u2, d), table_present(u, p0), !(table_op(u2, d) && table_filling(u2, d)),
        table_lock(u, p0) is Unlocked || table_lock(u, p0) == (LockStateU::WriteLocked { writer: d }),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 ==> table_view(u2, p) == table_view(u, p),
    ensures fill_quota(u2),
{
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_at(u2, c) by {
        assert(c != d);
        assert(cpu_kept(u, u2, c));
        assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
        assert(cur_thread(u2, c) == cur_thread(u, c));
        assert(table_op(u, c));
        assert(table_filling(u, c));
        assert(table_op_holds_locks(u, c));
        fill_quota_implies_fill_quota_at(u, c);
        assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
    };
}

/// `map_1g_step_implies_table_invariants_kept` for the labels `Mmap1gEnter`, `Mmap1gHide`, `Mmap1gFlush`, `Mmap1gFlushed`,
/// `Mmap1gReclaim`.
proof fn mmap_1g_enter_to_reclaim_steps_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Mmap1gEnter || l is Mmap1gHide || l is Mmap1gFlush || l is Mmap1gFlushed || l is Mmap1gReclaim,
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u),
        map_1g_label(l), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_1g_step_implies_frame(u, u2, l, d);
    map_1g_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    match l {
        StepLabel::Mmap1gEnter { range_1g } => { reveal(mmap_1g_enter_step_pre); reveal(mmap_1g_enter_step); },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step_pre); reveal(mmap_1g_hide_step); },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_flush_step_pre); reveal(mmap_1g_record_flush_step); },
        StepLabel::Mmap1gReclaim => { reveal(mmap_1g_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); },
        _ => {},
    }
    assert(table_present(u, p0) && table_present(u2, p0));
    assert forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 implies table_view(u2, p) == table_view(u, p) && table_maps(u2, p) == table_maps(u, p) by {};
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by { assert(table_view(u2, p) == table_view(u, p)); };
    writer_or_unlocked_implies_windows_free(u, d, p0);
    assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies table_windows(u2, p0)[w] is Unlocked by {
        assert(table_windows(u, p0).dom().contains(w) && table_windows(u2, p0)[w] == table_windows(u, p0)[w]);
    };
    writer_step_implies_locks_consistent_kept(u, u2, d, p0);
    writer_step_implies_vas_kept(u, u2, d, p0);
    writer_step_implies_fill_quota_kept(u, u2, d, p0);
    views_kept_off_writers_implies_fill_quota_2m_kept(u, u2, d, p0);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `map_1g_step_implies_table_invariants_kept` for the labels `Mmap1gDirectory`, `Mmap1gLeaf`, `Mmap1gExit`, `Unmap1gEnter`,
/// `Unmap1gLeaf`.
proof fn mmap_1g_directory_to_unmap_1g_leaf_steps_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Mmap1gDirectory || l is Mmap1gLeaf || l is Mmap1gExit || l is Unmap1gEnter || l is Unmap1gLeaf,
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u),
        map_1g_label(l), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_1g_step_implies_frame(u, u2, l, d);
    map_1g_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    match l {
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step_pre); reveal(mmap_1g_directory_step); },
        StepLabel::Mmap1gLeaf => {
            reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_leaf_step);
            let prog = cur_thread(u, d).syscall_progress->Some_0;
            let r = prog->Mmap1g_range;
            let m = prog->Mmap1g_mapped as int;
            assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len implies mmap_1g_page_unmapped(table_pagetable(u2, d), r.view()[k]) by {
                assert(r.view()[k] != r.view()[m]);
                assert(mmap_1g_page_unmapped(table_pagetable(u, d), r.view()[k]));
            };
        },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step_pre); reveal(mmap_1g_exit_step); },
        StepLabel::Unmap1gEnter { range_1g } => { reveal(unmap_1g_enter_step_pre); reveal(unmap_1g_enter_step); },
        StepLabel::Unmap1gLeaf => {
            reveal(unmap_1g_leaf_step_pre); reveal(unmap_1g_leaf_step);
            let prog = cur_thread(u, d).syscall_progress->Some_0;
            let r = prog->Unmap1g_range;
            let m = prog->Unmap1g_unmapped as int;
            assert forall|k: int| #![trigger r.view()[k]] m + 1 <= k < r.len implies table_pagetable(u2, d).mapping_1g.dom().contains(r.view()[k]) by {
                assert(r.view()[k] != r.view()[m]);
                assert(table_pagetable(u, d).mapping_1g.dom().contains(r.view()[k]));
            };
        },
        _ => {},
    }
    assert(table_present(u, p0) && table_present(u2, p0));
    assert forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 implies table_view(u2, p) == table_view(u, p) && table_maps(u2, p) == table_maps(u, p) by {};
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by { assert(table_view(u2, p) == table_view(u, p)); };
    writer_or_unlocked_implies_windows_free(u, d, p0);
    assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies table_windows(u2, p0)[w] is Unlocked by {
        assert(table_windows(u, p0).dom().contains(w) && table_windows(u2, p0)[w] == table_windows(u, p0)[w]);
    };
    writer_step_implies_locks_consistent_kept(u, u2, d, p0);
    writer_step_implies_vas_kept(u, u2, d, p0);
    writer_step_implies_fill_quota_kept(u, u2, d, p0);
    views_kept_off_writers_implies_fill_quota_2m_kept(u, u2, d, p0);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `map_1g_step_implies_table_invariants_kept` for the labels `Unmap1gTlbFlush`, `Unmap1gFlushed`, `Unmap1gRefund`,
/// `Unmap1gExit`.
proof fn unmap_1g_tlb_flush_to_exit_steps_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Unmap1gTlbFlush || l is Unmap1gFlushed || l is Unmap1gRefund || l is Unmap1gExit,
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u),
        map_1g_label(l), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    map_1g_step_implies_frame(u, u2, l, d);
    map_1g_step_implies_kill_frame(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let p0 = cur_thread(u, d).owning_prc;
    if table_op(u, d) { assert(table_op_holds_locks(u, d) && table_op_shape(u, d) && table_op_vas(u, d)); }
    match l {
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_flush_step_pre); reveal(unmap_1g_record_flush_step); },
        StepLabel::Unmap1gRefund => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_refund_step); reveal(kernel_u_container_quota_1g_increased); },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_exit_step); },
        _ => {},
    }
    assert(table_present(u, p0) && table_present(u2, p0));
    assert forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 implies table_view(u2, p) == table_view(u, p) && table_maps(u2, p) == table_maps(u, p) by {};
    assert forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p0 implies table_maps(u2, p) == table_maps(u, p) by { assert(table_view(u2, p) == table_view(u, p)); };
    writer_or_unlocked_implies_windows_free(u, d, p0);
    assert forall|w: WindowVa| #![trigger table_windows(u2, p0).dom().contains(w)] table_windows(u2, p0).dom().contains(w) implies table_windows(u2, p0)[w] is Unlocked by {
        assert(table_windows(u, p0).dom().contains(w) && table_windows(u2, p0)[w] == table_windows(u, p0)[w]);
    };
    writer_step_implies_locks_consistent_kept(u, u2, d, p0);
    writer_step_implies_vas_kept(u, u2, d, p0);
    writer_step_implies_fill_quota_kept(u, u2, d, p0);
    views_kept_off_writers_implies_fill_quota_2m_kept(u, u2, d, p0);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// A 1G step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and every IOMMU table.
pub proof fn map_1g_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), kill_world_inv(u), new_process_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u),
        map_1g_label(l), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    if l is Mmap1gEnter || l is Mmap1gHide || l is Mmap1gFlush || l is Mmap1gFlushed || l is Mmap1gReclaim {
        mmap_1g_enter_to_reclaim_steps_implies_table_invariants_kept(u, u2, l, d);
    } else if l is Mmap1gDirectory || l is Mmap1gLeaf || l is Mmap1gExit || l is Unmap1gEnter || l is Unmap1gLeaf {
        mmap_1g_directory_to_unmap_1g_leaf_steps_implies_table_invariants_kept(u, u2, l, d);
    } else {
        unmap_1g_tlb_flush_to_exit_steps_implies_table_invariants_kept(u, u2, l, d);
    }
}

/// Never blocked inside a 1G call: while pages remain the leaf step is enabled, since the call holds its table for writing,
/// keeps a 1G quota per page left, and finds the next slot free or mapped; then the unmap flush, and finally the exit step.
pub proof fn table_invariants_implies_map_1g_never_blocked(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), in_map_1g(u, c),
    ensures map_1g_next_pre(u, c),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_exit_step_pre); reveal(unmap_1g_leaf_step_pre); reveal(unmap_1g_flush_step_pre); reveal(unmap_1g_refund_step_pre);
    assert(table_op(u, c));
    assert(table_op_holds_locks(u, c) && table_op_shape(u, c));
    assert(table_op_vas(u, c));
    assert(u.thrd_mp.dom().contains(u.cpu_arr[c as int].current_thrd->Some_0));
    let prog = cur_thread(u, c).syscall_progress->Some_0;
    if prog is Mmap1g && prog->Mmap1g_mapped < prog->Mmap1g_range.len { assert(mmap_1g_page_unmapped(table_pagetable(u, c), prog->Mmap1g_range.view()[prog->Mmap1g_mapped as int])); }
    if prog is Unmap1g && prog->Unmap1g_unmapped < prog->Unmap1g_range.len {
        assert(table_pagetable(u, c).mapping_1g.dom().contains(prog->Unmap1g_range.view()[prog->Unmap1g_unmapped as int]));
    }
}
} // verus!
