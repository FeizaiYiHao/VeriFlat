//! The pager's `share_caller_4k` (SystemCalls.md §11d). A pager shares 4K pages of its own process into the process of the
//! thread that page-faulted to it. The read attempt enters directly: it write-holds its cpu, its running thread and the
//! recorded caller, read-holds both page tables, and write-holds the 2M windows of both ranges. The fill attempt first holds
//! the cpu, the thread and the caller (the held state is the one `mmap_4k`'s hold step leaves, so a held cpu is inside
//! `mmap_4k` for `in_world` and can always release), then enters with the caller's table write-held, installs directory
//! pages charged to the caller, and downgrades; both attempts then share one leaf per page and exit. The share steps are
//! `Share4kDirectory` and `Share4kLeaf` with origin `ShareCaller4k`; the world routes them here by the acting cpu's origin
//! (`share_caller_step`).
//!
//! A pager's table facts are part of `sharer_holds_tables` (`downgrader_fill_ok`): it has shared at most its range, nothing
//! while it write-holds the caller's table, and while it write-holds that table it finds every target window or has 4K
//! quota of the caller left; reading it, it finds every target window. Its caller records no progress
//! (`share_caller_holds`). One restriction closes a U gap: `share_directory_room` (G26, on a step and its successor,
//! `u_gaps.md`). The former `pager_caller_idle` (G27) is gone: the fill-enter and release pres state the caller's facts
//! (4d71bd1b).
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::fill_quota::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::family_kill::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_new_container::*;
use crate::family_exit::*;
use crate::family_map_2m::*;
use crate::run_queue::*;
use crate::family_iommu::*;
use crate::family_unmap_caller::*;
use crate::family_ipc_endpoint::*;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::share_mapping_4k_spec::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_share_caller_4k_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::mmap_2m_page_unmapped;

verus! {
pub open spec fn share_caller_label(l: StepLabel) -> bool {
    l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease
}

/// A step of the pager family: one of its own labels, or a directory or leaf step of a cpu inside `share_caller_4k`.
pub open spec fn share_caller_step(u: KernelU, l: StepLabel, d: CpuId) -> bool {
    share_caller_label(l) || (l is Share4kDirectory || l is Share4kLeaf) && pager_sharer(u, d)
}

/// `c` is inside `share_caller_4k` past its enter step.
pub open spec fn in_share_caller(u: KernelU, c: CpuId) -> bool { pager_sharer(u, c) }

/// The recorded caller of pager `c` records no progress.
pub open spec fn share_caller_holds(u: KernelU, c: CpuId) -> bool { u.thrd_mp[cur_thread(u, c).caller->Some_0].syscall_progress is None }

/// Every cpu inside `share_caller_4k` has what `share_caller_holds` says.
pub open spec fn share_callers_hold(u: KernelU) -> bool { forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_share_caller(u, c) ==> share_caller_holds(u, c) }

/// Restriction `share_directory_room` (G26, `u_gaps.md`), on a step and its successor: a directory step of a pager or a pages
/// rendezvous that leaves a 2M window of its target range missing leaves its payer 4K quota. U's directory step needs one
/// quota and states neither that a window is missing nor that the page it installs leads to one.
pub open spec fn share_directory_room(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId) -> bool {
    l is Share4kDirectory && sharer_downgrades(u, d) && !pagetable_range_windows_exist(table_windows(u2, sharer_child(u, d)->Some_0), sharer_target_range(u, d))
        ==> u2.thrd_mp[sharer_payer(u, d)].quota_4k > 0
}

/// The recorded caller of `d`'s running thread waits for its reply after a page fault and records no progress.
pub open spec fn pager_caller_ok(u: KernelU, d: CpuId) -> bool {
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let f = u.thrd_mp[tp].caller->Some_0;
    &&& u.thrd_mp[tp].caller is Some && u.thrd_mp.dom().contains(f) && f != tp
    &&& u.thrd_mp[f].state == (ThreadState::WAITING_REPLY { in_interrupt: true })
    &&& u.thrd_mp[f].syscall_progress is None
}

/// Some step of `c` inside `share_caller_4k` is enabled.
pub open spec fn share_caller_next_pre(u: KernelU, c: CpuId) -> bool {
    share_4k_directory_step_pre(u, c) || share_caller_4k_downgrade_step_pre(u, c) || share_4k_leaf_step_pre(u, c) || share_caller_4k_exit_step_pre(u, c)
}

/// One call with its arguments.
pub ghost struct ShareCallerCall { pub source_va: VAddr, pub target_va: VAddr, pub range: usize }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: a success trace entering to read or to fill,
/// the hold-and-release failure trace, or nothing.
pub open spec fn share_caller_call_trace_ok(call: ShareCallerCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    ||| t.len() == 0
    ||| share_caller_4k_syscall_trace(t, c, call.source_va, call.target_va, call.range, Map4kPhase::Read)
    ||| share_caller_4k_syscall_trace(t, c, call.source_va, call.target_va, call.range, Map4kPhase::Fill)
    ||| share_caller_4k_syscall_failure_trace(t, c, call.source_va, call.target_va, call.range)
}

/// Hold, enter, one leaf and up to three directory pages per page, a downgrade, and exit.
pub open spec fn share_caller_call_bound(call: ShareCallerCall) -> nat { 4 * call.range as nat + 4 }

pub proof fn share_caller_call_trace_ok_implies_len_bounded(call: ShareCallerCall, t: Seq<KernelStep>, c: CpuId)
    requires share_caller_call_trace_ok(call, t, c),
    ensures t.len() <= share_caller_call_bound(call),
{ reveal(share_caller_4k_syscall_trace); reveal(share_caller_4k_syscall_failure_trace); }

/// A process-creation step whose share steps are not those of a pager, a pages transfer, or a container creation is taken
/// by none of them.
pub proof fn new_process_step_implies_not_downgrader(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        new_process_label(l), !((l is Share4kDirectory || l is Share4kLeaf) && sharer_downgrades(u, d)),
        !((l is Share4kDirectory || l is Share4kLeaf) && in_new_container(u, d)), labeled_step(l, u, u2, d),
    ensures !sharer_downgrades(u, d), !in_new_container(u, d),
{
    match l {
        StepLabel::NewProcessEnter { range, regs, uses_fp, endpoint_index, with_iommu } => { reveal(new_process_enter_step_pre); },
        StepLabel::NewProcessSharePcidEnter { range, regs, uses_fp } => { reveal(new_process_share_pcid_enter_step_pre); },
        StepLabel::NewProcessPublish => { reveal(new_process_publish_step_pre); },
        StepLabel::NewProcessFinish => { reveal(new_process_exit_step_pre); },
        _ => {},
    }
}

/// The facts of the caller every pager family step starts from.
pub proof fn share_caller_step_implies_caller_known(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        pager_caller_ok(u, d), index_valid(NUM_CPUS, d), u.cpu_arr[d as int].current_thrd is Some,
        u.thrd_mp.dom().contains(u.cpu_arr[d as int].current_thrd->Some_0),
        cur_thread(u, d).state == (ThreadState::RUNNING { cpu_id: d }),
        u.cpu_arr[d as int].current_prc == Some(cur_thread(u, d).owning_prc),
{
    reveal(kernel_u_cpu_ownership_wf);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    match l {
        StepLabel::ShareCaller4kHold { source_range, target_range } => {
            reveal(share_caller_4k_hold_step_pre);
            assert(thread_wf_at(u.thrd_mp[u.thrd_mp[tp].caller->Some_0]));
        },
        StepLabel::ShareCaller4kEnter { source_range, target_range, phase } => {
            reveal(share_caller_4k_enter_step_pre);
            assert(thread_wf_at(u.thrd_mp[u.thrd_mp[tp].caller->Some_0]));
        },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); reveal(share_4k_locked); },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); },
        _ => {},
    }
    assert(u.thrd_mp.dom().contains(tp));
    if pager_sharer(u, d) {
        assert(sharer_holds_tables(u, d) && share_caller_holds(u, d));
    }
}

/// `share_caller_step_implies_frame` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`, `ShareCaller4kDowngrade`,
/// `ShareCaller4kExit`.
proof fn share_caller_4k_hold_to_exit_steps_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        u2.ctn_mp == u.ctn_mp, u2.edp_mp == u.edp_mp, u2.cpu_arr.len() == u.cpu_arr.len(),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(),
        cpu_outside(u, d) || in_mmap_4k(u, d) || in_share_caller(u, d), cpu_outside(u2, d) || in_mmap_4k(u2, d) || in_share_caller(u2, d),
        !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_caller_known(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let f = cur_thread(u, d).caller->Some_0;
    match l {
        StepLabel::ShareCaller4kHold { source_range, target_range } => { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); },
        StepLabel::ShareCaller4kEnter { source_range, target_range, phase } => { reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(f)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// `share_caller_step_implies_frame` for the labels `ShareCaller4kRelease`, `Share4kDirectory`, `Share4kLeaf`.
proof fn share_caller_4k_release_to_share_4k_leaf_steps_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ShareCaller4kRelease || l is Share4kDirectory || l is Share4kLeaf,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        u2.ctn_mp == u.ctn_mp, u2.edp_mp == u.edp_mp, u2.cpu_arr.len() == u.cpu_arr.len(),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(),
        cpu_outside(u, d) || in_mmap_4k(u, d) || in_share_caller(u, d), cpu_outside(u2, d) || in_mmap_4k(u2, d) || in_share_caller(u2, d),
        !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_caller_known(u, u2, l, d);
    let ud = u.cpu_arr[d as int];
    let f = cur_thread(u, d).caller->Some_0;
    match l {
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && (ux.current_thrd == ud.current_thrd || ux.current_thrd == Some(f)) {
            assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x }));
        }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); };
}

/// A pager family step of `d` keeps every other cpu and every object lock, and `d` is outside, held, or inside the call
/// before and after it.
pub proof fn share_caller_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d), object_locks_same(u, u2),
        u2.ctn_mp == u.ctn_mp, u2.edp_mp == u.edp_mp, u2.cpu_arr.len() == u.cpu_arr.len(),
        u2.prc_mp.dom() == u.prc_mp.dom(), u2.thrd_mp.dom() == u.thrd_mp.dom(),
        cpu_outside(u, d) || in_mmap_4k(u, d) || in_share_caller(u, d), cpu_outside(u2, d) || in_mmap_4k(u2, d) || in_share_caller(u2, d),
        !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !in_iommu(u2, d), !in_unmap_caller(u2, d), !in_ipc_endpoint(u2, d),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit {
        share_caller_4k_hold_to_exit_steps_implies_frame(u, u2, l, d);
    } else {
        share_caller_4k_release_to_share_4k_leaf_steps_implies_frame(u, u2, l, d);
    }
}

/// `share_caller_step_implies_kill_frame` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`, `ShareCaller4kDowngrade`.
proof fn share_caller_4k_hold_to_downgrade_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    match l {
        StepLabel::ShareCaller4kHold { source_range, target_range } => { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); },
        StepLabel::ShareCaller4kEnter { source_range, target_range, phase } => { reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `share_caller_step_implies_kill_frame` for the labels `ShareCaller4kExit`, `ShareCaller4kRelease`.
proof fn share_caller_4k_exit_to_release_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ShareCaller4kExit || l is ShareCaller4kRelease,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    match l {
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// `share_caller_step_implies_kill_frame` for the labels `Share4kDirectory`, `Share4kLeaf`.
proof fn share_4k_directory_to_leaf_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kDirectory || l is Share4kLeaf,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    match l {
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {};
}

/// A pager family step keeps the kill frame: it changes its own cpu and thread, the lock and quota of its caller, the page
/// table of its own process, and, by `caller_table_changed`, the page table of the caller's process.
pub proof fn share_caller_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade {
        share_caller_4k_hold_to_downgrade_steps_implies_kill_frame(u, u2, l, d);
    } else if l is ShareCaller4kExit || l is ShareCaller4kRelease {
        share_caller_4k_exit_to_release_steps_implies_kill_frame(u, u2, l, d);
    } else {
        share_4k_directory_to_leaf_steps_implies_kill_frame(u, u2, l, d);
    }
}

/// A kill frame of a step of `d` that keeps the container map's domain keeps what the status of every other cpu reads beyond
/// its own entry: `thread_kept` keeps every thread another cpu write-holds, `containers_kept` every kept container's root
/// process.
pub proof fn kill_frame_and_containers_dom_same_implies_holder_refs_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_frame(u, u2, d), u2.ctn_mp.dom() == u.ctn_mp.dom(),
    ensures holder_refs_kept(u, u2, d),
{
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].lock_state is WriteLocked
        && u.thrd_mp[t].lock_state->WriteLocked_writer != d && !(u.thrd_mp[t].state is RUNNING)
        implies u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].lock_state == u.thrd_mp[t].lock_state && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc
            && u2.thrd_mp[t].state == u.thrd_mp[t].state && u2.thrd_mp[t].quota_4k == u.thrd_mp[t].quota_4k by {
        assert(u2.thrd_mp.dom().contains(t) && thread_kept(u, u2, d, t));
    };
}

/// A pager family step keeps what the status of every other cpu reads beyond its own entry: its kill frame keeps every
/// thread another cpu write-holds, and it keeps every container.
pub proof fn share_caller_step_implies_holder_refs_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures holder_refs_kept(u, u2, d),
{
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_kill_frame(u, u2, l, d);
    kill_frame_and_containers_dom_same_implies_holder_refs_kept(u, u2, d);
}

/// A step with a pager label touches no run queue and no cpu's running thread; it changes only locks of threads, and page
/// tables. Its share steps are `new_process_label` steps, which `run_steps` handles for every origin.
pub proof fn share_caller_label_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), share_caller_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ShareCaller4kHold { source_range, target_range } => { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); },
        StepLabel::ShareCaller4kEnter { source_range, target_range, phase } => { reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); },
        _ => {},
    }
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u.thrd_mp.dom().contains(x)
        implies u2.thrd_mp.dom().contains(x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].being_killed == u.thrd_mp[x].being_killed
            && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn && u2.thrd_mp[x].last_cpu == u.thrd_mp[x].last_cpu by {};
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
        implies waiting(u, x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn by {
        assert(u2.thrd_mp.dom().contains(x));
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by { assert(u2.thrd_mp[x].state == u.thrd_mp[x].state); };
}

/// `share_caller_step_implies_own_holds` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`, `ShareCaller4kDowngrade`,
/// `ShareCaller4kExit`.
proof fn share_caller_4k_hold_to_exit_steps_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures in_share_caller(u2, d) ==> share_caller_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_caller_known(u, u2, l, d);
    match l {
        StepLabel::ShareCaller4kHold { source_range, target_range } => { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); },
        StepLabel::ShareCaller4kEnter { source_range, target_range, phase } => { reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); },
        _ => {},
    }
}

/// `share_caller_step_implies_own_holds` for the labels `ShareCaller4kRelease`, `Share4kDirectory`, `Share4kLeaf`.
proof fn share_caller_4k_release_to_4k_leaf_steps_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ShareCaller4kRelease || l is Share4kDirectory || l is Share4kLeaf,
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures in_share_caller(u2, d) ==> share_caller_holds(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    share_caller_step_implies_caller_known(u, u2, l, d);
    match l {
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
}

/// After a pager family step `d`'s caller, if `d` is inside, records no progress.
pub proof fn share_caller_step_implies_own_holds(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), share_callers_hold(u), share_caller_step(u, l, d),
        labeled_step(l, u, u2, d),
    ensures in_share_caller(u2, d) ==> share_caller_holds(u2, d),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit {
        share_caller_4k_hold_to_exit_steps_implies_own_holds(u, u2, l, d);
    } else {
        share_caller_4k_release_to_4k_leaf_steps_implies_own_holds(u, u2, l, d);
    }
}

/// A step that keeps every other cpu and every thread another cpu write-holds in its progress, after which `d` has what it
/// needs inside `share_caller_4k`, keeps `share_callers_hold`: a pager write-holds its caller.
pub proof fn frame_implies_share_callers_hold_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        pagetable_locks_consistent(u), share_callers_hold(u), others_kept(u, u2, d),
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && held_by_other(u.thrd_mp[t].lock_state, d)
            ==> u2.thrd_mp[t].owning_ctn == u.thrd_mp[t].owning_ctn && u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress,
        in_share_caller(u2, d) ==> share_caller_holds(u2, d),
    ensures share_callers_hold(u2),
{
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_share_caller(u2, c) implies share_caller_holds(u2, c) by {
        if c != d {
            assert(cpu_kept(u, u2, c));
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int] && cur_thread(u2, c) == cur_thread(u, c));
            assert(in_share_caller(u, c) && share_caller_holds(u, c));
            assert(table_sharer(u, c) && sharer_holds_tables(u, c));
            let f = cur_thread(u, c).caller->Some_0;
            assert(u2.thrd_mp[f].syscall_progress == u.thrd_mp[f].syscall_progress);
        }
    };
}

/// The step of `d` that makes it a downgrading sharer (a pager's enter step, a pages rendezvous locking its tables), which
/// read-holds its source table `p0` and reads or (`write`) write-holds the table `p1` it shares into, write-holding, if it holds
/// windows, the free existing 2M windows of `rs` in `p0` and of `rt` in `p1`, keeps pagetable lock consistency.
pub proof fn pager_enter_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr, p1: RwLockProcessPtr, rs: VaRange4k, rt: VaRange4k,
    write: bool)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), !table_killer(u, d), !table_op(u, d), !table_sharer(u, d), !table_op(u2, d),
        !table_killer(u2, d), sharer_downgrades(u2, d), table_proc(u2, d) == p0, sharer_child(u2, d) == Some(p1), table_range(u2, d) == rs,
        sharer_target_range(u2, d) == rt, p0 != p1, rs.wf(), rs.len > 0, rt.wf(), rt.len == rs.len, cpu_refs_held(u2, d), downgrader_fill_ok(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 && p != p1 ==> table_view(u2, p) == table_view(u, p),
        table_present(u, p0), table_present(u2, p0), table_present(u, p1), table_present(u2, p1),
        !(table_lock(u, p0) is WriteLocked), table_lock(u2, p0) == table_lock(u, p0).with_reader(d),
        write ==> table_lock(u, p1) is Unlocked && table_lock(u2, p1) == (LockStateU::WriteLocked { writer: d }),
        !write ==> !(table_lock(u, p1) is WriteLocked) && table_lock(u2, p1) == table_lock(u, p1).with_reader(d),
        table_windowed(u2, d) ==> pagetable_range_windows_unlocked(table_windows(u, p0), rs) && pagetable_range_windows_unlocked(table_windows(u, p1), rt),
        table_windowed(u2, d) ==> table_windows(u2, p0) == pagetable_window_locks_after_locking_range(table_windows(u, p0), rs, d)
            && table_windows(u2, p1) == pagetable_window_locks_after_locking_range(table_windows(u, p1), rt, d),
        !table_windowed(u2, d) ==> table_windows(u2, p0) == table_windows(u, p0) && table_windows(u2, p1) == table_windows(u, p1),
    ensures pagetable_locks_consistent(u2),
{
    let wd = table_windowed(u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p0 && p != p1 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            let r = if p == p0 { rs } else { rt };
            assert(table_locks_held_by_ops_at(u, p));
            assert forall|x: CpuId| #![trigger table_lock(u2, p).readers().contains(x)] table_lock(u2, p).readers().contains(x) implies reader_ok(u2, p, x) by {
                if x != d {
                    assert(table_lock(u, p).readers().contains(x));
                    assert(other_cpu_unchanged(u, u2, x));
                }
            };
            assert forall|w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)] table_windows(u2, p).dom().contains(w) implies window_held_by_op(u2, p, w) by {
                assert(table_windows(u, p).dom().contains(w));
                if !(wd && va_range_2m_windows(r).contains(w)) {
                    assert(window_held_by_op(u, p, w));
                    if table_windows(u, p)[w] is WriteLocked { assert(other_cpu_unchanged(u, u2, table_windows(u, p)[w]->WriteLocked_writer)); }
                }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_op(u, c) && table_op_holds_locks(u, c));
        let p = table_proc(u, c);
        if p != p0 && p != p1 { assert(table_view(u2, p) == table_view(u, p)); }
        else {
            let r = if p == p0 { rs } else { rt };
            assert(!table_op_writes(u, c));
            assert(table_lock(u, p).readers().contains(c));
            let rc = table_range(u, c);
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if wd && va_range_2m_windows(r).contains(w) { assert(table_windows(u, p)[w] is Unlocked); }
            };
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows_required(u2, c) implies table_windows(u2, p).dom().contains(w) by { assert(va_range_2m_windows(rc).contains(w)); };
        }
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        if c == d {
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, d)).contains(w)] table_windowed(u2, d) && va_range_2m_windows(table_range(u2, d)).contains(w)
                && table_windows(u2, table_proc(u2, d)).dom().contains(w) implies table_windows(u2, table_proc(u2, d))[w] == (LockStateU::WriteLocked { writer: d }) by {};
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, d)).contains(w)] table_windowed(u2, d) && va_range_2m_windows(sharer_target_range(u2, d)).contains(w)
                && table_windows(u2, sharer_child(u2, d)->Some_0).dom().contains(w) implies table_windows(u2, sharer_child(u2, d)->Some_0)[w] == (LockStateU::WriteLocked { writer: d }) by {};
        } else {
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_sharer(u, c) && sharer_holds_tables(u, c));
            let p = table_proc(u, c);
            let rc = table_range(u, c);
            if p != p0 && p != p1 { assert(table_view(u2, p) == table_view(u, p)); }
            else {
                let r = if p == p0 { rs } else { rt };
                assert(table_lock(u, p).readers().contains(c));
                assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                    && table_windows(u2, p).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p)[w] == (LockStateU::WriteLocked { writer: c }) by {
                    assert(va_range_2m_windows(rc).contains(w));
                    if wd && va_range_2m_windows(r).contains(w) { assert(table_windows(u, p)[w] is Unlocked); }
                };
            }
            if sharer_child(u, c) is Some {
                let ch = sharer_child(u, c)->Some_0;
                let rt2 = sharer_target_range(u, c);
                if ch != p0 && ch != p1 { assert(table_view(u2, ch) == table_view(u, ch)); }
                else {
                    let r = if ch == p0 { rs } else { rt };
                    assert(table_lock(u, ch).readers().contains(c));
                    assert(!(table_lock(u2, ch) is WriteLocked));
                    assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                        && table_windows(u2, ch).dom().contains(w) && sharer_downgrades(u2, c) && table_windowed(u2, c)
                        implies table_windows(u2, ch)[w] == (LockStateU::WriteLocked { writer: c }) by {
                        assert(va_range_2m_windows(rt2).contains(w));
                        if wd && va_range_2m_windows(r).contains(w) { assert(table_windows(u, ch)[w] is Unlocked); }
                    };
                    if sharer_downgrades(u, c) && table_windowed(u, c) && table_lock(u, ch).read_held_by(c) {
                        assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                            implies table_windows(u2, ch).dom().contains(w) by { assert(va_range_2m_windows(rt2).contains(w)); };
                    }
                }
            }
        }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// The downgrade step of downgrading sharer `d`, which turns its write hold on the table `p1` it shares into into a read hold,
/// keeps pagetable lock consistency.
pub proof fn pager_downgrade_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p1: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), sharer_downgrades(u, d), table_status_same(u, u2, d), sharer_child(u, d) == Some(p1),
        table_lock(u, p1) == (LockStateU::WriteLocked { writer: d }), table_lock(u2, p1) == table_lock(u, p1).with_reader(d), table_windows(u2, p1) == table_windows(u, p1),
        table_present(u2, p1), forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p1 ==> table_view(u2, p) == table_view(u, p),
        downgrader_fill_ok(u2, d),
    ensures pagetable_locks_consistent(u2),
{
    assert(sharer_holds_tables(u, d));
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p1 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            assert(table_locks_held_by_ops_at(u, p1));
            assert forall|x: CpuId| #![trigger table_lock(u2, p1).readers().contains(x)] table_lock(u2, p1).readers().contains(x) implies reader_ok(u2, p1, x) by {};
            assert forall|w: WindowVa| #![trigger table_windows(u2, p1).dom().contains(w)] table_windows(u2, p1).dom().contains(w) implies window_held_by_op(u2, p1, w) by {
                assert(window_held_by_op(u, p1, w));
                let x = table_windows(u, p1)[w]->WriteLocked_writer;
                if table_windows(u, p1)[w] is WriteLocked && x != d { assert(other_cpu_unchanged(u, u2, x)); }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_op(u, c) && table_op_holds_locks(u, c));
        assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        if c != d {
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_sharer(u, c) && sharer_holds_tables(u, c));
            assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
            if sharer_child(u, c) is Some { assert(table_view(u2, sharer_child(u, c)->Some_0) == table_view(u, sharer_child(u, c)->Some_0)); }
        } else {
            assert(table_view(u2, table_proc(u, d)) == table_view(u, table_proc(u, d)));
        }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// The step of downgrading sharer `d` that releases its tables (a pager's exit, a pages rendezvous unlocking its tables or
/// failing its check), which drops its hold on its source table `p0` and the table `p1` it shares into and, holding windows,
/// the windows of both ranges, keeps pagetable lock consistency.
pub proof fn pager_exit_implies_locks_consistent_kept(u: KernelU, u2: KernelU, d: CpuId, p0: RwLockProcessPtr, p1: RwLockProcessPtr)
    requires
        pagetable_locks_consistent(u), others_unchanged(u, u2, d), sharer_downgrades(u, d), table_proc(u, d) == p0, sharer_child(u, d) == Some(p1),
        !table_sharer(u2, d), !table_op(u2, d), !table_killer(u2, d),
        forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != p0 && p != p1 ==> table_view(u2, p) == table_view(u, p),
        table_present(u2, p0), table_present(u2, p1),
        table_lock(u2, p0) == table_lock(u, p0).without_reader(d), table_lock(u2, p1) == table_lock(u, p1).without_reader(d),
        table_windowed(u, d) ==> table_windows(u2, p0) == pagetable_window_locks_after_unlocking_range(table_windows(u, p0), table_range(u, d))
            && table_windows(u2, p1) == pagetable_window_locks_after_unlocking_range(table_windows(u, p1), sharer_target_range(u, d)),
        !table_windowed(u, d) ==> table_windows(u2, p0) == table_windows(u, p0) && table_windows(u2, p1) == table_windows(u, p1),
    ensures pagetable_locks_consistent(u2),
{
    let wd = table_windowed(u, d);
    assert(sharer_holds_tables(u, d));
    let rd = table_range(u, d);
    let rtd = sharer_target_range(u, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != p0 && p != p1 {
            assert(table_view(u2, p) == table_view(u, p));
            table_view_same_implies_held_by_ops_kept(u, u2, d, p);
        } else {
            let r = if p == p0 { rd } else { rtd };
            let rs = table_lock(u, p).readers();
            assert(table_locks_held_by_ops_at(u, p));
            assert forall|x: CpuId| #![trigger table_lock(u2, p).readers().contains(x)] table_lock(u2, p).readers().contains(x) implies reader_ok(u2, p, x) by {
                assert(rs.contains(x) && x != d);
                assert(table_lock(u, p).readers().contains(x));
                assert(other_cpu_unchanged(u, u2, x));
            };
            assert forall|w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)] table_windows(u2, p).dom().contains(w) implies window_held_by_op(u2, p, w) by {
                assert(table_windows(u, p).dom().contains(w));
                if !(wd && va_range_2m_windows(r).contains(w)) {
                    assert(window_held_by_op(u, p, w));
                    if table_windows(u, p)[w] is WriteLocked { assert(other_cpu_unchanged(u, u2, table_windows(u, p)[w]->WriteLocked_writer)); }
                }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_op(u, c) && table_op_holds_locks(u, c));
        let p = table_proc(u, c);
        if p != p0 && p != p1 {
            assert(table_view(u2, p) == table_view(u, p));
        } else {
            let r = if p == p0 { rd } else { rtd };
            let rs = table_lock(u, p).readers();
            assert(rs.contains(c) && rs.remove(d).contains(c));
            assert(!rs.remove(d).is_empty());
            let rc = table_range(u, c);
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if wd && va_range_2m_windows(r).contains(w) {
                    if p == p0 { assert(table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d })); }
                    else { assert(table_windows(u, p1)[w] == (LockStateU::WriteLocked { writer: d })); }
                }
            };
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows_required(u2, c) implies table_windows(u2, p).dom().contains(w) by { assert(va_range_2m_windows(rc).contains(w)); };
        }
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c) && sharer_holds_tables(u, c));
        let p = table_proc(u, c);
        let rc = table_range(u, c);
        if p != p0 && p != p1 { assert(table_view(u2, p) == table_view(u, p)); }
        else {
            let r = if p == p0 { rd } else { rtd };
            let rs = table_lock(u, p).readers();
            assert(rs.contains(c) && rs.remove(d).contains(c));
            assert(!rs.remove(d).is_empty());
            assert forall|w: WindowVa| #![trigger va_range_2m_windows(table_range(u2, c)).contains(w)] va_range_2m_windows(table_range(u2, c)).contains(w)
                && table_windows(u2, p).dom().contains(w) && table_windowed(u2, c) implies table_windows(u2, p)[w] == (LockStateU::WriteLocked { writer: c }) by {
                assert(va_range_2m_windows(rc).contains(w));
                if wd && va_range_2m_windows(r).contains(w) {
                    if p == p0 { assert(table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d })); }
                    else { assert(table_windows(u, p1)[w] == (LockStateU::WriteLocked { writer: d })); }
                }
            };
        }
        if sharer_child(u, c) is Some {
            let cc = sharer_child(u, c)->Some_0;
            let rt = sharer_target_range(u, c);
            if cc != p0 && cc != p1 { assert(table_view(u2, cc) == table_view(u, cc)); }
            else {
                let r = if cc == p0 { rd } else { rtd };
                let rs = table_lock(u, cc).readers();
                assert(rs.contains(c) && rs.remove(d).contains(c));
                assert(!rs.remove(d).is_empty());
                assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                    && table_windows(u2, cc).dom().contains(w) && sharer_downgrades(u2, c) && table_windowed(u2, c)
                    implies table_windows(u2, cc)[w] == (LockStateU::WriteLocked { writer: c }) by {
                    assert(va_range_2m_windows(rt).contains(w));
                    if wd && va_range_2m_windows(r).contains(w) {
                        if cc == p0 { assert(table_windows(u, p0)[w] == (LockStateU::WriteLocked { writer: d })); }
                        else { assert(table_windows(u, p1)[w] == (LockStateU::WriteLocked { writer: d })); }
                    }
                };
                if sharer_downgrades(u, c) && table_windowed(u, c) && table_lock(u, cc).read_held_by(c) {
                    assert forall|w: WindowVa| #![trigger va_range_2m_windows(sharer_target_range(u2, c)).contains(w)] va_range_2m_windows(sharer_target_range(u2, c)).contains(w)
                        implies table_windows(u2, cc).dom().contains(w) by { assert(va_range_2m_windows(rt).contains(w)); };
                }
            }
        }
        if c != d { other_downgrader_fill_ok_kept(u, u2, c); }
    };
}

/// A leaf step of downgrading sharer `d` maps page `v`, the next page of its target range, into the table `p1` it reads and shares into,
/// and keeps VA progress: another cpu reading `p1` never has `v` in a range it maps or shares into, since both hold its 2M
/// window, and no cpu writes a table `d` reads.
pub proof fn pager_leaf_implies_vas_kept(u: KernelU, u2: KernelU, d: CpuId, p1: RwLockProcessPtr, v: VAddr)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), sharer_downgrades(u, d),
        table_progress(u, d) is Share4k, sharer_child(u, d) == Some(p1),
        table_lock(u, p1).read_held_by(d), sharer_shared(u, d) < sharer_target_range(u, d).len, v == sharer_target_range(u, d).view()[sharer_shared(u, d)],
        !u.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(v),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p1 ==> table_maps(u2, p) == table_maps(u, p),
        u2.prc_mp[p1].pt->Some_0.mapping_2m == u.prc_mp[p1].pt->Some_0.mapping_2m,
        u2.prc_mp[p1].pt->Some_0.mapping_1g == u.prc_mp[p1].pt->Some_0.mapping_1g,
        u2.prc_mp[p1].it == u.prc_mp[p1].it,
        u2.prc_mp[p1].pt->Some_0.mapping_4k.dom() == u.prc_mp[p1].pt->Some_0.mapping_4k.dom().insert(v),
        forall|va: VAddr| #![trigger u2.prc_mp[p1].pt->Some_0.mapping_4k[va]] va != v
            ==> u2.prc_mp[p1].pt->Some_0.mapping_4k[va] == u.prc_mp[p1].pt->Some_0.mapping_4k[va],
        !table_op(u2, d), table_sharer(u2, d) ==> sharer_vas(u2, d),
    ensures table_ops_vas(u2),
{
    assert(sharer_holds_tables(u, d));
    let rtd = sharer_target_range(u, d);
    va_range_2m_windows_contains_window_of_first_n_pages(rtd, rtd.len as int);
    assert(va_range_2m_windows(rtd).contains(window_of(v)));
    assert(table_windows(u, p1).dom().contains(window_of(v)));
    assert(table_windows(u, p1)[window_of(v)] == (LockStateU::WriteLocked { writer: d }));
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        if c != d {
            assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
            assert(other_cpu_unchanged(u, u2, c));
            assert(table_sharer(u, c));
            assert(sharer_vas(u, c) && sharer_holds_tables(u, c));
            let p = table_proc(u, c);
            let rc = table_range(u, c);
            if p != p1 { assert(table_maps(u2, p) == table_maps(u, p)); }
            assert forall|k: int| #![trigger rc.view()[k]] sharer_shared(u2, c) <= k < rc.len && !(table_progress(u2, c) is IpcPages)
                implies table_mapping(u2, c).dom().contains(rc.view()[k]) by { assert(table_mapping(u, c).dom().contains(rc.view()[k])); };
            if sharer_child(u, c) is Some {
                let ch = sharer_child(u, c)->Some_0;
                let rt = sharer_target_range(u, c);
                if ch != p1 { assert(table_maps(u2, ch) == table_maps(u, ch)); }
                else if !(table_progress(u, c) is IpcPages) {
                    assert(table_lock(u, p1).read_held_by(c));
                    assert(sharer_downgrades(u, c) && table_windowed(u, c));
                    va_range_2m_windows_contains_window_of_first_n_pages(rt, rt.len as int);
                    assert forall|k: int| #![trigger rt.view()[k]] 0 <= k < rt.len implies rt.view()[k] != v by {
                        if rt.view()[k] == v { assert(va_range_2m_windows(rt).contains(window_of(v))); }
                    };
                    assert forall|k: int| #![trigger rt.view()[k]] sharer_shared(u2, c) <= k < rc.len && !(table_progress(u2, c) is IpcPages)
                        implies !u2.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                        assert(!u.prc_mp[ch].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]));
                    };
                }
            }
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        assert(c != d);
        leaf_into_read_table_implies_other_op_vas_kept(u, u2, d, p1, v, c);
    };
}

/// A leaf step of downgrading sharer `d` mapping `v` into `p1`, whose window it holds, keeps the VA progress of another table
/// op `c`.
proof fn leaf_into_read_table_implies_other_op_vas_kept(u: KernelU, u2: KernelU, d: CpuId, p1: RwLockProcessPtr, v: VAddr, c: CpuId)
    requires
        pagetable_locks_consistent(u), table_ops_vas(u), others_slices_same(u, u2, d), others_unchanged(u, u2, d), c != d, table_op(u2, c),
        table_lock(u, p1).read_held_by(d), table_windows(u, p1).dom().contains(window_of(v)), table_windows(u, p1)[window_of(v)] == (LockStateU::WriteLocked { writer: d }),
        forall|p: RwLockProcessPtr| #![trigger table_maps(u2, p)] p != p1 ==> table_maps(u2, p) == table_maps(u, p),
        u2.prc_mp[p1].pt->Some_0.mapping_2m == u.prc_mp[p1].pt->Some_0.mapping_2m,
        u2.prc_mp[p1].pt->Some_0.mapping_1g == u.prc_mp[p1].pt->Some_0.mapping_1g,
        u2.prc_mp[p1].it == u.prc_mp[p1].it,
        u2.prc_mp[p1].pt->Some_0.mapping_4k.dom() == u.prc_mp[p1].pt->Some_0.mapping_4k.dom().insert(v),
        forall|va: VAddr| #![trigger u2.prc_mp[p1].pt->Some_0.mapping_4k[va]] va != v
            ==> u2.prc_mp[p1].pt->Some_0.mapping_4k[va] == u.prc_mp[p1].pt->Some_0.mapping_4k[va],
    ensures table_op_vas(u2, c),
{
    assert(u2.cpu_arr[c as int] == u.cpu_arr[c as int]);
    assert(other_cpu_unchanged(u, u2, c));
    assert(table_op(u, c));
    assert(table_op_vas(u, c));
    assert(table_op_holds_locks(u, c));
    assert(table_op_shape(u, c));
    if table_proc(u, c) != p1 { assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c))); }
    else {
        assert(!table_op_writes(u, c));
        let rc = table_range(u, c);
        va_range_2m_windows_contains_window_of_first_n_pages(rc, rc.len as int);
        assert forall|k: int| #![trigger rc.view()[k]] 0 <= k < rc.len && table_windowed(u, c) implies rc.view()[k] != v by {
            if rc.view()[k] == v { assert(va_range_2m_windows(rc).contains(window_of(v))); }
        };
        assert(table_progress(u2, c) == table_progress(u, c) && table_proc(u2, c) == p1);
        table_op_vas_kept_off_page(u, u2, c, p1, v, true);
    }
}

/// `share_caller_enter_exit_implies_locks_and_vas_kept` for the label `ShareCaller4kEnter`.
proof fn share_caller_4k_enter_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), share_callers_hold(u),
        share_caller_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is ShareCaller4kEnter,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    share_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let f = cur_thread(u, d).caller->Some_0;
    let p0 = cur_thread(u, d).owning_prc;
    let p1 = u.thrd_mp[f].owning_prc;
    assert(u.thrd_mp.dom().contains(tp) && u.thrd_mp.dom().contains(f));
    if pager_sharer(u, d) {
        assert(sharer_holds_tables(u, d) && sharer_vas(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); reveal(share_caller_4k_check_result);
    let source_range = l->ShareCaller4kEnter_source_range;
    let target_range = l->ShareCaller4kEnter_target_range;
    let phase = l->ShareCaller4kEnter_phase;
    assert(p0 != p1);
    assert(table_proc(u2, d) == p0 && sharer_child(u2, d) == Some(p1));
    assert(table_range(u2, d) == source_range && sharer_target_range(u2, d) == target_range);
    assert(downgrader_fill_ok(u2, d));
    pager_enter_implies_locks_consistent_kept(u, u2, d, p0, p1, source_range, target_range, phase is Fill);
    let st = u.prc_mp[p0].pt->Some_0;
    let tt = u.prc_mp[p1].pt->Some_0;
    assert forall|k: int| #![trigger source_range.view()[k]] 0 <= k < source_range.len implies table_mapping(u2, d).dom().contains(source_range.view()[k]) by {
        assert(st.mapping_4k.dom().contains(source_range.view()[k]));
    };
    assert forall|k: int| #![trigger target_range.view()[k]] 0 <= k < source_range.len
        implies !u2.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(target_range.view()[k]) by {
        assert(!tt.mapping_4k.dom().contains(target_range.view()[k]));
    };
    assert(sharer_vas(u2, d));
    table_mappings_same_implies_vas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `share_caller_enter_exit_implies_locks_and_vas_kept` for the label `ShareCaller4kDowngrade`.
proof fn share_caller_4k_downgrade_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), share_callers_hold(u),
        share_caller_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is ShareCaller4kDowngrade,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    share_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let f = cur_thread(u, d).caller->Some_0;
    let p0 = cur_thread(u, d).owning_prc;
    let p1 = u.thrd_mp[f].owning_prc;
    assert(u.thrd_mp.dom().contains(tp) && u.thrd_mp.dom().contains(f));
    if pager_sharer(u, d) {
        assert(sharer_holds_tables(u, d) && sharer_vas(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step);
    assert(downgrader_fill_ok(u2, d));
    pager_downgrade_implies_locks_consistent_kept(u, u2, d, p1);
    table_mappings_same_implies_vas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// `share_caller_enter_exit_implies_locks_and_vas_kept` for the label `ShareCaller4kExit`.
proof fn share_caller_4k_exit_step_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), share_callers_hold(u),
        share_caller_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is ShareCaller4kExit,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    share_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let f = cur_thread(u, d).caller->Some_0;
    let p0 = cur_thread(u, d).owning_prc;
    let p1 = u.thrd_mp[f].owning_prc;
    assert(u.thrd_mp.dom().contains(tp) && u.thrd_mp.dom().contains(f));
    if pager_sharer(u, d) {
        assert(sharer_holds_tables(u, d) && sharer_vas(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step);
    pager_exit_implies_locks_consistent_kept(u, u2, d, p0, p1);
    table_mappings_same_implies_vas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// The enter, downgrade, and exit steps of a pager keep pagetable lock consistency and VA progress. One label at a time.
proof fn share_caller_enter_exit_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), share_callers_hold(u),
        share_caller_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    if l is ShareCaller4kEnter { share_caller_4k_enter_step_implies_locks_and_vas_kept(u, u2, l, d); }
    else if l is ShareCaller4kDowngrade { share_caller_4k_downgrade_step_implies_locks_and_vas_kept(u, u2, l, d); }
    else { share_caller_4k_exit_step_implies_locks_and_vas_kept(u, u2, l, d); }
}
/// The directory and leaf steps of a pager keep pagetable lock consistency and VA progress.
proof fn share_caller_share_steps_implies_locks_and_vas_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), share_callers_hold(u),
        share_caller_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
        l is Share4kDirectory || l is Share4kLeaf,
    ensures
        pagetable_locks_consistent(u2), table_ops_vas(u2),
        forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
            ==> table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    share_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let f = cur_thread(u, d).caller->Some_0;
    let p0 = cur_thread(u, d).owning_prc;
    let p1 = u.thrd_mp[f].owning_prc;
    assert(u.thrd_mp.dom().contains(tp) && u.thrd_mp.dom().contains(f));
    if pager_sharer(u, d) {
        assert(sharer_holds_tables(u, d) && sharer_vas(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    match l {
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
            let old_w = table_windows(u, p1);
            let new_w = table_windows(u2, p1);
            if cur_thread(u2, d).syscall_progress->Some_0->Share4k_directory is L3 {
                assert(!new_w.dom().subset_of(old_w.dom()));
                let w0 = choose|w0: WindowVa| new_w.dom().contains(w0) && !old_w.dom().contains(w0);
                assert(new_w == pagetable_window_locks_after_new_l2_page(old_w, spec_v2l4index(w0.va), spec_v2l3index(w0.va), sharer_target_range(u, d), d));
            }
            assert(old_w.dom().subset_of(new_w.dom()));
            let rt = sharer_target_range(u, d);
            assert(sharer_payer(u2, d) == sharer_payer(u, d));
            assert(downgrader_fill_ok(u2, d));
            assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
                && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())) by {};
            assert forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
                table_present(u2, p) && table_windows(u2, p).dom().contains(w) implies window_kept_or_new(u, u2, d, p, w) by {};
            table_frame_implies_locks_consistent_kept(u, u2, d);
            assert(sharer_vas(u2, d)) by {
                assert(table_maps(u2, p0) == table_maps(u, p0) && table_maps(u2, p1) == table_maps(u, p1));
            };
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::Share4kLeaf => {
            reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
            let rs = table_range(u, d);
            let rt = sharer_target_range(u, d);
            let m = sharer_shared(u, d);
            assert(downgrader_fill_ok(u2, d));
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            assert(sharer_vas(u2, d)) by {
                assert(table_maps(u2, p0) == table_maps(u, p0));
                assert forall|k: int| #![trigger rt.view()[k]] m + 1 <= k < rs.len implies !u2.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(rt.view()[k]) by {
                    assert(rt.view()[k] != rt.view()[m]);
                };
            };
            pager_leaf_implies_vas_kept(u, u2, d, p1, rt.view()[m]);
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// Every pager family step keeps pagetable lock consistency, the VA progress of every cpu inside, both fill quotas, and every
/// IOMMU table.
pub proof fn share_caller_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), share_callers_hold(u),
        share_caller_step(u, l, d), share_directory_room(u, u2, l, d), labeled_step(l, u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    share_caller_step_implies_frame(u, u2, l, d);
    share_caller_step_implies_caller_known(u, u2, l, d);
    share_caller_step_implies_holder_refs_kept(u, u2, l, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let tp = u.cpu_arr[d as int].current_thrd->Some_0;
    let f = cur_thread(u, d).caller->Some_0;
    let p0 = cur_thread(u, d).owning_prc;
    let p1 = u.thrd_mp[f].owning_prc;
    assert(u.thrd_mp.dom().contains(tp) && u.thrd_mp.dom().contains(f));
    if pager_sharer(u, d) {
        assert(sharer_holds_tables(u, d) && sharer_vas(u, d));
        assert(table_proc(u, d) == p0 && sharer_child(u, d) == Some(p1));
    }
    match l {
        StepLabel::ShareCaller4kHold { source_range, target_range } => {
            reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::ShareCaller4kRelease => {
            reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step);
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            table_mappings_same_implies_vas_kept(u, u2, d);
        },
        StepLabel::ShareCaller4kEnter { .. } | StepLabel::ShareCaller4kDowngrade | StepLabel::ShareCaller4kExit => {
            share_caller_enter_exit_implies_locks_and_vas_kept(u, u2, l, d);
        },
        StepLabel::Share4kDirectory | StepLabel::Share4kLeaf => { share_caller_share_steps_implies_locks_and_vas_kept(u, u2, l, d); },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] #![trigger table_windows(u2, p)] table_present(u, p)
        implies table_present(u2, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom()) by {
        assert(table_view(u2, p).0 == table_present(u2, p));
    };
    windows_grown_implies_fill_quotas_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p)
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it == u.prc_mp[p].it by {};
}

/// Never blocked inside `share_caller_4k`: write-holding the caller's table the pager downgrades once every target window is
/// in place and installs a directory page otherwise; reading it, it shares the next page while pages remain and exits once
/// every page is shared.
pub proof fn invariants_implies_share_caller_never_blocked(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), kill_world_inv(u), in_share_caller(u, c),
    ensures share_caller_next_pre(u, c),
{
    progress_cpu_self_held(u, c);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf);
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_pre_at); reveal(share_caller_4k_downgrade_step_pre);
    reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); reveal(share_caller_4k_exit_step_pre);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
    assert(sharer_holds_tables(u, c) && sharer_vas(u, c));
    let tp = u.cpu_arr[c as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(tp));
    assert(thread_wf_at(u.thrd_mp[tp]));
    let f = cur_thread(u, c).caller->Some_0;
    assert(u.thrd_mp.dom().contains(f));
    let p0 = table_proc(u, c);
    let p1 = pager_target(u, c);
    assert(u.prc_mp[p1].owning_ctn == u.thrd_mp[f].owning_ctn);
    let prog = table_progress(u, c);
    if table_lock(u, p1) is WriteLocked {
        assert(table_lock(u, p1) == (LockStateU::WriteLocked { writer: c }));
    } else {
        let m = prog->Share4k_shared as int;
        if m < prog->Share4k_source_range.len {
            assert(table_mapping(u, c).dom().contains(prog->Share4k_source_range.view()[m]));
            assert(!u.prc_mp[p1].pt->Some_0.mapping_4k.dom().contains(prog->Share4k_target_range.view()[m]));
        }
    }
}
} // verus!
