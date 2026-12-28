//! The kill, exit, and container-kill steps that touch no run queue: each has the scheduling frame and the cpu frame (used by
//! `run_steps`).
use vstd::prelude::*;
use crate::*;
use crate::run_queue::*;
use crate::family_new_thread::*;
use crate::family_kill::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::reclaim::*;
use crate::kill_own::kill_reclaim_label_implies_reclaim_step;
use crate::exit_own::exit_finish_root_implies_held;
use veriflat_map_4k::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use crate::family_new_container::*;

verus! {
/// A reclaim step that wakes no caller touches no run queue: it changes killed threads, makes a dangling thread killed, or
/// removes a killed thread.
pub(crate) proof fn reclaim_not_woken_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessDescriptorDropped || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessDanglingReclaimed
            || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_killed_thread_reclaim_step);
    kill_reclaim_label_implies_reclaim_step(u, u2, l, d);
    reclaim_step_not_woken_implies_frames(u, u2, d);
    assert(u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d })) by { reveal(kill_process_middle_step_pre); };
    reclaim_frames_implies_sched_frame(u, u2, l, d);
}

/// A step with the reclaim frame that wakes no caller touches no run queue.
proof fn reclaim_frames_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), reclaim_frame(u, u2, d), reclaim_wakes_none(u, u2), u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d }),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reclaim_frame_implies_progress_and_running_kept(u, u2, d);
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING
        && u.thrd_mp[t].state->RUNNING_cpu_id != d && u2.thrd_mp.dom().contains(t) implies u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress by {
        reveal(kernel_u_cpu_ownership_wf);
        if index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd == Some(t) { assert(u.thrd_mp[t].state == (ThreadState::RUNNING { cpu_id: d })); }
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress by {
        assert(reclaim_thread_kept(u, u2, d, t));
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
        implies waiting(u, x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn by {
        assert(u2.thrd_mp[x].state is SCHEDULED);
    };
    assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by {
        if u2.thrd_mp.dom().contains(x) { assert(reclaim_thread_kept(u, u2, d, x)); }
    };
    assert forall|x: RwLockThreadPtr| #![trigger u2.thrd_mp[x]] u2.thrd_mp.dom().contains(x)
        implies u.thrd_mp.dom().contains(x) && u2.thrd_mp[x].last_cpu == u.thrd_mp[x].last_cpu || index_valid(NUM_CPUS, u2.thrd_mp[x].last_cpu) by {
        assert(reclaim_thread_kept(u, u2, d, x));
    };
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
}

/// The mark step changes only the victim's cpu, which it write-locks and marks.
proof fn kill_mark_cpu_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is KillProcessMarkCpu, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kill_process_mark_running_victim_cpu_step); reveal(kill_process_middle_step_pre);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_running_thread_cpu_wf);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    let r = u.thrd_mp[v].state->RUNNING_cpu_id;
    assert(u.cpu_arr[r as int].state is Running);
    assert(u2.cpu_arr[r as int].lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u2.thrd_mp == u.thrd_mp && u2.ctn_mp == u.ctn_mp && u2.prc_mp == u.prc_mp);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != r implies u2.cpu_arr[c as int] == u.cpu_arr[c as int] by {};
}

/// The cpu-to-idle step changes the victim's cpu, which it releases unmarked and idle, and kills the victim.
proof fn kill_cpu_to_idle_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is KillProcessCpuToIdle, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kill_process_kill_running_victim_step); reveal(kill_process_middle_step_pre);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_running_thread_cpu_wf);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    let r = u.thrd_mp[v].state->RUNNING_cpu_id;
    assert(u.cpu_arr[r as int].state is Running);
    assert(u.cpu_arr[r as int].lock_state == (LockStateU::WriteLocked { writer: d }) && u2.cpu_arr[r as int].lock_state is Unlocked);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != r implies u2.cpu_arr[c as int] == u.cpu_arr[c as int] by {};
}

/// The kill's steps other than the dequeue touch no run queue; the victims they change are killed.
pub(crate) proof fn kill_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_label(l), !(l is KillProcessDequeueScheduled), !(l is KillProcessDanglingCallerWoken), !kill_reclaim_label(l),
        labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf
        || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
        || l is KillProcessRetire || l is KillProcessFinish {
        kill_late_step_implies_sched_frame(u, u2, l, d);
        return;
    }
    if l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller
        || l is KillProcessLockDeadCaller {
        kill_waiting_step_implies_reclaim_frame(u, u2, l, d);
        assert(u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d })) by { reveal(kill_process_middle_step_pre); };
        reclaim_frames_implies_sched_frame(u, u2, l, d);
        return;
    }
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_process_middle_step_pre);
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); },
        StepLabel::KillProcessMarkChild => { reveal(kill_process_mark_child_step); },
        StepLabel::KillProcessDangling => { reveal(kill_process_make_dangling_step); },
        StepLabel::KillProcessDanglingCallerFreed => {
            reveal(kill_process_dangling_caller_freed_step); reveal(kernel_u_thread_caller_wf);
            let c = veriflat_noninterference::ni_kill_empty::kill_process_victim_caller(u, d);
            assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(c) && u2.ctn_mp.dom() =~= u.ctn_mp.dom());
        },
        StepLabel::KillProcessMarkThread => { reveal(kill_process_mark_thread_step); },
        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_kill_waiting_victim_step); },
        StepLabel::KillProcessMarkCpu => { kill_mark_cpu_implies_sched_frame(u, u2, l, d); },
        StepLabel::KillProcessCpuToIdle => { kill_cpu_to_idle_implies_sched_frame(u, u2, l, d); },
        StepLabel::KillProcessZombieVictim => { reveal(kill_process_kill_zombie_victim_step); },
        StepLabel::KillProcessUnlink => { reveal(kill_process_unlink_step); },
        StepLabel::KillProcessLockTable => { reveal(kill_process_lock_table_step); },
        _ => {},
    }
}

/// `kill_late_step_implies_sched_frame` for the labels `KillProcessTableHidden`, `KillProcessTlbCleared`, `KillProcessFlushed`,
/// `KillProcessUnownFunctions`, `KillProcessIommuLeaf`, `KillProcessRefund`.
proof fn kill_process_table_hidden_to_refund_steps_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions
        || l is KillProcessIommuLeaf || l is KillProcessRefund,
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf
            || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
            || l is KillProcessRetire || l is KillProcessFinish,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_process_middle_step_pre);
    match l {
        StepLabel::KillProcessTableHidden => { reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); },
        StepLabel::KillProcessTlbCleared => { reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::KillProcessFlushed => { reveal(kill_process_record_flush_step); },
        StepLabel::KillProcessUnownFunctions => { reveal(kill_process_unown_functions_step); },
        StepLabel::KillProcessIommuLeaf => { reveal(kill_process_iommu_leaf_step); },
        StepLabel::KillProcessRefund => {
            reveal(kill_process_refund_step); reveal(kernel_u_process_quota_increased);
            reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
        },
        _ => {},
    }
}

/// `kill_late_step_implies_sched_frame` for the labels `KillProcessQuota`, `KillProcessUnlockTable`, `KillProcessZombify`,
/// `KillProcessZombieRetire`, `KillProcessRetire`, `KillProcessFinish`.
proof fn kill_process_quota_to_finish_steps_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
        || l is KillProcessRetire || l is KillProcessFinish,
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf
            || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
            || l is KillProcessRetire || l is KillProcessFinish,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_process_middle_step_pre);
    match l {
        StepLabel::KillProcessQuota => { reveal(kill_process_return_quota_step); },
        StepLabel::KillProcessUnlockTable => { reveal(kill_process_unlock_table_step); },
        StepLabel::KillProcessZombify => { reveal(kill_process_zombify_step); },
        StepLabel::KillProcessZombieRetire => { reveal(kill_process_start_retire_zombie_step); },
        StepLabel::KillProcessRetire => { reveal(kill_process_retire_step); },
        StepLabel::KillProcessFinish => { reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); },
        _ => {},
    }
}

/// The kill's steps from hiding the target's table on touch no run queue.
proof fn kill_late_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf
            || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieRetire
            || l is KillProcessRetire || l is KillProcessFinish,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions
        || l is KillProcessIommuLeaf || l is KillProcessRefund {
        kill_process_table_hidden_to_refund_steps_implies_sched_frame(u, u2, l, d);
    } else {
        kill_process_quota_to_finish_steps_implies_sched_frame(u, u2, l, d);
    }
}

/// `exit_step_implies_sched_frame` for the labels `ThreadExitDrop`, `ThreadExitRelease`, `ThreadExitLockTable`,
/// `ThreadExitTableHidden`, `ThreadExitTlbFlush`.
proof fn thread_exit_drop_to_tlb_flush_steps_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable || l is ThreadExitTableHidden || l is ThreadExitTlbFlush,
        kernel_u_ownership_wf(u), exit_label(l), !(l is ThreadExitEnter), !exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ThreadExitDrop => { reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); },
        StepLabel::ThreadExitRelease => { reveal(thread_exit_drop_step_pre); reveal(thread_exit_release_step); reveal(kernel_u_endpoint_released); },
        StepLabel::ThreadExitLockTable => { reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step); },
        StepLabel::ThreadExitTableHidden => { reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden); },
        StepLabel::ThreadExitTlbFlush => { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        _ => {},
    }
}

/// `exit_step_implies_sched_frame` for the labels `ThreadExitFlushed`, `ThreadExitUnown`, `ThreadExitIommuLeaf`,
/// `ThreadExitRefund`.
proof fn thread_exit_flushed_to_refund_steps_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund,
        kernel_u_ownership_wf(u), exit_label(l), !(l is ThreadExitEnter), !exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ThreadExitFlushed => { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_record_flush_step); },
        StepLabel::ThreadExitUnown => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step_pre); reveal(thread_exit_unown_functions_step); },
        StepLabel::ThreadExitIommuLeaf => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_iommu_leaf_step); },
        StepLabel::ThreadExitRefund => {
            reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_refund_step);
            reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
        },
        _ => {},
    }
}

/// `exit_step_implies_sched_frame` for the labels `ThreadExitQuota`, `ThreadExitUnlockTable`, `ThreadExitFinish`,
/// `ThreadExitZombie`.
proof fn thread_exit_quota_to_zombie_steps_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie,
        kernel_u_ownership_wf(u), exit_label(l), !(l is ThreadExitEnter), !exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ThreadExitQuota => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_return_quota_step); },
        StepLabel::ThreadExitUnlockTable => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_unlock_table_step); },
        StepLabel::ThreadExitFinish => {
            reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
            if u.prc_mp[u.cpu_arr[d as int].current_prc->Some_0].depth == 0 { exit_finish_root_implies_held(u, u2, d); }
        },
        StepLabel::ThreadExitZombie => { reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step); },
        _ => {},
    }
}

/// The exit's steps after its entry touch no run queue; the last removes the exiting, running thread, and a refused exit
/// turns it into a zombie, which no queue holds.
pub(crate) proof fn exit_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), exit_label(l), !(l is ThreadExitEnter), !exit_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable || l is ThreadExitTableHidden || l is ThreadExitTlbFlush {
        thread_exit_drop_to_tlb_flush_steps_implies_sched_frame(u, u2, l, d);
    } else if l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund {
        thread_exit_flushed_to_refund_steps_implies_sched_frame(u, u2, l, d);
    } else {
        thread_exit_quota_to_zombie_steps_implies_sched_frame(u, u2, l, d);
    }
}

/// The steps of `kill_container` other than retiring a container touch no run queue; moving a cpu changes only its
/// container, and only an Off cpu of the target, whose cpu set the killer write-holds.
pub(crate) proof fn kc_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kc_label(l), !(l is KillContainerRetire), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kill_container_middle_step_pre);
    match l {
        StepLabel::KillContainerEnter { .. } => { reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step); },
        StepLabel::KillContainerMarkChild => { reveal(kill_container_mark_child_step); },
        StepLabel::KillContainerMarkRoot => { reveal(kill_container_mark_root_step); },
        StepLabel::KillContainerRetireRoot => { reveal(kill_container_retire_root_step); },
        StepLabel::KillContainerCpus => { reveal(kill_container_mark_cpu_set_step); },
        StepLabel::KillContainerMoveCpu => {
            reveal(kill_container_move_cpu_step);
            let tc = kill_container_target(u, d);
            let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| u.cpu_arr[i as int] != u2.cpu_arr[i as int]);
            assert(in_kill(u, d) && kill_ctn(u, d) && kc_stage(u, d) is Cpus && kc_target(u, d) == tc);
            assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) implies
                u2.cpu_arr[x as int] == u.cpu_arr[x as int] || moved.contains(x) && u.cpu_arr[x as int].owning_ctn == tc
                    && u2.cpu_arr[x as int] == (CpuU { owning_ctn: u.cpu_arr[d as int].owning_ctn, ..u.cpu_arr[x as int] }) by {
                assert(Set::range(0usize, NUM_CPUS).contains(x));
                if moved.contains(x) {}
            };
            assert(cpu_frame(u, u2, l, d));
        },
        StepLabel::KillContainerPages => { reveal(kill_container_start_pages_step); },
        StepLabel::KillContainerMovePage { .. } => { reveal(kill_container_move_page_step); },
        StepLabel::KillContainerRetireStage => { reveal(kill_container_start_retire_step); },
        StepLabel::KillContainerFinish => { reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step); },
        _ => {},
    }
}
} // verus!
