//! What every world step does to the run queues, one lemma per family. Twelve labels touch a run queue or make a thread
//! wait (`sched_special`): the switch, the two pulls, the two thread creations, the offline step that requeues the running
//! thread, the IPC rendezvous that wakes the queue head, the reply that wakes the caller, the kill's dequeue of a scheduled
//! victim, the exit's entry that wakes the caller, and the kill's and the exit's reclaim step that wakes the caller of a
//! killed thread. Every other world step has the scheduling frame. Every world step
//! has the cpu frame. The per-family lemmas are in `run_queue_steps` (steps on a run queue), `sched_frame_steps`, and
//! `sched_frame_kill_steps` (the kill, exit, and container kill); this file joins them.
use vstd::prelude::*;
use crate::*;
use crate::run_queue::*;
use crate::world::*;
use crate::trace::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_env::*;
use crate::family_split_merge::*;
use crate::family_kill::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_offline::*;
use veriflat_map_4k::*;
use veriflat_syscall_new_thread::syscall_new_thread::syscall_new_thread_spec::*;
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use crate::family_call_reply::*;
use crate::family_map_1g::*;
use crate::family_pci_bar::*;
use crate::family_map_2m::*;
use crate::family_iommu::*;
use crate::family_new_container::*;
use crate::family_reply_dangling::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use crate::family_unmap_caller::*;
use crate::family_ipc_endpoint::*;
use crate::family_share_caller::*;
use crate::family_ipc_pages::*;
use crate::run_queue_steps::*;
use crate::sched_frame_kill_steps::*;
use crate::sched_frame_steps::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_reply_spec::*};

verus! {
/// The labels that touch a run queue or make a thread wait.
pub open spec fn sched_special(l: StepLabel) -> bool {
    ||| l is Schedule || l is RebalancePull || l is OrphanPull || l is NewThreadFinish || l is NewProcessFinish || l is CpuOfflineCheck
    ||| l is IpcRendezvous || l is IpcReplyWake || l is KillProcessDequeueScheduled || l is ThreadExitEnter
    ||| l is KillProcessCallerWoken || l is KillProcessDanglingCallerWoken
}

/// Every world step keeps the run-queue invariant and the cpu frame, and does to a waiting thread what `waiting_step` says.
pub proof fn world_step_implies_run_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires kernel_u_ownership_wf(u), queue_inv(u), world_label(l), labeled_step(l, u, u2, d),
    ensures queue_inv(u2), cpu_frame(u, u2, l, d), waiting(u, t) ==> waiting_step(u, u2, l, d, t),
{
    match l {
        StepLabel::Schedule { flushed_pcid } => { schedule_implies_run_step(u, u2, flushed_pcid, d, t); return; },
        StepLabel::RebalancePull => { rebalance_pull_implies_run_step(u, u2, d, t); return; },
        StepLabel::OrphanPull { cursor } => { orphan_pull_implies_run_step(u, u2, cursor, d, t); return; },
        StepLabel::NewThreadFinish => { new_thread_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::NewProcessFinish => { new_process_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::NewContainerFinish => { new_container_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::CpuOfflineCheck { flushed_default_pcid } => { offline_implies_run_step(u, u2, flushed_default_pcid, d, t); return; },
        StepLabel::IpcRendezvous { .. } => { rendezvous_implies_run_step(u, u2, l, d, t); return; },
        StepLabel::IpcReplyWake { payload } => { reply_wake_implies_run_step(u, u2, payload, d, t); return; },
        StepLabel::IpcEndpointFinish => { ipc_endpoint_finish_implies_run_step(u, u2, d, t); return; },
        StepLabel::IpcPagesFinish { channel_index } => { ipc_pages_finish_implies_run_step(u, u2, channel_index, d, t); return; },
        StepLabel::KillProcessDequeueScheduled => { kill_dequeue_implies_run_step(u, u2, d, t); return; },
        StepLabel::KillContainerRetire => { kc_retire_implies_run_step(u, u2, d, t); return; },
        StepLabel::ThreadExitEnter => { exit_enter_implies_run_step(u, u2, d, t); return; },
        StepLabel::KillProcessCallerWoken => { reclaim_caller_woken_implies_run_step(u, u2, l, d, t); return; },
        StepLabel::KillProcessDanglingCallerWoken => { kill_cut_woken_implies_run_step(u, u2, l, d, t); return; },
        _ => {},
    }
    if kill_reclaim_label(l) || exit_reclaim_label(l) {
        reclaim_not_woken_implies_sched_frame(u, u2, l, d);
        sched_frame_implies_run_step(u, u2, l, d, t);
        return;
    }
    if traced_label(l) { traced_step_implies_sched_frame(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_sched_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_enter_implies_sched_frame(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_sched_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_sched_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_sched_frame(u, u2, l, d); }
    else if env_label(l) { env_step_implies_sched_frame(u, u2, l, d); }
    else if kill_label(l) { kill_step_implies_sched_frame(u, u2, l, d); }
    else if kc_label(l) { kc_step_implies_sched_frame(u, u2, l, d); }
    else if new_container_label(l) { new_container_step_implies_sched_frame(u, u2, l, d); }
    else if reply_dangling_label(l) { reply_dangling_hold_release_implies_sched_frame(u, u2, l, d); }
    else if new_process_label(l) { new_process_step_implies_sched_frame(u, u2, l, d); }
    else if exit_label(l) { exit_step_implies_sched_frame(u, u2, l, d); }
    else if offline_label(l) { offline_hold_release_implies_sched_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_sched_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_sched_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_sched_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_sched_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_sched_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_transit_implies_sched_frame(u, u2, l, d); }
    else if share_caller_label(l) { share_caller_label_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_pages_label(l) { ipc_pages_label_step_implies_sched_frame(u, u2, l, d); }
    else { ipc_block_implies_sched_frame(u, u2, l, d); }
    sched_frame_implies_run_step(u, u2, l, d, t);
}

/// The switch, the pulls, the offline step, and the rendezvous keep the cpu frame, whatever the run queues hold.
proof fn cpu_queue_steps_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is Schedule || l is RebalancePull || l is OrphanPull || l is CpuOfflineCheck || l is IpcRendezvous,
    ensures cpu_frame(u, u2, l, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step); reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::Schedule { .. } => { reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::RebalancePull => {
            reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed);
            let queues = u.ctn_mp[u.cpu_arr[d as int].owning_ctn].run_queues;
            let v = first_nonempty_shard(queues, 0, d)->Some_0;
            assert(pull_shape(u, u2, d, v, queues[v as int][0]));
        },
        StepLabel::OrphanPull { cursor } => {
            reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed);
            let c0 = u.cpu_arr[d as int].owning_ctn;
            let v = orphan_victim(u, c0, cursor, d)->Some_0;
            assert(pull_shape(u, u2, d, v, u.ctn_mp[c0].run_queues[v as int][0]));
        },
        StepLabel::CpuOfflineCheck { .. } => { reveal(cpu_offline_check_go_off_step_pre); reveal(kernel_u_cpu_went_off); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::IpcRendezvous { .. } => {
            reveal(ipc_rendezvous_step_pre); reveal(kernel_u_ipc_rendezvous_changed); assert(u.cpu_arr[d as int].lock_state is Unlocked) by { reveal(ipc_endpoint_at_entry); };
            assert(cpu_frame(u, u2, l, d));
        },
        _ => {},
    }
}

/// `wake_steps_implies_cpu_frame` for the labels `NewThreadFinish`, `NewProcessFinish`, `NewContainerFinish`, `IpcReplyWake`.
proof fn new_thread_finish_to_ipc_reply_wake_steps_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake,
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake || l is IpcEndpointFinish || l is IpcPagesFinish
            || l is KillProcessDequeueScheduled || l is ThreadExitEnter,
    ensures cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    match l {
        StepLabel::NewThreadFinish => { reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::NewProcessFinish => { reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::NewContainerFinish => {
            reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed); assert(cpu_frame(u, u2, l, d));
        },
        StepLabel::IpcReplyWake { .. } => { reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); assert(cpu_frame(u, u2, l, d)); },
        _ => {},
    }
}

/// `wake_steps_implies_cpu_frame` for the labels `IpcEndpointFinish`, `IpcPagesFinish`, `KillProcessDequeueScheduled`,
/// `ThreadExitEnter`.
proof fn ipc_endpoint_finish_to_thread_exit_enter_steps_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcEndpointFinish || l is IpcPagesFinish || l is KillProcessDequeueScheduled || l is ThreadExitEnter,
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake || l is IpcEndpointFinish || l is IpcPagesFinish
            || l is KillProcessDequeueScheduled || l is ThreadExitEnter,
    ensures cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    match l {
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::IpcPagesFinish { .. } => { reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); assert(cpu_frame(u, u2, l, d)); },
        StepLabel::KillProcessDequeueScheduled => {
            reveal(kill_process_kill_scheduled_victim_step); assert(u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d })) by { reveal(kill_process_middle_step_pre); };
            assert(cpu_frame(u, u2, l, d));
        },
        StepLabel::ThreadExitEnter => { reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); assert(cpu_frame(u, u2, l, d)); },
        _ => {},
    }
}

/// The creations' finishes, the transfers' finishes, the reply that wakes, the kill's dequeue, and the exit's entry keep the
/// cpu frame, whatever the run queues hold.
proof fn wake_steps_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), labeled_step(l, u, u2, d),
        l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake || l is IpcEndpointFinish || l is IpcPagesFinish
            || l is KillProcessDequeueScheduled || l is ThreadExitEnter,
    ensures cpu_frame(u, u2, l, d),
{
    if l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake {
        new_thread_finish_to_ipc_reply_wake_steps_implies_cpu_frame(u, u2, l, d);
    } else {
        ipc_endpoint_finish_to_thread_exit_enter_steps_implies_cpu_frame(u, u2, l, d);
    }
}

/// Every world step keeps the cpu frame.
pub proof fn world_step_implies_cpu_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), world_label(l), labeled_step(l, u, u2, d),
    ensures cpu_frame(u, u2, l, d),
{
    if l is Schedule || l is RebalancePull || l is OrphanPull || l is CpuOfflineCheck || l is IpcRendezvous { cpu_queue_steps_implies_cpu_frame(u, u2, l, d); return; }
    if l is NewThreadFinish || l is NewProcessFinish || l is NewContainerFinish || l is IpcReplyWake || l is IpcEndpointFinish || l is IpcPagesFinish
        || l is KillProcessDequeueScheduled || l is ThreadExitEnter { wake_steps_implies_cpu_frame(u, u2, l, d); return; }
    if l is KillProcessCallerWoken { caller_woken_implies_cpu_frame(u, u2, l, d); return; }
    if l is KillProcessDanglingCallerWoken { kill_cut_woken_implies_cpu_frame(u, u2, l, d); return; }
    if l is KillContainerRetire { kc_retire_implies_cpu_frame(u, u2, d); return; }
    if kill_reclaim_label(l) || exit_reclaim_label(l) { reclaim_not_woken_implies_sched_frame(u, u2, l, d); }
    else if traced_label(l) { traced_step_implies_sched_frame(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_sched_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_enter_implies_sched_frame(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_sched_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_sched_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_sched_frame(u, u2, l, d); }
    else if env_label(l) { env_step_implies_sched_frame(u, u2, l, d); }
    else if kill_label(l) { kill_step_implies_sched_frame(u, u2, l, d); }
    else if kc_label(l) { kc_step_implies_sched_frame(u, u2, l, d); }
    else if new_container_label(l) { new_container_step_implies_sched_frame(u, u2, l, d); }
    else if reply_dangling_label(l) { reply_dangling_hold_release_implies_sched_frame(u, u2, l, d); }
    else if new_process_label(l) { new_process_step_implies_sched_frame(u, u2, l, d); }
    else if exit_label(l) { exit_step_implies_sched_frame(u, u2, l, d); }
    else if offline_label(l) { offline_hold_release_implies_sched_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_sched_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_sched_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_sched_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_sched_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_sched_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_transit_implies_sched_frame(u, u2, l, d); }
    else if share_caller_label(l) { share_caller_label_step_implies_sched_frame(u, u2, l, d); }
    else if ipc_pages_label(l) { ipc_pages_label_step_implies_sched_frame(u, u2, l, d); }
    else { ipc_block_implies_sched_frame(u, u2, l, d); }
}
} // verus!
