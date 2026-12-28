//! The world steps outside the kill and exit families that touch no run queue: each has the scheduling frame and the cpu
//! frame (used by `run_steps`).
use vstd::prelude::*;
use crate::*;
use crate::run_queue::*;
use crate::trace::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_env::*;
use crate::family_split_merge::*;
use crate::family_new_process::*;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::share_mapping_4k_spec::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_hotplug_spec::*, syscall_cpu_offline_check_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*;
use crate::family_call_reply::*;
use crate::family_new_container::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use crate::family_ipc_endpoint::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*};

verus! {
/// The endpoint transfer's transit takes the queue head into transit and touches no run queue.
pub(crate) proof fn ipc_endpoint_transit_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), ipc_endpoint_label(l), !(l is IpcEndpointFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcEndpointTransit { channel_index, waiting_state, payload_index } => {
            reveal(ipc_endpoint_transit_step_pre); reveal(ipc_endpoint_transit_step); reveal(ipc_rendezvous_step_pre); reveal(ipc_endpoint_at_entry);
            let thrd = u.cpu_arr[d as int].current_thrd->Some_0;
            let peer = u.edp_mp[u.thrd_mp[thrd].edp_descriptors[channel_index as int]->Some_0].queue[0];
            assert(u.thrd_mp[thrd].state == (ThreadState::RUNNING { cpu_id: d }));
            assert forall|x: RwLockThreadPtr| #![trigger waiting(u2, x)] waiting(u2, x)
                implies waiting(u, x) && u2.thrd_mp[x].state == u.thrd_mp[x].state && u2.thrd_mp[x].owning_ctn == u.thrd_mp[x].owning_ctn by {
                assert(x != peer && x != thrd);
            };
            assert forall|x: RwLockThreadPtr| #![trigger waiting(u, x)] waiting(u, x) implies waiting(u2, x) || gone(u2, x) by { assert(x != peer && x != thrd); };
        },
        _ => {},
    }
}

/// The steps of `new_endpoint`, `alloc_quota_4k`, `mmap_4k`, and `unmap_4k` touch no run queue.
pub(crate) proof fn traced_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { .. } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { .. } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { .. } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { .. } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { .. } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// Quota allocations touch no run queue.
pub(crate) proof fn alloc_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), alloc_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::AllocThreadQuota4k { .. } => { reveal(alloc_thread_quota_4k_step_pre); reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { .. } => { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { .. } => { reveal(alloc_thread_quota_2m_step_pre); reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { .. } => { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { .. } => { reveal(alloc_thread_quota_1g_step_pre); reveal(kernel_u_process2thread_quota_1g_moved); },
        StepLabel::ReturnQuota4k { .. } => { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); },
        StepLabel::ReturnThreadQuota4k { .. } => { reveal(return_thread_quota_4k_step_pre); reveal(kernel_u_thread2process_quota_4k_moved); },
        StepLabel::ReturnQuota2m { .. } => { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); },
        StepLabel::ReturnThreadQuota2m { .. } => { reveal(return_thread_quota_2m_step_pre); reveal(kernel_u_thread2process_quota_2m_moved); },
        StepLabel::ReturnQuota1g { .. } => { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); },
        StepLabel::ReturnThreadQuota1g { .. } => { reveal(return_thread_quota_1g_step_pre); reveal(kernel_u_thread2process_quota_1g_moved); },
        _ => {},
    }
}

/// Hotplug requests touch no run queue and no running thread.
pub(crate) proof fn cpu_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), cpu_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::CpuOfflineRequest { .. } => { reveal(cpu_offline_request_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnline { .. } => { reveal(cpu_online_step_pre); reveal(kernel_u_cpu_online_changed); },
        StepLabel::CpuOfflineRequestChild { .. } => { reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnlineChild { .. } => { reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); },
        _ => {},
    }
}

/// PCI attach and claim touch no run queue.
pub(crate) proof fn pci_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), pci_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::PciAttach { .. } => { reveal(pci_attach_dma_step_pre); reveal(kernel_u_pci_attach_dma_changed); },
        StepLabel::PciClaim { .. } => { reveal(pci_claim_step_pre); reveal(kernel_u_pci_claim_changed); },
        _ => {},
    }
}

/// Splits and merges touch no run queue.
pub(crate) proof fn split_merge_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), split_merge_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{ reveal(kernel_u_cpu_ownership_wf); }

/// Environment events touch no run queue.
pub(crate) proof fn env_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), env_label(l), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step_pre); reveal(kernel_u_trap_enter_step); },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step_pre); reveal(kernel_u_trap_return_step); },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step_pre); reveal(kernel_u_trap_divert_step); },
        StepLabel::RegsChanged { .. } => { reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); },
        StepLabel::FpRegsChanged { .. } => { reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step); },
        StepLabel::TrapReturnValuesWritten { .. } => { reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step); },
        StepLabel::CpuTlbFilled { .. } => { reveal(kernel_u_cpu_tlb_filled_step); },
        StepLabel::IommuTlbFilled { .. } => { reveal(kernel_u_iommu_tlb_filled_step); },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step); },
        _ => {},
    }
}

/// A reply's lock or free of a dead caller touches no run queue: the dead caller waits on no queue.
pub(crate) proof fn reply_dangling_hold_release_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), labeled_step(l, u, u2, d), l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed,
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_reply_wake_take_over_step_pre); reveal(kernel_u_thread_caller_wf);
    if l is IpcReplyDanglingCallerLocked { reveal(ipc_reply_dangling_caller_locked_step); } else { reveal(ipc_reply_dangling_caller_freed_step); }
}

/// Container creation's entry and publish steps touch no run queue; publishing adds a container with one empty shard per cpu.
pub(crate) proof fn new_container_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_container_label(l), !(l is NewContainerFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewContainerEnter { .. } => { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); },
        StepLabel::NewContainerPublish => { reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created); },
        StepLabel::NewContainerChildRelease => { reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step); },
        _ => {},
    }
}

/// Process creation other than its last step touches no run queue.
pub(crate) proof fn new_process_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_process_label(l), !(l is NewProcessFinish), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewProcessEnter { .. } => { reveal(new_process_enter_step_pre); reveal(new_process_enter_step); },
        StepLabel::NewProcessSharePcidEnter { .. } => { reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); },
        StepLabel::NewProcessPublish => {
            reveal(new_process_publish_step_pre); reveal(new_process_publish_step);
            reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
            let th = u.cpu_arr[d as int].current_thrd->Some_0;
            assert(u.thrd_mp[th].state is RUNNING);
            assert(u.ctn_mp[u.thrd_mp[th].owning_ctn].owned_prcs.contains(u.thrd_mp[th].owning_prc));
        },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
}

/// Thread creation's entry touches no run queue.
pub(crate) proof fn new_thread_enter_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is NewThreadEnter, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{ reveal(kernel_u_cpu_ownership_wf); reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); }

/// The offline check's hold and release touch no run queue.
pub(crate) proof fn offline_hold_release_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is CpuOfflineCheckHold || l is CpuOfflineCheckRelease, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step_pre); reveal(cpu_offline_check_hold_step); },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step_pre); reveal(cpu_offline_check_release_step); },
        _ => {},
    }
}

/// A blocking IPC takes the running thread off its cpu and touches no run queue.
pub(crate) proof fn ipc_block_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), l is IpcBlock, labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry); reveal(ipc_block_step_pre); reveal(kernel_u_ipc_block_changed);
}

/// A handoff touches no run queue and changes only the acting cpu's running thread and process; accepting a call and
/// naming a pager touch no run queue and no cpu.
pub(crate) proof fn call_reply_step_implies_sched_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), call_reply_label(l), !(l is IpcReplyWake), labeled_step(l, u, u2, d),
    ensures sched_frame(u, u2), cpu_frame(u, u2, l, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcCallHandoff { .. } => {
            reveal(ipc_call_handoff_step_pre); reveal(kernel_u_ipc_call_handoff_changed); assert(u.cpu_arr[d as int].lock_state is Unlocked) by { reveal(ipc_endpoint_at_entry); };
        },
        StepLabel::IpcReplyHandoff { .. } => {
            reveal(ipc_reply_handoff_step_pre); reveal(kernel_u_ipc_reply_handoff_changed); assert(u.cpu_arr[d as int].lock_state is Unlocked) by { reveal(ipc_endpoint_at_entry); };
        },
        StepLabel::IpcAcceptCall { .. } => {
            reveal(ipc_accept_call_step_pre); reveal(kernel_u_ipc_accept_call_changed); assert(u.cpu_arr[d as int].lock_state is Unlocked) by { reveal(ipc_endpoint_at_entry); };
        },
        StepLabel::SetPager { .. } => { reveal(set_pager_step_pre); reveal(set_pager_step); },
        _ => {},
    }
}
} // verus!
