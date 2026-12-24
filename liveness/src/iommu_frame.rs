//! The IOMMU tables that the steps of the families outside the IOMMU calls leave alone: an IOMMU table that another cpu
//! write-holds together with its process keeps its lock and its 4K mapping (`iommu_tables_kept`), which keeps
//! `iommu_ops_hold` across those steps. Only the kill and exit reclaim steps and the creation of a process change an IOMMU
//! table, each on a process its own cpu holds; a PCI rendezvous changes only an IOMMU domain id.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::trace::*;
use crate::pagetable_locks::*;
use crate::family_traced::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_schedule::*;
use crate::family_env::*;
use crate::family_split_merge::*;
use crate::family_kill::*;
use crate::kill_steps::*;
use crate::family_new_process::*;
use crate::family_new_container::*;
use crate::family_offline::*;
use crate::family_ipc::*;
use crate::family_call_reply::*;
use crate::family_iommu::*;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::share_mapping_4k_spec::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_hotplug_spec::*, syscall_cpu_offline_check_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_split_2m::syscall_split_2m::syscall_split_2m_spec::*;
use veriflat_syscall_merge_2m::syscall_merge_2m::syscall_merge_2m_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*};

verus! {
/// A kill or exit step keeps every process another cpu write-holds, so every IOMMU table held with it.
pub proof fn kill_d_frame_implies_iommu_tables_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kill_d_frame(u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && u.prc_mp[p].it is Some
        && held_by_other(u.prc_mp[p].lock_state, d) && u.prc_mp[p].it->Some_0.lock_state == u.prc_mp[p].lock_state
        implies u2.prc_mp.dom().contains(p) && u2.prc_mp[p].it is Some
            && u2.prc_mp[p].it->Some_0.lock_state == u.prc_mp[p].it->Some_0.lock_state
            && u2.prc_mp[p].it->Some_0.mapping_4k == u.prc_mp[p].it->Some_0.mapping_4k by {
        assert(proc_kview(u2.prc_mp[p]).it == proc_kview(u.prc_mp[p]).it);
    };
}

/// A traced step changes no IOMMU table.
pub proof fn traced_step_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), traced_label(l), held_step_allowed(u, l, d), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(current_process_pagetable_op_locked);
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { range } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// `one_step_families_implies_iommu_tables_kept` for the labels `AllocThreadQuota4k`, `AllocQuota2m`, `AllocThreadQuota2m`,
/// `AllocQuota1g`, `AllocThreadQuota1g`, `ReturnQuota4k`, `ReturnThreadQuota4k`.
proof fn alloc_thread_quota_4k_to_return_thread_quota_4k_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g
        || l is ReturnQuota4k || l is ReturnThreadQuota4k,
        kernel_u_ownership_wf(u), alloc_label(l) || cpu_label(l) || pci_label(l) || schedule_label(l) || split_merge_label(l),
        labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::AllocThreadQuota4k { alloc_amount } => { reveal(alloc_thread_quota_4k_step_pre); reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { alloc_amount } => { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { alloc_amount } => { reveal(alloc_thread_quota_2m_step_pre); reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { alloc_amount } => { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { alloc_amount } => { reveal(alloc_thread_quota_1g_step_pre); reveal(kernel_u_process2thread_quota_1g_moved); },
        StepLabel::ReturnQuota4k { return_amount } => { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); },
        StepLabel::ReturnThreadQuota4k { return_amount } => { reveal(return_thread_quota_4k_step_pre); reveal(kernel_u_thread2process_quota_4k_moved); },
        _ => {},
    }
    if split_merge_label(l) { split_merge_step_implies_frame(u, u2, l, d); }
}

/// `one_step_families_implies_iommu_tables_kept` for the labels `ReturnQuota2m`, `ReturnThreadQuota2m`, `ReturnQuota1g`,
/// `ReturnThreadQuota1g`, `CpuOfflineRequest`, `CpuOnline`, `CpuOfflineRequestChild`.
proof fn return_quota_2m_to_cpu_offline_request_child_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g || l is ReturnThreadQuota1g || l is CpuOfflineRequest
        || l is CpuOnline || l is CpuOfflineRequestChild,
        kernel_u_ownership_wf(u), alloc_label(l) || cpu_label(l) || pci_label(l) || schedule_label(l) || split_merge_label(l),
        labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ReturnQuota2m { return_amount } => { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); },
        StepLabel::ReturnThreadQuota2m { return_amount } => { reveal(return_thread_quota_2m_step_pre); reveal(kernel_u_thread2process_quota_2m_moved); },
        StepLabel::ReturnQuota1g { return_amount } => { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); },
        StepLabel::ReturnThreadQuota1g { return_amount } => { reveal(return_thread_quota_1g_step_pre); reveal(kernel_u_thread2process_quota_1g_moved); },
        StepLabel::CpuOfflineRequest { target } => { reveal(cpu_offline_request_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnline { target } => { reveal(cpu_online_step_pre); reveal(kernel_u_cpu_online_changed); },
        StepLabel::CpuOfflineRequestChild { target } => { reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); },
        _ => {},
    }
    if split_merge_label(l) { split_merge_step_implies_frame(u, u2, l, d); }
}

/// `one_step_families_implies_iommu_tables_kept` for the labels `CpuOnlineChild`, `PciAttach`, `PciClaim`, `Schedule`,
/// `RebalancePull`, `OrphanPull` and every label the other parts leave.
proof fn cpu_online_child_and_other_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires !(l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g
        || l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g
        || l is ReturnThreadQuota1g || l is CpuOfflineRequest || l is CpuOnline || l is CpuOfflineRequestChild),
        kernel_u_ownership_wf(u), alloc_label(l) || cpu_label(l) || pci_label(l) || schedule_label(l) || split_merge_label(l),
        labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::CpuOnlineChild { target } => { reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); },
        StepLabel::PciAttach { bus, device, function } => { reveal(pci_attach_dma_step_pre); reveal(kernel_u_pci_attach_dma_changed); },
        StepLabel::PciClaim { bus, device, function } => { reveal(pci_claim_step_pre); reveal(kernel_u_pci_claim_changed); },
        StepLabel::Schedule { flushed_pcid } => { reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); },
        StepLabel::RebalancePull => { reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed); },
        StepLabel::OrphanPull { cursor } => { reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed); },
        _ => {},
    }
    if split_merge_label(l) { split_merge_step_implies_frame(u, u2, l, d); }
}

/// A quota allocation, hotplug request, PCI attach or claim, switch or pull, split or merge section changes no IOMMU table.
pub proof fn one_step_families_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), alloc_label(l) || cpu_label(l) || pci_label(l) || schedule_label(l) || split_merge_label(l),
        labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    if l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g
        || l is ReturnQuota4k || l is ReturnThreadQuota4k {
        alloc_thread_quota_4k_to_return_thread_quota_4k_steps_implies_iommu_tables_kept(u, u2, l, d);
    } else if l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g || l is ReturnThreadQuota1g || l is CpuOfflineRequest
        || l is CpuOnline || l is CpuOfflineRequestChild {
        return_quota_2m_to_cpu_offline_request_child_steps_implies_iommu_tables_kept(u, u2, l, d);
    } else {
        cpu_online_child_and_other_steps_implies_iommu_tables_kept(u, u2, l, d);
    }
}

/// A thread-creation step changes no IOMMU table.
pub proof fn new_thread_step_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_thread_label(l), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewThreadEnter { regs, uses_fp, endpoint_index } => { reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); },
        StepLabel::NewThreadFinish => { reveal(new_thread_exit_step_pre); reveal(new_thread_exit_step); reveal(kernel_u_new_thread_changed); },
        _ => {},
    }
}

/// A process-creation step changes the IOMMU tables only of processes `d` write-holds or creates.
pub proof fn new_process_step_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_process_locks_held(u), new_process_label(l), !sharer_downgrades(u, d), !in_new_container(u, d), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    match l {
        StepLabel::NewProcessEnter { range, regs, uses_fp, endpoint_index, with_iommu } => { reveal(new_process_enter_step_pre); reveal(new_process_enter_step); },
        StepLabel::NewProcessSharePcidEnter { range, regs, uses_fp } => { reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); },
        StepLabel::NewProcessPublish => {
            reveal(new_process_publish_step_pre); reveal(new_process_publish_step);
            assert(in_new_process(u, d) && new_process_holds(u, d));
        },
        StepLabel::NewProcessFinish => {
            reveal(new_process_exit_step_pre); reveal(new_process_exit_step); reveal(kernel_u_new_thread_changed);
            assert(in_new_process(u, d) && new_process_holds(u, d));
        },
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
            assert(in_new_process(u, d) && new_process_holds(u, d));
        },
        StepLabel::Share4kLeaf => {
            reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
            assert(in_new_process(u, d) && new_process_holds(u, d));
        },
        _ => {},
    }
}

/// `env_offline_ipc_step_implies_iommu_tables_kept` for the labels `TrapEnter`, `TrapReturn`, `TrapDivert`, `RegsChanged`,
/// `FpRegsChanged`.
proof fn trap_enter_to_fp_regs_changed_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is TrapEnter || l is TrapReturn || l is TrapDivert || l is RegsChanged || l is FpRegsChanged,
        kernel_u_ownership_wf(u), locked_cpus_in_step(u), env_label(l) || offline_label(l) || ipc_label(l) || call_reply_label(l), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step); reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry);
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step_pre); reveal(kernel_u_trap_enter_step); },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step_pre); reveal(kernel_u_trap_return_step); },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step_pre); reveal(kernel_u_trap_divert_step); },
        StepLabel::RegsChanged { regs } => { reveal(kernel_u_regs_written_step_pre); reveal(kernel_u_regs_written_step); },
        StepLabel::FpRegsChanged { fp } => { reveal(kernel_u_fp_regs_written_step_pre); reveal(kernel_u_fp_regs_written_step); },
        _ => {},
    }
}

/// `env_offline_ipc_step_implies_iommu_tables_kept` for the labels `TrapReturnValuesWritten`, `CpuTlbFilled`, `IommuTlbFilled`,
/// `IommuContextCacheFilled`, `CpuOfflineCheckHold`.
proof fn trap_return_values_written_to_cpu_offline_check_hold_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is TrapReturnValuesWritten || l is CpuTlbFilled || l is IommuTlbFilled || l is IommuContextCacheFilled || l is CpuOfflineCheckHold,
        kernel_u_ownership_wf(u), locked_cpus_in_step(u), env_label(l) || offline_label(l) || ipc_label(l) || call_reply_label(l), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step); reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry);
    match l {
        StepLabel::TrapReturnValuesWritten { rax, rdx, rsi } => { reveal(kernel_u_trap_return_values_written_step_pre); reveal(kernel_u_trap_return_values_written_step); },
        StepLabel::CpuTlbFilled { cpu_id, pcid, added } => { reveal(kernel_u_cpu_tlb_filled_step); },
        StepLabel::IommuTlbFilled { did, added } => { reveal(kernel_u_iommu_tlb_filled_step); },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step); },
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step_pre); reveal(cpu_offline_check_hold_step); },
        _ => {},
    }
}

/// `env_offline_ipc_step_implies_iommu_tables_kept` for the labels `CpuOfflineCheck`, `CpuOfflineCheckRelease`, `IpcBlock`,
/// `IpcRendezvous`, `IpcCallHandoff`.
proof fn cpu_offline_check_to_ipc_call_handoff_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is CpuOfflineCheck || l is CpuOfflineCheckRelease || l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff,
        kernel_u_ownership_wf(u), locked_cpus_in_step(u), env_label(l) || offline_label(l) || ipc_label(l) || call_reply_label(l), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step); reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry);
    match l {
        StepLabel::CpuOfflineCheck { flushed_default_pcid } => { reveal(cpu_offline_check_go_off_step_pre); reveal(kernel_u_cpu_went_off); },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step_pre); reveal(cpu_offline_check_release_step); },
        StepLabel::IpcBlock { channel_index, waiting_state, payload, flushed_default_pcid } => { reveal(ipc_block_step_pre); reveal(kernel_u_ipc_block_changed); },
        StepLabel::IpcRendezvous { channel_index, waiting_state, payload } => { reveal(ipc_rendezvous_step_pre); reveal(kernel_u_ipc_rendezvous_changed); },
        StepLabel::IpcCallHandoff { channel_index, in_interrupt, flushed_pcid } => { reveal(ipc_call_handoff_step_pre); reveal(kernel_u_ipc_call_handoff_changed); },
        _ => {},
    }
}

/// `env_offline_ipc_step_implies_iommu_tables_kept` for the labels `IpcReplyHandoff`, `IpcAcceptCall`, `IpcReplyWake`,
/// `SetPager`.
proof fn ipc_reply_handoff_to_set_pager_steps_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is IpcReplyHandoff || l is IpcAcceptCall || l is IpcReplyWake || l is SetPager,
        kernel_u_ownership_wf(u), locked_cpus_in_step(u), env_label(l) || offline_label(l) || ipc_label(l) || call_reply_label(l), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step); reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry);
    match l {
        StepLabel::IpcReplyHandoff { channel_index, flushed_pcid } => { reveal(ipc_reply_handoff_step_pre); reveal(kernel_u_ipc_reply_handoff_changed); },
        StepLabel::IpcAcceptCall { channel_index } => { reveal(ipc_accept_call_step_pre); reveal(kernel_u_ipc_accept_call_changed); },
        StepLabel::IpcReplyWake { payload } => { reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); },
        StepLabel::SetPager { pager_endpoint } => { reveal(set_pager_step_pre); reveal(set_pager_step); },
        _ => {},
    }
}

/// An environment step, an offline check step, an ordinary IPC step, or a call, reply or pager step changes no IOMMU table
/// lock or 4K mapping; a PCI rendezvous changes only an IOMMU domain id.
pub proof fn env_offline_ipc_step_implies_iommu_tables_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), locked_cpus_in_step(u), env_label(l) || offline_label(l) || ipc_label(l) || call_reply_label(l), labeled_step(l, u, u2, d),
    ensures iommu_tables_kept(u, u2, d),
{
    if l is TrapEnter || l is TrapReturn || l is TrapDivert || l is RegsChanged || l is FpRegsChanged {
        trap_enter_to_fp_regs_changed_steps_implies_iommu_tables_kept(u, u2, l, d);
    } else if l is TrapReturnValuesWritten || l is CpuTlbFilled || l is IommuTlbFilled || l is IommuContextCacheFilled || l is CpuOfflineCheckHold {
        trap_return_values_written_to_cpu_offline_check_hold_steps_implies_iommu_tables_kept(u, u2, l, d);
    } else if l is CpuOfflineCheck || l is CpuOfflineCheckRelease || l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff {
        cpu_offline_check_to_ipc_call_handoff_steps_implies_iommu_tables_kept(u, u2, l, d);
    } else {
        ipc_reply_handoff_to_set_pager_steps_implies_iommu_tables_kept(u, u2, l, d);
    }
}
} // verus!
