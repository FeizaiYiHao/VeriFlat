//! A kernel step keeps the PCID of every process that lives before and after it, proved per label family from the step
//! specifications; and a hardware step changes no process, keeps every cpu's current process, and leaves no cpu inside a
//! kernel step or off that was not.
use vstd::prelude::*;
use crate::*;
use crate::iotlb_kill_steps::kill_process_waiting_descriptor_step_implies_frame;
use veriflat_syscall_merge_2m::syscall_merge_2m::syscall_merge_2m_spec::*;
use veriflat_syscall_split_2m::syscall_split_2m::syscall_split_2m_spec::*;
use veriflat_noninterference::{ni_alloc_quota::*, ni_cpu_hotplug::*, ni_ipc::*, ni_mmap_4k::*, ni_mmap_2m::*, ni_unmap_2m::*, ni_mmap_1g::*, ni_unmap_1g::*, ni_new_container::*, ni_new_endpoint::*,
    ni_new_process::*, ni_new_thread::*, ni_pci::*, ni_pci_bar::*, ni_rebalance::*, ni_schedule::*, ni_share_4k::*, ni_unmap_4k::*, ni_iommu_map_4k::*, ni_iommu_unmap_4k::*, ni_kill_container::*,
    ni_kill_process::*, ni_thread_exit::*, ni_trap::*, ni_env::*};
use veriflat_map_4k::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_offline_check_spec::*, syscall_cpu_hotplug_spec::*};
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;
use veriflat_syscall_kill_process::{syscall_kill_container::syscall_kill_container_spec::*, syscall_kill_process::syscall_kill_process_spec::*};
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*, syscall_ipc_share_caller_4k_spec::*, syscall_ipc_spec::*,
    syscall_ipc_unmap_caller_4k_spec::*};
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;
use veriflat_syscall_unmap_2m::syscall_unmap_2m::syscall_unmap_2m_spec::*;
use veriflat_map_4k::map_4k::mmap_1g_install_directory_spec::*;
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::*;
use veriflat_syscall_unmap_1g::syscall_unmap_1g::syscall_unmap_1g_spec::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use veriflat_syscall_new_process::{syscall_new_process::syscall_new_process_spec::*, syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*};
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;

verus! {
/// Every process in both `u` and `u2` has the same PCID in both.
pub open spec fn process_pcids_kept(u: KernelU, u2: KernelU) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && u2.prc_mp.dom().contains(p) ==> u2.prc_mp[p].pcid == u.prc_mp[p].pcid
}

/// A hardware step of cpu `d` changes no process and no current process, moves no cpu into a kernel step or off, and
/// changes the TLBs of no cpu except by the fill it names.
pub proof fn hardware_step_implies_cpus_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires hardware_label(l), labeled_step(l, u, u2, d),
    ensures
        u2.prc_mp == u.prc_mp,
        u2.cpu_arr.len() == u.cpu_arr.len(),
        forall|c: int| #![trigger u2.cpu_arr[c]] 0 <= c < u.cpu_arr.len() ==> u2.cpu_arr[c].current_prc == u.cpu_arr[c].current_prc,
        forall|c: int| #![trigger u2.cpu_arr[c]] 0 <= c < u.cpu_arr.len() && (u2.cpu_arr[c].op is InStep || u2.cpu_arr[c].op is Off)
            ==> u2.cpu_arr[c].op == u.cpu_arr[c].op,
        !(l is CpuTlbFilled) ==> u2.cpu_tlb == u.cpu_tlb,
        l is CpuTlbFilled ==> u2.cpu_tlb == u.cpu_tlb.insert((l->CpuTlbFilled_cpu_id, l->CpuTlbFilled_pcid),
            single_tlb_union(u.cpu_tlb[(l->CpuTlbFilled_cpu_id, l->CpuTlbFilled_pcid)], l->CpuTlbFilled_added)),
{
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step); },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step); },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step); },
        StepLabel::RegsChanged { .. } => { reveal(kernel_u_regs_written_step); },
        StepLabel::FpRegsChanged { .. } => { reveal(kernel_u_fp_regs_written_step); },
        StepLabel::TrapReturnValuesWritten { .. } => { reveal(kernel_u_trap_return_values_written_step); },
        StepLabel::CpuTlbFilled { .. } => { reveal(kernel_u_cpu_tlb_filled_step); },
        StepLabel::IommuTlbFilled { .. } => { reveal(kernel_u_iommu_tlb_filled_step); },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step); },
        _ => {},
    }
}

/// A killed-thread reclaim step keeps the PCID of every process alive before and after it; it changes no process except the
/// killer's process, whose 4K quota a refunding variant raises.
pub proof fn killed_thread_reclaim_implies_process_pcids_kept(u: KernelU, u2: KernelU, d: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_killed_thread_reclaim_within_container(u, u2, d, ctn),
    ensures process_pcids_kept(u, u2),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_killed_thread_dead_caller_locked); reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kernel_u_dangling_thread_reclaimed);
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process);
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    if kernel_u_killed_thread_descriptor_dropped(u, u2, d) {
        let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
        let t = changed.choose();
        assert(changed.contains(t));
        let thread = u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert(dropped.contains(dropped.choose()));
    } else if kernel_u_killed_thread_last_descriptor_released(u, u2, d) || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d) {
        let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
        let t = changed.choose();
        assert(changed.contains(t));
        let thread = u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert(dropped.contains(dropped.choose()));
    } else if kernel_u_killed_thread_caller_woken(u, u2, d) {
        let woken = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].state is WAITING_REPLY && u2.thrd_mp[t].state is SCHEDULED);
        assert(woken.contains(woken.choose()));
    } else if kernel_u_killed_thread_dead_caller_locked(u, u2, d) {
        let locked = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].lock_state is Unlocked && u2.thrd_mp.dom().contains(t)
            && u2.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(locked.contains(locked.choose()));
    } else {
        let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
        assert(removed.contains(removed.choose()));
    }
}

/// The labels of the `map_4k` family.
pub open spec fn map_4k_label(l: StepLabel) -> bool {
    ||| l is Mmap4kHold || l is Mmap4kEnter || l is Map4kDirectory || l is Mmap4kDowngrade || l is Mmap4kLeaf || l is Mmap4kExit || l is Mmap4kRelease || l is Unmap4kEnter || l is Unmap4kLeaf
    ||| l is Unmap4kTlbFlush || l is Unmap4kTlbVaFlush || l is Unmap4kFlushed || l is Unmap4kRefund || l is Unmap4kExit
}

/// A step of the `map_4k` family keeps the PCID of every process alive before and after it.
pub proof fn map_4k_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires map_4k_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::Mmap4kHold { .. } => { reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { .. } => { reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { .. } => { reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(kernel_u_cpu_tlb_va_flushed); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// The labels of the `map_2m` family.
pub open spec fn map_2m_label(l: StepLabel) -> bool {
    ||| l is Mmap2mHold || l is Mmap2mEnter || l is Map2mDirectory || l is Mmap2mDowngrade || l is Mmap2mFlush || l is Mmap2mFlushed || l is Mmap2mL1Reclaim || l is Mmap2mLeaf || l is Mmap2mExit
    ||| l is Mmap2mRelease || l is Unmap2mEnter || l is Unmap2mLeaf || l is Unmap2mTlbFlush || l is Unmap2mTlbVaFlush || l is Unmap2mFlushed || l is Unmap2mRefund || l is Unmap2mExit
}

/// A step of the `map_2m` family keeps the PCID of every process alive before and after it.
pub proof fn map_2m_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires map_2m_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::Mmap2mHold { .. } => { reveal(mmap_hold_step); },
        StepLabel::Mmap2mEnter { .. } => { reveal(mmap_2m_enter_step); },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step); },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step); },
        StepLabel::Mmap2mFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_record_flush_step); },
        StepLabel::Mmap2mL1Reclaim => { reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step); },
        StepLabel::Unmap2mEnter { .. } => { reveal(unmap_2m_enter_step); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step); },
        StepLabel::Unmap2mTlbFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::Unmap2mTlbVaFlush => { reveal(kernel_u_cpu_tlb_va_flushed); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_record_flush_step); },
        StepLabel::Unmap2mRefund => { reveal(kernel_u_container_quota_2m_increased); reveal(unmap_2m_refund_step); },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_exit_step); },
        _ => {},
    }
}

/// The labels of the `map_1g` family.
pub open spec fn map_1g_label(l: StepLabel) -> bool {
    ||| l is Mmap1gEnter || l is Mmap1gHide || l is Mmap1gFlush || l is Mmap1gFlushed || l is Mmap1gReclaim || l is Mmap1gDirectory || l is Mmap1gLeaf || l is Mmap1gExit || l is Unmap1gEnter
    ||| l is Unmap1gLeaf || l is Unmap1gTlbFlush || l is Unmap1gFlushed || l is Unmap1gRefund || l is Unmap1gExit
}

/// A step of the `map_1g` family keeps the PCID of every process alive before and after it.
pub proof fn map_1g_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires map_1g_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::Mmap1gEnter { .. } => { reveal(mmap_1g_enter_step); },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step); },
        StepLabel::Mmap1gFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_record_flush_step); },
        StepLabel::Mmap1gReclaim => { reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step); },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step); },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step); },
        StepLabel::Unmap1gEnter { .. } => { reveal(unmap_1g_enter_step); },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step); },
        StepLabel::Unmap1gTlbFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_record_flush_step); },
        StepLabel::Unmap1gRefund => { reveal(kernel_u_container_quota_1g_increased); reveal(unmap_1g_refund_step); },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_exit_step); },
        _ => {},
    }
}

/// The labels of the `iommu` family.
pub open spec fn iommu_label(l: StepLabel) -> bool {
    ||| l is IommuMap4kEnter || l is IommuMap4kDirectory || l is IommuMap4kLeaf || l is IommuMap4kExit || l is IommuUnmap4kEnter || l is IommuUnmap4kLeaf || l is IommuUnmap4kFlush || l is IommuUnmap4kRefund
    ||| l is IommuUnmap4kExit
}

/// A step of the `iommu` family keeps the PCID of every process alive before and after it.
pub proof fn iommu_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires iommu_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::IommuMap4kEnter { .. } => { reveal(iommu_map_4k_enter_step); },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step); },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step); },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step); },
        StepLabel::IommuUnmap4kEnter { .. } => { reveal(iommu_unmap_4k_enter_step); },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step); },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step); },
        StepLabel::IommuUnmap4kRefund => { reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step); },
        _ => {},
    }
}

/// The labels of the `quota_cpu` family.
pub open spec fn quota_cpu_label(l: StepLabel) -> bool {
    ||| l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m
    ||| l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g || l is ReturnThreadQuota1g
    ||| l is RebalancePull || l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease || l is CpuOnline || l is CpuOfflineRequestChild
    ||| l is CpuOnlineChild || l is PciAttach || l is PciClaim
}

/// `quota_cpu_step_implies_process_pcids_kept` for the labels `AllocQuota4k`, `AllocThreadQuota4k`, `AllocQuota2m`,
/// `AllocThreadQuota2m`, `AllocQuota1g`, `AllocThreadQuota1g`.
proof fn alloc_quota_4k_to_thread_quota_1g_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::AllocQuota4k { .. } => { reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::AllocThreadQuota4k { .. } => { reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { .. } => { reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { .. } => { reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { .. } => { reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { .. } => { reveal(kernel_u_process2thread_quota_1g_moved); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_process_pcids_kept` for the labels `ReturnQuota4k`, `ReturnThreadQuota4k`, `ReturnQuota2m`,
/// `ReturnThreadQuota2m`, `ReturnQuota1g`.
proof fn return_quota_4k_to_1g_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnQuota4k { .. } => { reveal(kernel_u_process2container_quota_4k_moved); },
        StepLabel::ReturnThreadQuota4k { .. } => { reveal(kernel_u_thread2process_quota_4k_moved); },
        StepLabel::ReturnQuota2m { .. } => { reveal(kernel_u_process2container_quota_2m_moved); },
        StepLabel::ReturnThreadQuota2m { .. } => { reveal(kernel_u_thread2process_quota_2m_moved); },
        StepLabel::ReturnQuota1g { .. } => { reveal(kernel_u_process2container_quota_1g_moved); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_process_pcids_kept` for the labels `ReturnThreadQuota1g`, `Schedule`, `Merge2m`, `Split2m`,
/// `RebalancePull`.
proof fn return_thread_quota_1g_to_rebalance_pull_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnThreadQuota1g { .. } => { reveal(kernel_u_thread2process_quota_1g_moved); },
        StepLabel::Schedule { .. } => { reveal(kernel_u_context_switch_changed); },
        StepLabel::Merge2m => {  },
        StepLabel::Split2m => {  },
        StepLabel::RebalancePull => { reveal(kernel_u_rebalance_pull_changed); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_process_pcids_kept` for the labels `OrphanPull`, `CpuOfflineRequest`, `CpuOfflineCheckHold`,
/// `CpuOfflineCheck`, `CpuOfflineCheckRelease`.
proof fn orphan_pull_to_cpu_offline_check_release_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::OrphanPull { .. } => { reveal(kernel_u_rebalance_orphan_pull_changed); },
        StepLabel::CpuOfflineRequest { .. } => { reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step); },
        StepLabel::CpuOfflineCheck { .. } => { reveal(kernel_u_cpu_went_off); },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_process_pcids_kept` for the labels `CpuOnline`, `CpuOfflineRequestChild`, `CpuOnlineChild`,
/// `PciAttach`, `PciClaim`.
proof fn cpu_online_to_pci_claim_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is CpuOnline || l is CpuOfflineRequestChild || l is CpuOnlineChild || l is PciAttach || l is PciClaim,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::CpuOnline { .. } => { reveal(kernel_u_cpu_online_changed); },
        StepLabel::CpuOfflineRequestChild { .. } => { reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnlineChild { .. } => { reveal(kernel_u_cpu_online_changed); },
        StepLabel::PciAttach { .. } => { reveal(kernel_u_pci_attach_dma_changed); },
        StepLabel::PciClaim { .. } => { reveal(kernel_u_pci_claim_changed); },
        _ => {},
    }
}

/// A step of the `quota_cpu` family keeps the PCID of every process alive before and after it.
pub proof fn quota_cpu_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires quota_cpu_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g {
        alloc_quota_4k_to_thread_quota_1g_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g {
        return_quota_4k_to_1g_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull {
        return_thread_quota_1g_to_rebalance_pull_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease {
        orphan_pull_to_cpu_offline_check_release_steps_implies_process_pcids_kept(l, u, u2, d);
    } else {
        cpu_online_to_pci_claim_steps_implies_process_pcids_kept(l, u, u2, d);
    }
}

/// The labels of the `container_lock` family: a cpu write-locks its container, or releases it with the cpu, or a container
/// creation releases the child it created.
pub open spec fn container_lock_label(l: StepLabel) -> bool { l is ContainerLock || l is ContainerRelease || l is NewContainerChildRelease }

/// A step of the `container_lock` family keeps the PCID of every process alive before and after it.
pub proof fn container_lock_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires container_lock_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{ reveal(container_lock_step); reveal(container_release_step); reveal(new_container_child_release_step); }

/// The finish step of a thread exit of a container's root process ends with the cpu and the container held for the release step:
/// its post-state is the released state `cpu_and_container_unlocked(u2, d)` of the exit with only the cpu's lock mode and step state
/// and the container's lock mode and write owner set again; for any other process it is the released state itself.
pub proof fn thread_exit_finish_held_state(u: KernelU, u2: KernelU, d: CpuId)
    requires labeled_step(StepLabel::ThreadExitFinish, u, u2, d), kernel_u_ownership_wf(u),
    ensures ({
        let cpu = u.cpu_arr[d as int];
        let root = u.prc_mp[cpu.current_prc->Some_0].depth == 0;
        let e = if root { cpu_and_container_unlocked(u2, d) } else { u2 };
        &&& u2.cpu_arr[d as int].owning_ctn == cpu.owning_ctn
        &&& u2.cpu_arr.len() == e.cpu_arr.len()
        &&& u2.ctn_mp.dom() == e.ctn_mp.dom()
        &&& forall|i: int| #![trigger u2.cpu_arr[i]] 0 <= i < u2.cpu_arr.len() && i != d ==> u2.cpu_arr[i] == e.cpu_arr[i]
        &&& u2.cpu_arr[d as int] == (CpuU { lock_state: u2.cpu_arr[d as int].lock_state, op: u2.cpu_arr[d as int].op, ..e.cpu_arr[d as int] })
        &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) ==>
            u2.ctn_mp[c] == (ContainerU { lock_state: u2.ctn_mp[c].lock_state, write_owner: u2.ctn_mp[c].write_owner, ..e.ctn_mp[c] })
        &&& u2 == (KernelU { cpu_arr: u2.cpu_arr, ctn_mp: u2.ctn_mp, ..e })
        &&& kernel_u_thread_exit_changed(KernelU {
                cpu_arr: u.cpu_arr.update(d as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
                ctn_mp: u.ctn_mp.insert(cpu.owning_ctn, if root { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..u.ctn_mp[cpu.owning_ctn] } } else { u.ctn_mp[cpu.owning_ctn] }),
                prc_mp: u.prc_mp.insert(cpu.current_prc->Some_0, ProcessU { lock_state: LockStateU::Unlocked, ..u.prc_mp[cpu.current_prc->Some_0] }),
                ..u
            }, e, d, cpu.current_thrd->Some_0, false)
            || kernel_u_thread_exit_changed(KernelU {
                cpu_arr: u.cpu_arr.update(d as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..cpu }),
                ctn_mp: u.ctn_mp.insert(cpu.owning_ctn, if root { ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..u.ctn_mp[cpu.owning_ctn] } } else { u.ctn_mp[cpu.owning_ctn] }),
                prc_mp: u.prc_mp.insert(cpu.current_prc->Some_0, ProcessU { lock_state: LockStateU::Unlocked, ..u.prc_mp[cpu.current_prc->Some_0] }),
                ..u
            }, e, d, cpu.current_thrd->Some_0, true)
    }),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[d as int];
    if u.prc_mp[cpu.current_prc->Some_0].depth == 0 {
        reveal(container_release_step_pre);
        let e = cpu_and_container_unlocked(u2, d);
        assert(e.cpu_arr[d as int].owning_ctn == cpu.owning_ctn) by { reveal(kernel_u_thread_exit_changed); };
        assert(u2.ctn_mp.dom() =~= e.ctn_mp.dom());
    } else {
        assert(u2.cpu_arr[d as int].owning_ctn == cpu.owning_ctn) by { reveal(kernel_u_thread_exit_changed); };
    }
}

/// The labels of the `pci_bar` family.
pub open spec fn pci_bar_label(l: StepLabel) -> bool {
    ||| l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush || l is MapPciBar2mFlushed
    ||| l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed || l is UnmapPciBar4kExit || l is UnmapPciBar2mHide
    ||| l is UnmapPciBar2mFlush || l is UnmapPciBar2mFlushed || l is UnmapPciBar2mExit
}

/// A step of the `pci_bar` family keeps the PCID of every process alive before and after it.
pub proof fn pci_bar_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires pci_bar_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::MapPciBar4kEnter { .. } => { reveal(map_pci_bar_4k_enter_step); },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step); },
        StepLabel::MapPciBar4kExit { .. } => { reveal(map_pci_bar_4k_exit_step); },
        StepLabel::MapPciBar2mEnter { .. } => { reveal(map_pci_bar_2m_enter_step); },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step); },
        StepLabel::MapPciBar2mFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_record_flush_step); },
        StepLabel::MapPciBar2mL1Reclaim => { reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::MapPciBar2mExit { .. } => { reveal(map_pci_bar_2m_exit_step); },
        StepLabel::UnmapPciBar4kHide { .. } => { reveal(unmap_pci_bar_4k_hide_step); },
        StepLabel::UnmapPciBar4kFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_record_flush_step); },
        StepLabel::UnmapPciBar4kExit { .. } => { reveal(unmap_pci_bar_4k_exit_step); },
        StepLabel::UnmapPciBar2mHide { .. } => { reveal(unmap_pci_bar_2m_hide_step); },
        StepLabel::UnmapPciBar2mFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_record_flush_step); },
        StepLabel::UnmapPciBar2mExit { .. } => { reveal(unmap_pci_bar_2m_exit_step); },
        _ => {},
    }
}

/// The labels of the `create` family.
pub open spec fn create_label(l: StepLabel) -> bool {
    ||| l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter || l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter
    ||| l is NewContainerPublish || l is NewContainerFinish || l is Share4kDirectory || l is Share4kLeaf
}

/// `create_step_implies_process_pcids_kept` for the labels `NewThreadEnter`, `NewThreadFinish`, `NewEndpointEnter`,
/// `NewEndpointFinish`, `NewProcessEnter`.
proof fn new_thread_enter_to_process_enter_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::NewThreadEnter { .. } => { reveal(new_thread_enter_step); reveal(new_thread_enter_step_pre); },
        StepLabel::NewThreadFinish => { reveal(kernel_u_new_thread_changed); reveal(new_thread_exit_step); reveal(new_thread_exit_step_pre); },
        StepLabel::NewEndpointEnter { .. } => { reveal(new_endpoint_enter_step); reveal(new_endpoint_enter_step_pre); },
        StepLabel::NewEndpointFinish => { reveal(kernel_u_new_endpoint_changed); reveal(new_endpoint_exit_step); reveal(new_endpoint_exit_step_pre); },
        StepLabel::NewProcessEnter { .. } => { reveal(new_process_enter_step); reveal(new_process_enter_step_pre); },
        _ => {},
    }
}

/// `create_step_implies_process_pcids_kept` for the labels `NewProcessSharePcidEnter`, `NewProcessPublish`, `NewProcessFinish`,
/// `NewContainerEnter`.
proof fn new_process_share_pcid_enter_to_container_enter_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::NewProcessSharePcidEnter { .. } => { reveal(new_process_share_pcid_enter_step); reveal(new_process_share_pcid_enter_step_pre); },
        StepLabel::NewProcessPublish => { reveal(new_process_publish_step); reveal(new_process_publish_step_pre); },
        StepLabel::NewProcessFinish => { reveal(kernel_u_new_thread_changed); reveal(new_process_exit_step); reveal(new_process_exit_step_pre); },
        StepLabel::NewContainerEnter { .. } => { reveal(new_container_enter_step); reveal(new_container_enter_step_pre); },
        _ => {},
    }
}

/// `create_step_implies_process_pcids_kept` for the labels `NewContainerPublish`, `NewContainerFinish`, `Share4kDirectory`,
/// `Share4kLeaf`.
proof fn new_container_publish_to_share_4k_leaf_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is NewContainerPublish || l is NewContainerFinish || l is Share4kDirectory || l is Share4kLeaf,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::NewContainerPublish => { reveal(kernel_u_container_root_created); reveal(new_container_publish_step); reveal(new_container_publish_step_pre); },
        StepLabel::NewContainerFinish => { reveal(kernel_u_new_thread_changed); reveal(new_container_exit_step); reveal(new_container_exit_step_pre); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_at); reveal(share_4k_directory_step); reveal(share_4k_directory_step_pre); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_at); reveal(share_4k_leaf_step); reveal(share_4k_leaf_step_pre); },
        _ => {},
    }
}

/// A step of the `create` family keeps the PCID of every process alive before and after it.
pub proof fn create_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires create_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter {
        new_thread_enter_to_process_enter_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter {
        new_process_share_pcid_enter_to_container_enter_steps_implies_process_pcids_kept(l, u, u2, d);
    } else {
        new_container_publish_to_share_4k_leaf_steps_implies_process_pcids_kept(l, u, u2, d);
    }
}

/// The labels of the `ipc` family.
pub open spec fn ipc_label(l: StepLabel) -> bool {
    ||| l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff || l is IpcAcceptCall || l is IpcReplyHandoff || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed
    ||| l is IpcEndpointTransit || l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade
    ||| l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyWake || l is SetPager
}

/// `ipc_step_implies_process_pcids_kept` for the labels `IpcBlock`, `IpcRendezvous`, `IpcCallHandoff`, `IpcAcceptCall`,
/// `IpcReplyHandoff`, `IpcEndpointTransit`.
proof fn ipc_block_to_endpoint_transit_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff || l is IpcAcceptCall || l is IpcReplyHandoff || l is IpcEndpointTransit,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcBlock { .. } => { reveal(kernel_u_ipc_block_changed); },
        StepLabel::IpcRendezvous { .. } => { reveal(kernel_u_ipc_rendezvous_changed); },
        StepLabel::IpcCallHandoff { .. } => { reveal(kernel_u_ipc_call_handoff_changed); },
        StepLabel::IpcAcceptCall { .. } => { reveal(kernel_u_ipc_accept_call_changed); },
        StepLabel::IpcReplyHandoff { .. } => { reveal(kernel_u_ipc_reply_handoff_changed); },
        StepLabel::IpcEndpointTransit { .. } => { reveal(ipc_endpoint_transit_step); },
        _ => {},
    }
}

/// `ipc_step_implies_process_pcids_kept` for the labels `IpcEndpointFinish`, `IpcPagesEnter`, `IpcPagesLockTables`,
/// `IpcPagesCheck`, `IpcPagesDowngrade`, `IpcPagesUnlockTables`.
proof fn ipc_endpoint_finish_to_pages_unlock_tables_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_exit_step); },
        StepLabel::IpcPagesEnter { .. } => { reveal(ipc_pages_enter_step); },
        StepLabel::IpcPagesLockTables { .. } => { reveal(ipc_pages_lock_tables_step); },
        StepLabel::IpcPagesCheck { .. } => { reveal(ipc_pages_check_step); },
        StepLabel::IpcPagesDowngrade => { reveal(ipc_pages_downgrade_step); },
        StepLabel::IpcPagesUnlockTables => { reveal(ipc_pages_unlock_tables_step); },
        _ => {},
    }
}

/// `ipc_step_implies_process_pcids_kept` for the labels `IpcPagesFinish`, `IpcReplyDanglingCallerLocked`,
/// `IpcReplyDanglingCallerFreed`, `IpcReplyWake`, `SetPager`.
proof fn ipc_pages_finish_to_set_pager_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is IpcPagesFinish || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is IpcReplyWake || l is SetPager,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcPagesFinish { .. } => { reveal(ipc_pages_exit_step); },
        StepLabel::IpcReplyDanglingCallerLocked => { reveal(ipc_reply_dangling_caller_locked_step); },
        StepLabel::IpcReplyDanglingCallerFreed => { reveal(ipc_reply_dangling_caller_freed_step); },
        StepLabel::IpcReplyWake { .. } => { reveal(ipc_reply_wake_step); },
        StepLabel::SetPager { .. } => { reveal(set_pager_step); },
        _ => {},
    }
}

/// A step of the `ipc` family keeps the PCID of every process alive before and after it.
pub proof fn ipc_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires ipc_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff || l is IpcAcceptCall || l is IpcReplyHandoff || l is IpcEndpointTransit {
        ipc_block_to_endpoint_transit_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables {
        ipc_endpoint_finish_to_pages_unlock_tables_steps_implies_process_pcids_kept(l, u, u2, d);
    } else {
        ipc_pages_finish_to_set_pager_steps_implies_process_pcids_kept(l, u, u2, d);
    }
}

/// The labels of the pager family: `share_caller_4k` and `unmap_caller_4k`, which act on the page table of the running thread's
/// recorded caller.
pub open spec fn pager_label(l: StepLabel) -> bool {
    ||| l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter
    ||| l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed || l is UnmapCaller4kRefund || l is UnmapCaller4kExit
}

/// `pager_step_implies_process_pcids_kept` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`, `ShareCaller4kDowngrade`,
/// `ShareCaller4kExit`, `ShareCaller4kRelease`, `UnmapCaller4kEnter`.
proof fn share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::ShareCaller4kHold { .. } => { reveal(share_caller_4k_hold_step); },
        StepLabel::ShareCaller4kEnter { .. } => { reveal(share_caller_4k_enter_step); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step); },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step); },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step); },
        StepLabel::UnmapCaller4kEnter { .. } => { reveal(unmap_caller_4k_enter_step); },
        _ => {},
    }
}

/// `pager_step_implies_process_pcids_kept` for the labels `UnmapCaller4kLeaf`, `UnmapCaller4kTlbFlush`,
/// `UnmapCaller4kTlbVaFlush`, `UnmapCaller4kFlushed`, `UnmapCaller4kRefund`, `UnmapCaller4kExit`.
proof fn unmap_caller_4k_leaf_to_exit_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed || l is UnmapCaller4kRefund || l is UnmapCaller4kExit,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(caller_process_tlb_flush_step); },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(kernel_u_cpu_tlb_va_flushed); reveal(caller_process_tlb_va_flush_step); },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_record_flush_step); },
        StepLabel::UnmapCaller4kRefund => { reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step); },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
}

/// A step of the pager family keeps the PCID of every process alive before and after it.
pub proof fn pager_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires pager_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter {
        share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_process_pcids_kept(l, u, u2, d);
    } else {
        unmap_caller_4k_leaf_to_exit_steps_implies_process_pcids_kept(l, u, u2, d);
    }
}

/// The labels of the `kill_container` family.
pub open spec fn kill_container_label(l: StepLabel) -> bool {
    ||| l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu || l is KillContainerPages
    ||| l is KillContainerMovePage || l is KillContainerRetireStage || l is KillContainerRetire || l is KillContainerFinish
}

/// A step of the `kill_container` family keeps the PCID of every process alive before and after it.
pub proof fn kill_container_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires kill_container_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillContainerEnter { .. } => { reveal(kill_container_enter_step); },
        StepLabel::KillContainerMarkChild => { reveal(kill_container_mark_child_step); },
        StepLabel::KillContainerMarkRoot => { reveal(kill_container_mark_root_step); },
        StepLabel::KillContainerRetireRoot => { reveal(kill_container_retire_root_step); },
        StepLabel::KillContainerCpus => { reveal(kill_container_mark_cpu_set_step); },
        StepLabel::KillContainerMoveCpu => { reveal(kill_container_move_cpu_step); },
        StepLabel::KillContainerPages => { reveal(kill_container_start_pages_step); },
        StepLabel::KillContainerMovePage { .. } => { reveal(kill_container_move_page_step); },
        StepLabel::KillContainerRetireStage => { reveal(kill_container_start_retire_step); },
        StepLabel::KillContainerRetire => { reveal(kill_container_retire_step); },
        StepLabel::KillContainerFinish => { reveal(kill_container_exit_step); },
        _ => {},
    }
}

/// The labels of the `kill_process` family.
pub open spec fn kill_process_label(l: StepLabel) -> bool {
    ||| l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDangling || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint
    ||| l is KillProcessMarkCpu || l is KillProcessCpuToIdle || l is KillProcessUnlink || l is KillProcessDescriptorDropped || l is KillProcessCallerWoken || l is KillProcessDanglingReclaimed
    ||| l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions
    ||| l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim
    ||| l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish
}

/// A cut or dead-caller lock step of the kill keeps the PCID of every process alive before and after it.
pub proof fn kill_process_cut_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller, labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is KillProcessDanglingCallerWoken { reveal(kill_process_dangling_caller_woken_step); }
    else if l is KillProcessDanglingCallerFreed { reveal(kill_process_dangling_caller_freed_step); reveal(kill_process_middle_step_pre); }
    else { reveal(kill_process_lock_dead_caller_step); }
}

/// `kill_process_step_implies_process_pcids_kept` for the labels `KillProcessEnter`, `KillProcessMarkChild`,
/// `KillProcessDanglingCallerWoken`, `KillProcessDanglingCallerFreed`, `KillProcessLockDeadCaller`, `KillProcessDangling`.
proof fn kill_process_enter_to_dangling_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDangling,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step); },
        StepLabel::KillProcessMarkChild => { reveal(kill_process_mark_child_step); },
        StepLabel::KillProcessDanglingCallerWoken => { kill_process_cut_step_implies_process_pcids_kept(l, u, u2, d); },
        StepLabel::KillProcessDanglingCallerFreed => { kill_process_cut_step_implies_process_pcids_kept(l, u, u2, d); },
        StepLabel::KillProcessLockDeadCaller => { kill_process_cut_step_implies_process_pcids_kept(l, u, u2, d); },
        StepLabel::KillProcessDangling => { reveal(kill_process_make_dangling_step); },
        _ => {},
    }
}

/// `kill_process_step_implies_process_pcids_kept` for the labels `KillProcessMarkThread`, `KillProcessDequeueScheduled`,
/// `KillProcessDequeueEndpoint`, `KillProcessMarkCpu`, `KillProcessCpuToIdle`, `KillProcessUnlink`, `KillProcessDescriptorDropped`.
proof fn kill_process_mark_thread_to_descriptor_dropped_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint
        || l is KillProcessMarkCpu || l is KillProcessCpuToIdle || l is KillProcessUnlink || l is KillProcessDescriptorDropped,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillProcessMarkThread => { reveal(kill_process_mark_thread_step); },
        StepLabel::KillProcessDequeueScheduled => { reveal(kill_process_kill_scheduled_victim_step); },
        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_kill_waiting_victim_step); },
        StepLabel::KillProcessMarkCpu => { reveal(kill_process_mark_running_victim_cpu_step); },
        StepLabel::KillProcessCpuToIdle => { reveal(kill_process_kill_running_victim_step); },
        StepLabel::KillProcessUnlink => { reveal(kill_process_unlink_step); },
        StepLabel::KillProcessDescriptorDropped => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        _ => {},
    }
}

/// `kill_process_step_implies_process_pcids_kept` for the labels `KillProcessDeadCallerLocked`, `KillProcessDeadCallerFreed`,
/// `KillProcessWaitingDescriptorDropped`, `KillProcessWaitingEndpointReleased`, `KillProcessWaitingEndpointReleasedToKiller`,
/// `KillProcessCallerWoken`.
proof fn kill_process_dead_caller_locked_to_caller_woken_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillProcessDeadCallerLocked => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessDeadCallerFreed => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessWaitingDescriptorDropped => { kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d); },
        StepLabel::KillProcessWaitingEndpointReleased => { kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d); },
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => { kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d); },
        StepLabel::KillProcessCallerWoken => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        _ => {},
    }
}

/// `kill_process_step_implies_process_pcids_kept` for the labels `KillProcessDanglingReclaimed`, `KillProcessEndpointReleased`,
/// `KillProcessDanglingReclaimedToKiller`, `KillProcessEndpointReleasedToKiller`, `KillProcessLockTable`,
/// `KillProcessTableHidden`.
proof fn kill_process_dangling_reclaimed_to_table_hidden_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessDanglingReclaimed || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillProcessDanglingReclaimed => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessEndpointReleased => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessDanglingReclaimedToKiller => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessEndpointReleasedToKiller => { killed_thread_reclaim_implies_process_pcids_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessLockTable => { reveal(kill_process_lock_table_step); },
        StepLabel::KillProcessTableHidden => { reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); },
        _ => {},
    }
}

/// `kill_process_step_implies_process_pcids_kept` for the labels `KillProcessTlbCleared`, `KillProcessFlushed`,
/// `KillProcessUnownFunctions`, `KillProcessIommuLeaf`, `KillProcessRefund`, `KillProcessQuota`.
proof fn kill_process_tlb_cleared_to_quota_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillProcessTlbCleared => { reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::KillProcessFlushed => { reveal(kill_process_record_flush_step); },
        StepLabel::KillProcessUnownFunctions => { reveal(kernel_u_process_pci_functions_released); reveal(kill_process_unown_functions_step); },
        StepLabel::KillProcessIommuLeaf => { reveal(kernel_u_process_iommu_leaf_removed); reveal(kill_process_iommu_leaf_step); },
        StepLabel::KillProcessRefund => {
            reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_process_quota_increased); reveal(kill_process_refund_step);
        },
        StepLabel::KillProcessQuota => { reveal(kill_process_return_quota_step); },
        _ => {},
    }
}

/// `kill_process_step_implies_process_pcids_kept` for the labels `KillProcessUnlockTable`, `KillProcessZombify`,
/// `KillProcessZombieVictim`, `KillProcessZombieRetire`, `KillProcessRetire`, `KillProcessFinish`.
proof fn kill_process_unlock_table_to_finish_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::KillProcessUnlockTable => { reveal(kill_process_unlock_table_step); },
        StepLabel::KillProcessZombify => { reveal(kill_process_zombify_step); },
        StepLabel::KillProcessZombieVictim => { reveal(kill_process_kill_zombie_victim_step); },
        StepLabel::KillProcessZombieRetire => { reveal(kill_process_start_retire_zombie_step); },
        StepLabel::KillProcessRetire => { reveal(kill_process_retire_step); },
        StepLabel::KillProcessFinish => { reveal(kill_process_exit_step); },
        _ => {},
    }
}

/// A step of the `kill_process` family keeps the PCID of every process alive before and after it.
pub proof fn kill_process_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires kill_process_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDangling {
        kill_process_enter_to_dangling_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint
        || l is KillProcessMarkCpu || l is KillProcessCpuToIdle || l is KillProcessUnlink || l is KillProcessDescriptorDropped {
        kill_process_mark_thread_to_descriptor_dropped_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken {
        kill_process_dead_caller_locked_to_caller_woken_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is KillProcessDanglingReclaimed || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden {
        kill_process_dangling_reclaimed_to_table_hidden_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota {
        kill_process_tlb_cleared_to_quota_steps_implies_process_pcids_kept(l, u, u2, d);
    } else {
        kill_process_unlock_table_to_finish_steps_implies_process_pcids_kept(l, u, u2, d);
    }
}

/// The labels of the `thread_exit` family.
pub open spec fn thread_exit_label(l: StepLabel) -> bool {
    ||| l is ThreadExitEnter || l is ThreadExitEnterHeld || l is ThreadExitDanglingCallerLocked
    ||| l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable || l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown
    ||| l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish
    ||| l is ThreadExitZombie
}

/// `thread_exit_step_implies_process_pcids_kept` for the labels `ThreadExitDanglingCallerLocked`, `ThreadExitEnterHeld`,
/// `ThreadExitEnter`, `ThreadExitDrop`, `ThreadExitRelease`, `ThreadExitLockTable`.
proof fn thread_exit_dangling_caller_locked_to_lock_table_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is ThreadExitDanglingCallerLocked || l is ThreadExitEnterHeld || l is ThreadExitEnter || l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::ThreadExitDanglingCallerLocked => { reveal(thread_exit_dangling_caller_locked_step); },
        StepLabel::ThreadExitEnterHeld => { reveal(thread_exit_enter_step); },
        StepLabel::ThreadExitEnter => { reveal(thread_exit_enter_step); },
        StepLabel::ThreadExitDrop => { reveal(thread_exit_drop_step); },
        StepLabel::ThreadExitRelease => { reveal(kernel_u_endpoint_released); reveal(thread_exit_release_step); },
        StepLabel::ThreadExitLockTable => { reveal(thread_exit_lock_table_step); },
        _ => {},
    }
}

/// `thread_exit_step_implies_process_pcids_kept` for the labels `ThreadExitTableHidden`, `ThreadExitTlbFlush`,
/// `ThreadExitFlushed`, `ThreadExitUnown`, `ThreadExitIommuLeaf`.
proof fn thread_exit_table_hidden_to_iommu_leaf_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::ThreadExitTableHidden => { reveal(process_pagetable_lowest_l4_hidden); },
        StepLabel::ThreadExitTlbFlush => { reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); },
        StepLabel::ThreadExitFlushed => { reveal(thread_exit_record_flush_step); },
        StepLabel::ThreadExitUnown => { reveal(kernel_u_process_pci_functions_released); reveal(thread_exit_unown_functions_step); },
        StepLabel::ThreadExitIommuLeaf => { reveal(kernel_u_process_iommu_leaf_removed); reveal(thread_exit_iommu_leaf_step); },
        _ => {},
    }
}

/// `thread_exit_step_implies_process_pcids_kept` for the labels `ThreadExitRefund`, `ThreadExitQuota`, `ThreadExitUnlockTable`,
/// `ThreadExitFinish`, `ThreadExitZombie`.
proof fn thread_exit_refund_to_zombie_steps_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie,
        labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    match l {
        StepLabel::ThreadExitRefund => {
            reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(thread_exit_refund_step);
        },
        StepLabel::ThreadExitQuota => { reveal(thread_exit_return_quota_step); },
        StepLabel::ThreadExitUnlockTable => { reveal(thread_exit_unlock_table_step); },
        StepLabel::ThreadExitFinish => { reveal(kernel_u_thread_exit_changed); reveal(thread_exit_exit_step); },
        StepLabel::ThreadExitZombie => { reveal(thread_exit_zombify_step); },
        _ => {},
    }
}

/// A step of the `thread_exit` family keeps the PCID of every process alive before and after it.
pub proof fn thread_exit_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires thread_exit_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if l is ThreadExitDanglingCallerLocked || l is ThreadExitEnterHeld || l is ThreadExitEnter || l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable {
        thread_exit_dangling_caller_locked_to_lock_table_steps_implies_process_pcids_kept(l, u, u2, d);
    } else if l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf {
        thread_exit_table_hidden_to_iommu_leaf_steps_implies_process_pcids_kept(l, u, u2, d);
    } else {
        thread_exit_refund_to_zombie_steps_implies_process_pcids_kept(l, u, u2, d);
    }
}

/// A kernel step that is no hardware step keeps the PCID of every process alive before and after it.
pub proof fn kernel_step_implies_process_pcids_kept(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires !hardware_label(l), labeled_step(l, u, u2, d),
    ensures process_pcids_kept(u, u2),
{
    if map_4k_label(l) { map_4k_step_implies_process_pcids_kept(l, u, u2, d); }
    else if map_2m_label(l) { map_2m_step_implies_process_pcids_kept(l, u, u2, d); }
    else if map_1g_label(l) { map_1g_step_implies_process_pcids_kept(l, u, u2, d); }
    else if iommu_label(l) { iommu_step_implies_process_pcids_kept(l, u, u2, d); }
    else if quota_cpu_label(l) { quota_cpu_step_implies_process_pcids_kept(l, u, u2, d); }
    else if container_lock_label(l) { container_lock_step_implies_process_pcids_kept(l, u, u2, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_process_pcids_kept(l, u, u2, d); }
    else if create_label(l) { create_step_implies_process_pcids_kept(l, u, u2, d); }
    else if ipc_label(l) { ipc_step_implies_process_pcids_kept(l, u, u2, d); }
    else if pager_label(l) { pager_step_implies_process_pcids_kept(l, u, u2, d); }
    else if kill_container_label(l) { kill_container_step_implies_process_pcids_kept(l, u, u2, d); }
    else if kill_process_label(l) { kill_process_step_implies_process_pcids_kept(l, u, u2, d); }
    else { thread_exit_step_implies_process_pcids_kept(l, u, u2, d); }
}
} // verus!
