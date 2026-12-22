//! The CPU TLB step facts (`cpu_tlb_step_facts`) of every kernel and hardware step, proved per label family from the step
//! specifications, given the IOTLB step facts of the same step.
use vstd::prelude::*;
use crate::*;
use crate::pcid::*;
use crate::iotlb::*;
use crate::ni::*;
use crate::iotlb_special::*;
use crate::iotlb_steps::*;
use crate::cpu_tlb::*;
use crate::cpu_tlb_special::*;
use crate::drain::*;
use crate::iotlb_steps::pager_label;
use veriflat_noninterference::{in_domain, steps_in_domain};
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

/// A step of the `map_4k` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn map_4k_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires map_4k_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::Mmap4kHold { .. } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kEnter { .. } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kEnter { .. } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(kernel_u_cpu_tlb_va_flushed); reveal(current_process_tlb_va_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            let range = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range;
            current_process_tlb_va_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s, range.start, range.len, false);
        },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `map_2m` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn map_2m_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires map_2m_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::Mmap2mHold { .. } => { reveal(mmap_2m_hold_step_pre); reveal(mmap_hold_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mEnter { .. } => { reveal(mmap_2m_enter_step_pre); reveal(mmap_2m_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step_pre); reveal(mmap_2m_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); reveal(mmap_2m_downgrade_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); reveal(mmap_2m_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mL1Reclaim => { reveal(mmap_2m_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); reveal(mmap_2m_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mEnter { .. } => { reveal(unmap_2m_enter_step_pre); reveal(unmap_2m_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); reveal(unmap_2m_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); reveal(kernel_u_cpu_tlb_va_flushed); reveal(current_process_tlb_va_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            let range = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap2m_range;
            current_process_tlb_va_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s, range.start, range.len, true);
        },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); reveal(unmap_2m_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mRefund => { reveal(unmap_2m_refund_step_pre); reveal(kernel_u_container_quota_2m_increased); reveal(unmap_2m_refund_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); reveal(unmap_2m_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `map_1g` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn map_1g_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires map_1g_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::Mmap1gEnter { .. } => { reveal(mmap_1g_enter_step_pre); reveal(mmap_1g_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step_pre); reveal(mmap_1g_hide_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_flush_step_pre); reveal(mmap_1g_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gReclaim => { reveal(mmap_1g_reclaim_step_pre); reveal(kernel_u_container_quota_4k_increased); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step_pre); reveal(mmap_1g_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step_pre); reveal(mmap_1g_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gEnter { .. } => { reveal(unmap_1g_enter_step_pre); reveal(unmap_1g_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step_pre); reveal(unmap_1g_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_flush_step_pre); reveal(unmap_1g_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gRefund => { reveal(unmap_1g_refund_step_pre); reveal(kernel_u_container_quota_1g_increased); reveal(unmap_1g_refund_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_refund_step_pre); reveal(unmap_1g_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `iommu` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn iommu_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires iommu_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::IommuMap4kEnter { .. } => { reveal(iommu_map_4k_enter_step_pre); reveal(iommu_map_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step_pre); reveal(iommu_map_4k_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step_pre); reveal(iommu_map_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kEnter { .. } => { reveal(iommu_unmap_4k_enter_step_pre); reveal(iommu_unmap_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step_pre); reveal(iommu_unmap_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step_pre); reveal(iommu_unmap_4k_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kRefund => { reveal(iommu_unmap_4k_refund_step_pre); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step_pre); reveal(iommu_unmap_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_cpu_tlb_step_facts` for the labels `AllocQuota4k`, `AllocThreadQuota4k`, `AllocQuota2m`,
/// `AllocThreadQuota2m`, `AllocQuota1g`, `AllocThreadQuota1g`.
proof fn alloc_quota_4k_to_thread_quota_1g_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::AllocQuota4k { .. } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocThreadQuota4k { .. } => { reveal(alloc_thread_quota_4k_step_pre); reveal(kernel_u_process2thread_quota_4k_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocQuota2m { .. } => { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocThreadQuota2m { .. } => { reveal(alloc_thread_quota_2m_step_pre); reveal(kernel_u_process2thread_quota_2m_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocQuota1g { .. } => { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocThreadQuota1g { .. } => { reveal(alloc_thread_quota_1g_step_pre); reveal(kernel_u_process2thread_quota_1g_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_cpu_tlb_step_facts` for the labels `ReturnQuota4k`, `ReturnThreadQuota4k`, `ReturnQuota2m`,
/// `ReturnThreadQuota2m`, `ReturnQuota1g`.
proof fn return_quota_4k_to_1g_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnQuota4k { .. } => { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnThreadQuota4k { .. } => { reveal(return_thread_quota_4k_step_pre); reveal(kernel_u_thread2process_quota_4k_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnQuota2m { .. } => { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnThreadQuota2m { .. } => { reveal(return_thread_quota_2m_step_pre); reveal(kernel_u_thread2process_quota_2m_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnQuota1g { .. } => { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_cpu_tlb_step_facts` for the labels `ReturnThreadQuota1g`, `Schedule`, `Merge2m`, `Split2m`,
/// `RebalancePull`.
proof fn return_thread_quota_1g_to_rebalance_pull_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnThreadQuota1g { .. } => { reveal(return_thread_quota_1g_step_pre); reveal(kernel_u_thread2process_quota_1g_moved); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Schedule { .. } => { reveal(schedule_step_pre); reveal(kernel_u_context_switch_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            cpu_tlbs_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, l->Schedule_flushed_pcid, match l->Schedule_flushed_pcid { Some(p) => u.cpu_tlb.insert((d, p), u2.cpu_tlb[(d, p)]), None => u.cpu_tlb }); ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Merge2m => { cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Split2m => { cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::RebalancePull => { reveal(rebalance_pull_step_pre); reveal(kernel_u_rebalance_pull_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_cpu_tlb_step_facts` for the labels `OrphanPull`, `CpuOfflineRequest`, `CpuOfflineCheckHold`,
/// `CpuOfflineCheck`, `CpuOfflineCheckRelease`.
proof fn orphan_pull_to_cpu_offline_check_release_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::OrphanPull { .. } => { reveal(rebalance_orphan_pull_step_pre); reveal(kernel_u_rebalance_orphan_pull_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineRequest { .. } => { reveal(cpu_offline_request_step_pre); reveal(kernel_u_cpu_offline_request_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step_pre); reveal(cpu_offline_check_hold_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineCheck { .. } => { reveal(cpu_offline_check_go_off_step_pre); reveal(kernel_u_cpu_went_off); cpu_ownership_wf_implies_current_objects_live(u, d);
            cpu_went_off_implies_entries_kept_or_present(u, u2, d, l->CpuOfflineCheck_flushed_default_pcid); ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step_pre); reveal(cpu_offline_check_release_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_cpu_tlb_step_facts` for the labels `CpuOnline`, `CpuOfflineRequestChild`, `CpuOnlineChild`,
/// `PciAttach`, `PciClaim`.
proof fn cpu_online_to_pci_claim_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is CpuOnline || l is CpuOfflineRequestChild || l is CpuOnlineChild || l is PciAttach || l is PciClaim,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::CpuOnline { .. } => { reveal(cpu_online_step_pre); reveal(kernel_u_cpu_online_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineRequestChild { .. } => { reveal(cpu_offline_request_child_step_pre); reveal(kernel_u_cpu_offline_request_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOnlineChild { .. } => { reveal(cpu_online_child_step_pre); reveal(kernel_u_cpu_online_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::PciAttach { .. } => { reveal(pci_attach_dma_step_pre); reveal(kernel_u_pci_attach_dma_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::PciClaim { .. } => { reveal(pci_claim_step_pre); reveal(kernel_u_pci_claim_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `quota_cpu` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn quota_cpu_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires quota_cpu_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g {
        alloc_quota_4k_to_thread_quota_1g_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g {
        return_quota_4k_to_1g_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull {
        return_thread_quota_1g_to_rebalance_pull_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease {
        orphan_pull_to_cpu_offline_check_release_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else {
        cpu_online_to_pci_claim_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    }
}

/// `pci_bar_step_implies_cpu_tlb_step_facts` for the labels `MapPciBar4kEnter`, `MapPciBar4kDirectory`, `MapPciBar4kExit`,
/// `MapPciBar2mEnter`, `MapPciBar2mDirectory`, `MapPciBar2mFlush`.
proof fn map_pci_bar_4k_enter_to_2m_flush_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::MapPciBar4kEnter { .. } => { reveal(map_pci_bar_4k_enter_step_pre); reveal(map_pci_bar_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step_pre); reveal(map_pci_bar_4k_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar4kExit { .. } => { reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mEnter { .. } => { reveal(map_pci_bar_2m_enter_step_pre); reveal(map_pci_bar_2m_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step_pre); reveal(map_pci_bar_2m_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `pci_bar_step_implies_cpu_tlb_step_facts` for the labels `MapPciBar2mFlushed`, `MapPciBar2mL1Reclaim`, `MapPciBar2mExit`,
/// `UnmapPciBar4kHide`, `UnmapPciBar4kFlush`, `UnmapPciBar4kFlushed`.
proof fn map_pci_bar_2m_flushed_to_unmap_pci_bar_4k_flushed_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_l1_step_pre); reveal(map_pci_bar_2m_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mL1Reclaim => { reveal(map_pci_bar_2m_l1_step_pre); reveal(kernel_u_container_quota_4k_increased); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mExit { .. } => { reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar4kHide { .. } => { reveal(unmap_pci_bar_4k_hide_step_pre); reveal(unmap_pci_bar_4k_hide_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_flush_step_pre); reveal(unmap_pci_bar_4k_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `pci_bar_step_implies_cpu_tlb_step_facts` for the labels `UnmapPciBar4kExit`, `UnmapPciBar2mHide`, `UnmapPciBar2mFlush`,
/// `UnmapPciBar2mFlushed`, `UnmapPciBar2mExit`.
proof fn unmap_pci_bar_4k_exit_to_2m_exit_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is UnmapPciBar4kExit || l is UnmapPciBar2mHide || l is UnmapPciBar2mFlush || l is UnmapPciBar2mFlushed || l is UnmapPciBar2mExit,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::UnmapPciBar4kExit { .. } => { reveal(unmap_pci_bar_4k_exit_step_pre); reveal(unmap_pci_bar_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mHide { .. } => { reveal(unmap_pci_bar_2m_hide_step_pre); reveal(unmap_pci_bar_2m_hide_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_flush_step_pre); reveal(unmap_pci_bar_2m_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mExit { .. } => { reveal(unmap_pci_bar_2m_exit_step_pre); reveal(unmap_pci_bar_2m_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `pci_bar` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn pci_bar_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires pci_bar_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush {
        map_pci_bar_4k_enter_to_2m_flush_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed {
        map_pci_bar_2m_flushed_to_unmap_pci_bar_4k_flushed_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else {
        unmap_pci_bar_4k_exit_to_2m_exit_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    }
}

/// `create_step_implies_cpu_tlb_step_facts` for the labels `NewThreadEnter`, `NewThreadFinish`, `NewEndpointEnter`,
/// `NewEndpointFinish`, `NewProcessEnter`.
proof fn new_thread_enter_to_process_enter_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::NewThreadEnter { .. } => { reveal(new_thread_enter_step_pre); reveal(new_thread_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewThreadFinish => { reveal(new_thread_exit_step_pre); reveal(kernel_u_new_thread_changed); reveal(new_thread_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewEndpointEnter { .. } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(kernel_u_new_endpoint_changed); reveal(new_endpoint_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewProcessEnter { .. } => { reveal(new_process_enter_step_pre); reveal(new_process_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `create_step_implies_cpu_tlb_step_facts` for the labels `NewProcessSharePcidEnter`, `NewProcessPublish`, `NewProcessFinish`,
/// `NewContainerEnter`.
proof fn new_process_share_pcid_enter_to_container_enter_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::NewProcessSharePcidEnter { .. } => { reveal(new_process_share_pcid_enter_step_pre); reveal(new_process_share_pcid_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewProcessPublish => { reveal(new_process_publish_step_pre); reveal(new_process_publish_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewProcessFinish => { reveal(new_process_exit_step_pre); reveal(kernel_u_new_thread_changed); reveal(new_process_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewContainerEnter { .. } => { reveal(new_container_enter_step_pre); reveal(new_container_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `create_step_implies_cpu_tlb_step_facts` for the labels `NewContainerPublish`, `NewContainerFinish`, `Share4kDirectory`,
/// `Share4kLeaf`.
proof fn new_container_publish_to_share_4k_leaf_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is NewContainerPublish || l is NewContainerFinish || l is Share4kDirectory || l is Share4kLeaf,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::NewContainerPublish => { reveal(new_container_publish_step_pre); reveal(kernel_u_container_root_created); reveal(new_container_publish_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_kept_implies_entries_kept_or_present(u, u2); cpu_owners_kept_or_off_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewContainerFinish => { reveal(new_container_exit_step_pre); reveal(kernel_u_new_thread_changed); reveal(new_container_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); reveal(share_4k_directory_at); reveal(share_4k_directory_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_at); reveal(share_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `create` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn create_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires create_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter {
        new_thread_enter_to_process_enter_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter {
        new_process_share_pcid_enter_to_container_enter_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else {
        new_container_publish_to_share_4k_leaf_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    }
}

/// A step of the `ipc` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn ipc_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires ipc_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcBlock { .. } => { reveal(ipc_block_step_pre); reveal(kernel_u_ipc_block_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            cpu_tlbs_default_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, l->IpcBlock_flushed_default_pcid); ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcRendezvous { .. } => { ipc_rendezvous_implies_cpu_tlb_step_facts(l, u, u2, d, s); },
        StepLabel::IpcCallHandoff { .. } => { reveal(ipc_call_handoff_step_pre); reveal(kernel_u_ipc_call_handoff_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            cpu_tlbs_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, l->IpcCallHandoff_flushed_pcid, match l->IpcCallHandoff_flushed_pcid { Some(p) => u.cpu_tlb.insert((d, p), u2.cpu_tlb[(d, p)]), None => u.cpu_tlb }); ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcAcceptCall { .. } => { reveal(ipc_accept_call_step_pre); reveal(kernel_u_ipc_accept_call_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyHandoff { .. } => { reveal(ipc_reply_handoff_step_pre); reveal(kernel_u_ipc_reply_handoff_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
            cpu_tlbs_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, l->IpcReplyHandoff_flushed_pcid, match l->IpcReplyHandoff_flushed_pcid { Some(p) => u.cpu_tlb.insert((d, p), u2.cpu_tlb[(d, p)]), None => u.cpu_tlb }); ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcEndpointTransit { .. } => { reveal(ipc_endpoint_transit_step_pre); reveal(ipc_endpoint_transit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => { ipc_step_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s); },
    }
}

/// `ipc_step_implies_cpu_tlb_step_facts_rest` for the labels `IpcEndpointFinish`, `IpcPagesEnter`, `IpcPagesLockTables`,
/// `IpcPagesCheck`, `IpcPagesDowngrade`, `IpcPagesUnlockTables`.
proof fn ipc_endpoint_finish_to_pages_unlock_tables_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_exit_step_pre); reveal(ipc_endpoint_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesEnter { .. } => { reveal(ipc_pages_enter_step_pre); reveal(ipc_pages_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesLockTables { .. } => { reveal(ipc_pages_lock_tables_step_pre); reveal(ipc_pages_lock_tables_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesCheck { .. } => { reveal(ipc_pages_check_step_pre); reveal(ipc_pages_check_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesDowngrade => { reveal(ipc_pages_downgrade_step_pre); reveal(ipc_pages_downgrade_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesUnlockTables => { reveal(ipc_pages_unlock_tables_step_pre); reveal(ipc_pages_unlock_tables_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `ipc_step_implies_cpu_tlb_step_facts_rest` for the labels `IpcPagesFinish`, `IpcReplyDanglingCallerLocked`,
/// `IpcReplyDanglingCallerFreed`, `IpcReplyWake`, `SetPager`.
proof fn ipc_pages_finish_to_set_pager_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is IpcPagesFinish || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is IpcReplyWake || l is SetPager,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcPagesFinish { .. } => { reveal(ipc_pages_exit_step_pre); reveal(ipc_pages_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyDanglingCallerLocked => { reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_locked_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyDanglingCallerFreed => { reveal(ipc_reply_wake_take_over_step_pre); reveal(ipc_reply_dangling_caller_freed_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyWake { .. } => { reveal(ipc_reply_wake_step_pre); reveal(ipc_reply_wake_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::SetPager { .. } => { reveal(set_pager_step_pre); reveal(set_pager_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// The remaining labels of the family.
pub proof fn ipc_step_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires (l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyWake || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is SetPager), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables {
        ipc_endpoint_finish_to_pages_unlock_tables_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    } else {
        ipc_pages_finish_to_set_pager_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// `pager_step_implies_cpu_tlb_step_facts` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`, `ShareCaller4kDowngrade`,
/// `ShareCaller4kExit`, `ShareCaller4kRelease`, `UnmapCaller4kEnter`.
proof fn share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::ShareCaller4kHold { .. } => { reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kEnter { .. } => { reveal(share_caller_4k_enter_step_pre); reveal(share_caller_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); reveal(share_caller_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kEnter { .. } => { reveal(unmap_caller_4k_enter_step_pre); reveal(unmap_caller_4k_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `pager_step_implies_cpu_tlb_step_facts` for the labels `UnmapCaller4kLeaf`, `UnmapCaller4kTlbFlush`,
/// `UnmapCaller4kTlbVaFlush`, `UnmapCaller4kFlushed`, `UnmapCaller4kRefund`, `UnmapCaller4kExit`.
proof fn unmap_caller_4k_leaf_to_exit_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed || l is UnmapCaller4kRefund || l is UnmapCaller4kExit,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); reveal(unmap_caller_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(caller_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            caller_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); reveal(kernel_u_cpu_tlb_va_flushed); reveal(caller_process_tlb_va_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            let range = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range;
            caller_process_tlb_va_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s, range.start, range.len, false);
        },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); reveal(unmap_caller_4k_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kRefund => { reveal(unmap_caller_4k_refund_step_pre); reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); reveal(unmap_caller_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the pager family keeps the PCID of every process alive before and after it.
pub proof fn pager_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires pager_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter {
        share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else {
        unmap_caller_4k_leaf_to_exit_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    }
}

/// `kill_container_step_implies_cpu_tlb_step_facts` for the labels `KillContainerEnter`, `KillContainerMarkChild`,
/// `KillContainerMarkRoot`, `KillContainerRetireRoot`, `KillContainerCpus`, `KillContainerMoveCpu`.
proof fn kill_container_enter_to_move_cpu_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillContainerEnter { .. } => { reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMarkChild => { reveal(kill_container_middle_step_pre); reveal(kill_container_mark_child_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMarkRoot => { reveal(kill_container_middle_step_pre); reveal(kill_container_mark_root_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerRetireRoot => { reveal(kill_container_middle_step_pre); reveal(kill_container_retire_root_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerCpus => { reveal(kill_container_middle_step_pre); reveal(kill_container_mark_cpu_set_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMoveCpu => { kill_container_move_cpu_implies_cpu_tlb_step_facts(l, u, u2, d, s); },
        _ => {},
    }
}

/// `kill_container_step_implies_cpu_tlb_step_facts` for the labels `KillContainerPages`, `KillContainerMovePage`,
/// `KillContainerRetireStage`, `KillContainerRetire`, `KillContainerFinish`.
proof fn kill_container_pages_to_finish_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillContainerPages || l is KillContainerMovePage || l is KillContainerRetireStage || l is KillContainerRetire || l is KillContainerFinish,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillContainerPages => { reveal(kill_container_middle_step_pre); reveal(kill_container_start_pages_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMovePage { .. } => { reveal(kill_container_middle_step_pre); reveal(kill_container_move_page_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerRetireStage => { reveal(kill_container_middle_step_pre); reveal(kill_container_start_retire_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerRetire => { reveal(kill_container_middle_step_pre); reveal(kill_container_retire_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerFinish => { reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `kill_container` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn kill_container_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires kill_container_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu {
        kill_container_enter_to_move_cpu_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else {
        kill_container_pages_to_finish_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts` for the labels `KillProcessEnter`, `KillProcessMarkChild`,
/// `KillProcessDanglingCallerWoken`, `KillProcessDanglingCallerFreed`, `KillProcessLockDeadCaller`, `KillProcessDangling`.
proof fn kill_process_enter_to_dangling_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken
        || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDangling,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessMarkChild => { reveal(kill_process_middle_step_pre); reveal(kill_process_mark_child_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingCallerWoken => { reveal(kill_process_middle_step_pre); reveal(kill_process_dangling_caller_woken_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingCallerFreed => { reveal(kill_process_middle_step_pre); reveal(kill_process_dangling_caller_freed_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessLockDeadCaller => { reveal(kill_process_middle_step_pre); reveal(kill_process_lock_dead_caller_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDangling => { reveal(kill_process_middle_step_pre); reveal(kill_process_make_dangling_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts` for the labels `KillProcessMarkThread`, `KillProcessDequeueScheduled`,
/// `KillProcessDequeueEndpoint`, `KillProcessCpuToIdle`, `KillProcessUnlink`.
proof fn kill_process_mark_thread_to_unlink_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessCpuToIdle
        || l is KillProcessUnlink,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessMarkThread => { reveal(kill_process_middle_step_pre); reveal(kill_process_mark_thread_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDequeueScheduled => { reveal(kill_process_middle_step_pre); reveal(kill_process_kill_scheduled_victim_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_middle_step_pre); reveal(kill_process_kill_waiting_victim_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessCpuToIdle => { kill_process_cpu_to_idle_implies_cpu_tlb_step_facts(l, u, u2, d, s); },
        StepLabel::KillProcessUnlink => { reveal(kill_process_middle_step_pre); reveal(kill_process_unlink_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts` for the labels `KillProcessDescriptorDropped`, `KillProcessDeadCallerLocked`,
/// `KillProcessDeadCallerFreed`, `KillProcessWaitingDescriptorDropped`, `KillProcessWaitingEndpointReleased`.
proof fn kill_process_descriptor_dropped_to_waiting_endpoint_released_steps_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU,
    u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessDescriptorDropped || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed
        || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessDescriptorDropped => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDeadCallerLocked => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDeadCallerFreed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessWaitingDescriptorDropped => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessWaitingEndpointReleased => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts` for the labels `KillProcessWaitingEndpointReleasedToKiller`,
/// `KillProcessCallerWoken`, `KillProcessDanglingReclaimed`, `KillProcessEndpointReleased`,
/// `KillProcessDanglingReclaimedToKiller`.
proof fn kill_process_waiting_endpoint_released_to_killer_to_dangling_reclaimed_to_killer_steps_implies_cpu_tlb_step_facts(l: StepLabel,
    u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken || l is KillProcessDanglingReclaimed
        || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessCallerWoken => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingReclaimed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessEndpointReleased => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingReclaimedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `kill_process` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn kill_process_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires kill_process_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed
        || l is KillProcessLockDeadCaller || l is KillProcessDangling {
        kill_process_enter_to_dangling_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessCpuToIdle
        || l is KillProcessUnlink {
        kill_process_mark_thread_to_unlink_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is KillProcessDescriptorDropped || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed
        || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased {
        kill_process_descriptor_dropped_to_waiting_endpoint_released_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else if l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken || l is KillProcessDanglingReclaimed
        || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller {
        kill_process_waiting_endpoint_released_to_killer_to_dangling_reclaimed_to_killer_steps_implies_cpu_tlb_step_facts(l, u, u2, d, s);
    } else {
        kill_process_step_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts_rest` for the labels `KillProcessEndpointReleasedToKiller`,
/// `KillProcessLockTable`, `KillProcessTableHidden`, `KillProcessTlbCleared`, `KillProcessFlushed`.
proof fn kill_process_endpoint_released_to_killer_to_flushed_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden
        || l is KillProcessTlbCleared || l is KillProcessFlushed,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessEndpointReleasedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessLockTable => { reveal(kill_process_middle_step_pre); reveal(kill_process_lock_table_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessTableHidden => { reveal(kill_process_middle_step_pre); reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessTlbCleared => { reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); cpu_ownership_wf_implies_current_objects_live(u, d);
            cpu_tlb_pcid_flushed_implies_entries_kept_or_present(u, u, u2, u.prc_mp[kill_process_target(u, d)].pcid, None); ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessFlushed => { reveal(kill_process_middle_step_pre); reveal(kill_process_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts_rest` for the labels `KillProcessUnownFunctions`, `KillProcessIommuLeaf`,
/// `KillProcessRefund`, `KillProcessQuota`, `KillProcessUnlockTable`.
proof fn kill_process_unown_functions_to_unlock_table_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota
        || l is KillProcessUnlockTable,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessUnownFunctions => { reveal(kill_process_middle_step_pre); reveal(kernel_u_process_pci_functions_released); reveal(kill_process_unown_functions_step); reveal(kernel_u_iotlb_domain_attached_wf); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessIommuLeaf => { reveal(kill_process_middle_step_pre); reveal(kernel_u_process_iommu_leaf_removed); reveal(kill_process_iommu_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessRefund => { reveal(kill_process_middle_step_pre); reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_process_quota_increased); reveal(kill_process_refund_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessQuota => { reveal(kill_process_middle_step_pre); reveal(kill_process_return_quota_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessUnlockTable => { reveal(kill_process_middle_step_pre); reveal(kill_process_unlock_table_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_cpu_tlb_step_facts_rest` for the labels `KillProcessZombify`, `KillProcessZombieVictim`,
/// `KillProcessZombieRetire`, `KillProcessRetire`, `KillProcessFinish`.
proof fn kill_process_zombify_to_finish_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire
        || l is KillProcessFinish,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::KillProcessZombify => { reveal(kill_process_middle_step_pre); reveal(kill_process_zombify_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessZombieVictim => { reveal(kill_process_middle_step_pre); reveal(kill_process_kill_zombie_victim_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessZombieRetire => { reveal(kill_process_middle_step_pre); reveal(kill_process_start_retire_zombie_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessRetire => { reveal(kill_process_middle_step_pre); reveal(kill_process_retire_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessFinish => { reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// The remaining labels of the family.
pub proof fn kill_process_step_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires (l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared
        || l is KillProcessFlushed {
        kill_process_endpoint_released_to_killer_to_flushed_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    } else if l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota
        || l is KillProcessUnlockTable {
        kill_process_unown_functions_to_unlock_table_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    } else {
        kill_process_zombify_to_finish_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// A step of the `thread_exit` family of a cpu of the domain rooted at `s` gives the CPU TLB step facts.
pub proof fn thread_exit_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires thread_exit_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::ThreadExitDanglingCallerLocked => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_enter_step_pre); reveal(thread_exit_dangling_caller_locked_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitEnterHeld => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitEnter => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_enter_step_pre); reveal(thread_exit_enter_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitDrop => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_drop_step_pre); reveal(thread_exit_drop_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitRelease => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_drop_step_pre); reveal(kernel_u_endpoint_released); reveal(thread_exit_release_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitLockTable => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_lock_table_step_pre); reveal(thread_exit_lock_table_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => { thread_exit_step_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s); },
    }
}

/// `thread_exit_step_implies_cpu_tlb_step_facts_rest` for the labels `ThreadExitTableHidden`, `ThreadExitTlbFlush`,
/// `ThreadExitFlushed`, `ThreadExitUnown`, `ThreadExitIommuLeaf`.
proof fn thread_exit_table_hidden_to_iommu_leaf_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::ThreadExitTableHidden => { reveal(thread_exit_reclaim_step_pre); reveal(process_pagetable_lowest_l4_hidden); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitTlbFlush => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_flush_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitFlushed => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_flush_step_pre); reveal(thread_exit_record_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitUnown => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step_pre); reveal(kernel_u_process_pci_functions_released); reveal(thread_exit_unown_functions_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitIommuLeaf => { reveal(thread_exit_reclaim_step_pre); reveal(kernel_u_process_iommu_leaf_removed); reveal(thread_exit_iommu_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `thread_exit_step_implies_cpu_tlb_step_facts_rest` for the labels `ThreadExitRefund`, `ThreadExitQuota`,
/// `ThreadExitUnlockTable`, `ThreadExitFinish`, `ThreadExitZombie`.
proof fn thread_exit_refund_to_zombie_steps_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::ThreadExitRefund => { reveal(thread_exit_reclaim_step_pre); reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(thread_exit_refund_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitQuota => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step_pre); reveal(thread_exit_return_quota_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitUnlockTable => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step_pre); reveal(thread_exit_unlock_table_step); cpu_ownership_wf_implies_current_objects_live(u, d);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitFinish => { thread_exit_finish_implies_cpu_tlb_step_facts(l, u, u2, d, s); },
        StepLabel::ThreadExitZombie => { thread_exit_zombie_implies_cpu_tlb_step_facts(l, u, u2, d, s); },
        _ => {},
    }
}

/// The remaining labels of the family.
pub proof fn thread_exit_step_implies_cpu_tlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires (l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf {
        thread_exit_table_hidden_to_iommu_leaf_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    } else {
        thread_exit_refund_to_zombie_steps_implies_cpu_tlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// A hardware step gives the CPU TLB step facts: only a CPU TLB fill changes a TLB, and it adds present leaves of the
/// filling cpu's current process.
pub proof fn hardware_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires hardware_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::RegsChanged { .. } => { reveal(kernel_u_regs_written_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::FpRegsChanged { .. } => { reveal(kernel_u_fp_regs_written_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::TrapReturnValuesWritten { .. } => { reveal(kernel_u_trap_return_values_written_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuTlbFilled { .. } => { cpu_tlb_filled_implies_cpu_tlb_step_facts(u, u2, l->CpuTlbFilled_cpu_id, l->CpuTlbFilled_pcid, l->CpuTlbFilled_added, l, d, s); },
        StepLabel::IommuTlbFilled { .. } => { reveal(kernel_u_iommu_tlb_filled_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step);
            ownership_wf_implies_cpu_arr_len(u); cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A kernel step that is no hardware step, of a cpu of the domain rooted at `s`, gives the CPU TLB step facts.
pub proof fn kernel_step_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires !hardware_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    if map_4k_label(l) { map_4k_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if map_2m_label(l) { map_2m_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if map_1g_label(l) { map_1g_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if iommu_label(l) { iommu_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if quota_cpu_label(l) { quota_cpu_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if pci_bar_label(l) { pci_bar_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if create_label(l) { create_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if ipc_label(l) { ipc_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if pager_label(l) { pager_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if kill_container_label(l) { kill_container_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else if kill_process_label(l) { kill_process_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
    else { thread_exit_step_implies_cpu_tlb_step_facts(l, u, u2, d, s); }
}

} // verus!
