//! The IOTLB step facts (`iotlb_step_facts`) of every kernel and hardware step, proved per label family from the step
//! specifications. The mapping, IPC and pager, and kill and exit families are in `iotlb_map_steps`, `iotlb_ipc_steps`, and
//! `iotlb_kill_steps`; this file has the other families and joins them all.
use vstd::prelude::*;
use crate::*;
use crate::pcid::*;
use crate::iotlb::*;
use crate::iotlb_special::*;
use crate::iotlb_ipc_steps::*;
use crate::iotlb_kill_steps::*;
use crate::iotlb_map_steps::*;
use crate::iotlb_ipc_steps::pager_label;
use veriflat_noninterference::steps_in_domain;
use veriflat_map_4k::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_offline_check_spec::*, syscall_cpu_hotplug_spec::*};
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use veriflat_syscall_new_process::{syscall_new_process::syscall_new_process_spec::*, syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*};
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};

verus! {
/// The facts of the state before a step of cpu `d` of the domain rooted at `s` that the per-label proofs use.
pub open spec fn iotlb_step_pre(u: KernelU, d: CpuId, s: RwLockContainerPtr) -> bool {
    &&& kernel_u_ownership_wf(u) && kernel_u_iotlb_matches_present_wf(u) && kernel_u_iotlb_domain_attached_wf(u)
    &&& kernel_u_cpu_tlb_keys_valid_wf(u) && kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf(u)
    &&& u.ctn_mp.dom().contains(s)
}

/// The current thread of cpu `d`, if any, its process, and its container are alive, and the thread's process is the cpu's.
pub proof fn cpu_ownership_wf_implies_current_objects_live(u: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), index_valid(NUM_CPUS, d),
    ensures
        u.cpu_arr[d as int].current_thrd is Some ==> {
            let t = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
            &&& u.thrd_mp.dom().contains(u.cpu_arr[d as int].current_thrd->Some_0)
            &&& u.prc_mp.dom().contains(t.owning_prc) && u.ctn_mp.dom().contains(t.owning_ctn)
            &&& u.cpu_arr[d as int].current_prc == Some(t.owning_prc)
        },
{ reveal(kernel_u_cpu_ownership_wf); }

/// `quota_cpu_step_implies_iotlb_step_facts` for the labels `AllocQuota4k`, `AllocThreadQuota4k`, `AllocQuota2m`,
/// `AllocThreadQuota2m`, `AllocQuota1g`, `AllocThreadQuota1g`.
proof fn alloc_quota_4k_to_thread_quota_1g_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::AllocQuota4k { .. } => { reveal(alloc_quota_4k_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container2process_quota_4k_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocThreadQuota4k { .. } => { reveal(alloc_thread_quota_4k_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process2thread_quota_4k_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocQuota2m { .. } => { reveal(alloc_quota_2m_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container2process_quota_2m_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocThreadQuota2m { .. } => { reveal(alloc_thread_quota_2m_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process2thread_quota_2m_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocQuota1g { .. } => { reveal(alloc_quota_1g_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container2process_quota_1g_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::AllocThreadQuota1g { .. } => { reveal(alloc_thread_quota_1g_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process2thread_quota_1g_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_iotlb_step_facts` for the labels `ReturnQuota4k`, `ReturnThreadQuota4k`, `ReturnQuota2m`,
/// `ReturnThreadQuota2m`, `ReturnQuota1g`.
proof fn return_quota_4k_to_1g_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnQuota4k { .. } => { reveal(return_quota_4k_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process2container_quota_4k_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnThreadQuota4k { .. } => { reveal(return_thread_quota_4k_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_thread2process_quota_4k_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnQuota2m { .. } => { reveal(return_quota_2m_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process2container_quota_2m_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnThreadQuota2m { .. } => { reveal(return_thread_quota_2m_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_thread2process_quota_2m_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ReturnQuota1g { .. } => { reveal(return_quota_1g_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process2container_quota_1g_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_iotlb_step_facts` for the labels `ReturnThreadQuota1g`, `Schedule`, `Merge2m`, `Split2m`,
/// `RebalancePull`.
proof fn return_thread_quota_1g_to_rebalance_pull_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnThreadQuota1g { .. } => { reveal(return_thread_quota_1g_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_thread2process_quota_1g_moved);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Schedule { .. } => { reveal(schedule_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_context_switch_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Merge2m => { cpu_ownership_wf_implies_current_objects_live(u, d);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Split2m => { cpu_ownership_wf_implies_current_objects_live(u, d);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::RebalancePull => { reveal(rebalance_pull_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_rebalance_pull_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_iotlb_step_facts` for the labels `OrphanPull`, `CpuOfflineRequest`, `CpuOfflineCheckHold`,
/// `CpuOfflineCheck`, `CpuOfflineCheckRelease`.
proof fn orphan_pull_to_cpu_offline_check_release_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::OrphanPull { .. } => { reveal(rebalance_orphan_pull_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_rebalance_orphan_pull_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineRequest { .. } => { reveal(cpu_offline_request_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_offline_request_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(cpu_offline_check_hold_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineCheck { .. } => { reveal(cpu_offline_check_go_off_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_went_off);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(cpu_offline_check_release_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `quota_cpu_step_implies_iotlb_step_facts` for the labels `CpuOnline`, `CpuOfflineRequestChild`, `CpuOnlineChild`, `PciAttach`,
/// `PciClaim`.
proof fn cpu_online_to_pci_claim_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is CpuOnline || l is CpuOfflineRequestChild || l is CpuOnlineChild || l is PciAttach || l is PciClaim,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::CpuOnline { .. } => { reveal(cpu_online_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_online_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOfflineRequestChild { .. } => { reveal(cpu_offline_request_child_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_offline_request_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuOnlineChild { .. } => { reveal(cpu_online_child_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_online_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::PciAttach { .. } => { reveal(pci_attach_dma_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_pci_attach_dma_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::PciClaim { .. } => { reveal(pci_claim_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_pci_claim_changed);
            pci_claim_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        _ => {},
    }
}

/// A step of the `quota_cpu` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn quota_cpu_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires quota_cpu_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g {
        alloc_quota_4k_to_thread_quota_1g_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g {
        return_quota_4k_to_1g_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull {
        return_thread_quota_1g_to_rebalance_pull_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease {
        orphan_pull_to_cpu_offline_check_release_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        cpu_online_to_pci_claim_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    }
}

/// A step of the `container_lock` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn container_lock_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires container_lock_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(container_lock_step_pre); reveal(container_lock_step); reveal(container_release_step_pre); reveal(container_release_step);
    reveal(new_container_child_release_step_pre); reveal(new_container_child_release_step);
    cpu_ownership_wf_implies_current_objects_live(u, d);
    assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set
        && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
    mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
}

/// `create_step_implies_iotlb_step_facts` for the labels `NewThreadEnter`, `NewThreadFinish`, `NewEndpointEnter`,
/// `NewEndpointFinish`, `NewProcessEnter`.
proof fn new_thread_enter_to_process_enter_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::NewThreadEnter { .. } => { reveal(new_thread_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(new_thread_enter_step); reveal(new_thread_enter_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewThreadFinish => { reveal(new_thread_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_new_thread_changed); reveal(new_thread_exit_step); reveal(new_thread_exit_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewEndpointEnter { .. } => { reveal(new_endpoint_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(new_endpoint_enter_step); reveal(new_endpoint_enter_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_new_endpoint_changed); reveal(new_endpoint_exit_step); reveal(new_endpoint_exit_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewProcessEnter { .. } => { reveal(new_process_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(new_process_enter_step); reveal(new_process_enter_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `create_step_implies_iotlb_step_facts` for the labels `NewProcessSharePcidEnter`, `NewProcessPublish`, `NewProcessFinish`,
/// `NewContainerEnter`.
proof fn new_process_share_pcid_enter_to_container_enter_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::NewProcessSharePcidEnter { .. } => { reveal(new_process_share_pcid_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(new_process_share_pcid_enter_step); reveal(new_process_share_pcid_enter_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewProcessPublish => { reveal(new_process_publish_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(new_process_publish_step); reveal(new_process_publish_step_pre);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewProcessFinish => { reveal(new_process_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_new_thread_changed); reveal(new_process_exit_step); reveal(new_process_exit_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewContainerEnter { .. } => { reveal(new_container_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(new_container_enter_step); reveal(new_container_enter_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `create_step_implies_iotlb_step_facts` for the labels `NewContainerPublish`, `NewContainerFinish`, `Share4kDirectory`,
/// `Share4kLeaf`.
proof fn new_container_publish_to_share_4k_leaf_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is NewContainerPublish || l is NewContainerFinish || l is Share4kDirectory || l is Share4kLeaf,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::NewContainerPublish => { reveal(new_container_publish_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_root_created); reveal(new_container_publish_step); reveal(new_container_publish_step_pre);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::NewContainerFinish => { reveal(new_container_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_new_thread_changed); reveal(new_container_exit_step); reveal(new_container_exit_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_4k_directory_at); reveal(share_4k_directory_step); reveal(share_4k_directory_step_pre);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_4k_leaf_at); reveal(share_4k_leaf_step); reveal(share_4k_leaf_step_pre);
            share_4k_copy_step_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        _ => {},
    }
}

/// A step of the `create` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn create_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires create_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter {
        new_thread_enter_to_process_enter_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter {
        new_process_share_pcid_enter_to_container_enter_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        new_container_publish_to_share_4k_leaf_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    }
}

/// An IOTLB fill adds to the IOTLB of `did` only present leaves of the IOMMU table of the anchor owner and changes nothing
/// else.
pub proof fn iommu_tlb_filled_implies_iotlb_step_facts(u: KernelU, u2: KernelU, did: VtdDomainId, added: SingleTLB, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires kernel_u_iommu_tlb_filled_step(u, u2, did, added), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(kernel_u_iommu_tlb_filled_step); reveal(kernel_u_iotlb_domain_attached_wf);
    assert(u.iommu_tlb.dom().contains(did));
    assert forall|did2: VtdDomainId, iova: VAddr| #![trigger u2.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
        u2.iommu_tlb.dom().contains(did2) && u2.iommu_tlb[did2].tlb_4k.dom().contains(iova) implies {
            ||| u.iommu_tlb.dom().contains(did2) && u.iommu_tlb[did2].tlb_4k.dom().contains(iova) && u.iommu_tlb[did2].tlb_4k[iova].addr == u2.iommu_tlb[did2].tlb_4k[iova].addr
                && (did_owner(u2, did2) == did_owner(u, did2) || did_owner(u2, did2) is None)
            ||| iotlb_entry_present_in_owner_table(u2, did2, iova)
        } by {
        if did2 == did && added.tlb_4k.dom().contains(iova) {
            assert(added.tlb_4k().dom().contains(iova));
            assert(u2.iommu_tlb[did].tlb_4k[iova] == added.tlb_4k[iova]);
            assert(iotlb_entry_present_in_owner_table(u2, did, iova));
        }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u2.prc_mp.dom().contains(p) implies
        if u.prc_mp.dom().contains(p) { process_mappings_not_grown(u2.prc_mp[p], u.prc_mp[p]) } else { process_mappings_empty(u2.prc_mp[p]) } by {};
    mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
}

/// A kernel step that is no hardware step, of a cpu of the domain rooted at `s`, gives the IOTLB step facts.
pub proof fn kernel_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires !hardware_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if map_4k_label(l) { map_4k_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if map_2m_label(l) { map_2m_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if map_1g_label(l) { map_1g_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if iommu_label(l) { iommu_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if quota_cpu_label(l) { quota_cpu_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if container_lock_label(l) { container_lock_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if pci_bar_label(l) { pci_bar_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if create_label(l) { create_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if ipc_label(l) { ipc_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if pager_label(l) { pager_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if kill_container_label(l) { kill_container_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else if kill_process_label(l) { kill_process_step_implies_iotlb_step_facts(l, u, u2, d, s); }
    else { thread_exit_step_implies_iotlb_step_facts(l, u, u2, d, s); }
}

/// A hardware step gives the IOTLB step facts: only an IOTLB fill changes the IOTLB, and it adds present leaves of the
/// anchor owner's IOMMU table.
pub proof fn hardware_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires hardware_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::TrapEnter => { reveal(kernel_u_trap_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::TrapReturn => { reveal(kernel_u_trap_return_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::TrapDivert => { reveal(kernel_u_trap_divert_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::RegsChanged { .. } | StepLabel::FpRegsChanged { .. } => { reveal(kernel_u_regs_written_step); reveal(kernel_u_fp_regs_written_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::TrapReturnValuesWritten { .. } => { reveal(kernel_u_trap_return_values_written_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::CpuTlbFilled { .. } => { reveal(kernel_u_cpu_tlb_filled_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuTlbFilled { did, added } => { iommu_tlb_filled_implies_iotlb_step_facts(u, u2, did, added, l, d, s); },
        StepLabel::IommuContextCacheFilled => { reveal(kernel_u_iommu_context_cache_filled_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}
} // verus!
