//! The IOTLB step facts (`iotlb_step_facts`) of every kernel and hardware step, proved per label family from the step
//! specifications.
use vstd::prelude::*;
use crate::*;
use crate::pcid::*;
use crate::iotlb::*;
use crate::ni::*;
use crate::iotlb_special::*;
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

/// The kill's descriptor step of its waiting first thread changes no cpu, TLB, IOMMU table or root table, no process's mappings or PCID
/// and no container's subtree: it is a killed-thread descriptor step from the state with that thread write-locked.
pub proof fn kill_process_waiting_descriptor_step_implies_frame(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId)
    requires l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller, labeled_step(l, u, u2, d),
    ensures
        u2.cpu_arr == u.cpu_arr, u2.cpu_tlb == u.cpu_tlb, u2.iommu_tlb == u.iommu_tlb, u2.iommu_root_table.owners == u.iommu_root_table.owners,
        forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) ==> u.prc_mp.dom().contains(q) && process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]),
        forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set,
        process_pcids_kept(u, u2),
{
    let h = veriflat_noninterference::ni_kill_empty::kill_process_waiting_victim_held(u, d);
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    let changed = h.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != h.thrd_mp[t]);
    let t = changed.choose();
    assert(changed.contains(t));
    let thread = h.thrd_mp[t];
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
    assert(dropped.contains(dropped.choose()));
}

/// A killed-thread reclaim step keeps the layout: it changes threads, endpoints, and quotas only.
pub proof fn killed_thread_reclaim_implies_mappings_not_grown(u: KernelU, u2: KernelU, d: CpuId, ctn: RwLockContainerPtr)
    requires
        kernel_u_killed_thread_reclaim_within_container(u, u2, d, ctn),
        u.cpu_arr[d as int].current_thrd is Some ==> u.cpu_arr[d as int].current_prc is Some && u.prc_mp.dom().contains(u.cpu_arr[d as int].current_prc->Some_0),
    ensures
        u2.iommu_tlb == u.iommu_tlb, u2.iommu_root_table.owners == u.iommu_root_table.owners,
        forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) ==> u.prc_mp.dom().contains(q) && process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]),
        forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set,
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

/// A step of the `map_4k` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn map_4k_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires map_4k_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::Mmap4kHold { .. } => { reveal(mmap_4k_hold_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_hold_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kEnter { .. } => { reveal(mmap_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_4k_directory_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_4k_downgrade_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_4k_leaf_step);
            mmap_4k_map_step_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_release_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kEnter { .. } => { reveal(unmap_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_4k_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_va_flushed); reveal(current_process_tlb_va_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_4k_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `map_2m` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn map_2m_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires map_2m_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::Mmap2mHold { .. } => { reveal(mmap_2m_hold_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_hold_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mEnter { .. } => { reveal(mmap_2m_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_2m_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_2m_directory_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_2m_downgrade_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_2m_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mL1Reclaim => { reveal(mmap_2m_reclaim_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_4k_increased);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_2m_leaf_step);
            mmap_2m_map_step_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_2m_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_release_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mEnter { .. } => { reveal(unmap_2m_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_2m_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_2m_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mTlbVaFlush => { reveal(unmap_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_va_flushed); reveal(current_process_tlb_va_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_2m_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mRefund => { reveal(unmap_2m_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_2m_increased); reveal(unmap_2m_refund_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_2m_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `map_1g` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn map_1g_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires map_1g_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::Mmap1gEnter { .. } => { reveal(mmap_1g_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_1g_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_1g_hide_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_1g_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gReclaim => { reveal(mmap_1g_reclaim_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_4k_increased);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_1g_directory_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_1g_leaf_step);
            mmap_1g_map_step_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(mmap_1g_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gEnter { .. } => { reveal(unmap_1g_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_1g_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_1g_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_1g_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gRefund => { reveal(unmap_1g_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_1g_increased); reveal(unmap_1g_refund_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_1g_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `iommu` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn iommu_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires iommu_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::IommuMap4kEnter { .. } => { reveal(iommu_map_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_map_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_map_4k_directory_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_map_4k_leaf_step);
            iommu_map_4k_copy_step_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_map_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kEnter { .. } => { reveal(iommu_unmap_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_unmap_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_unmap_4k_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_unmap_4k_flush_step);
            iommu_unmap_4k_flush_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::IommuUnmap4kRefund => { reveal(iommu_unmap_4k_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(iommu_unmap_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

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

/// `pci_bar_step_implies_iotlb_step_facts` for the labels `MapPciBar4kEnter`, `MapPciBar4kDirectory`, `MapPciBar4kExit`,
/// `MapPciBar2mEnter`, `MapPciBar2mDirectory`, `MapPciBar2mFlush`.
proof fn map_pci_bar_4k_enter_to_2m_flush_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::MapPciBar4kEnter { .. } => { reveal(map_pci_bar_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_4k_directory_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar4kExit { .. } => { reveal(map_pci_bar_4k_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_4k_exit_step);
            map_pci_bar_4k_exit_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::MapPciBar2mEnter { .. } => { reveal(map_pci_bar_2m_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_2m_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_2m_directory_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `pci_bar_step_implies_iotlb_step_facts` for the labels `MapPciBar2mFlushed`, `MapPciBar2mL1Reclaim`, `MapPciBar2mExit`,
/// `UnmapPciBar4kHide`, `UnmapPciBar4kFlush`, `UnmapPciBar4kFlushed`.
proof fn map_pci_bar_2m_flushed_to_unmap_pci_bar_4k_flushed_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_l1_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_2m_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mL1Reclaim => { reveal(map_pci_bar_2m_l1_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_4k_increased);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::MapPciBar2mExit { .. } => { reveal(map_pci_bar_2m_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(map_pci_bar_2m_exit_step);
            map_pci_bar_2m_exit_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::UnmapPciBar4kHide { .. } => { reveal(unmap_pci_bar_4k_hide_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_pci_bar_4k_hide_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_pci_bar_4k_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `pci_bar_step_implies_iotlb_step_facts` for the labels `UnmapPciBar4kExit`, `UnmapPciBar2mHide`, `UnmapPciBar2mFlush`,
/// `UnmapPciBar2mFlushed`, `UnmapPciBar2mExit`.
proof fn unmap_pci_bar_4k_exit_to_2m_exit_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is UnmapPciBar4kExit || l is UnmapPciBar2mHide || l is UnmapPciBar2mFlush || l is UnmapPciBar2mFlushed || l is UnmapPciBar2mExit,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::UnmapPciBar4kExit { .. } => { reveal(unmap_pci_bar_4k_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_pci_bar_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mHide { .. } => { reveal(unmap_pci_bar_2m_hide_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_pci_bar_2m_hide_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_pci_bar_2m_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapPciBar2mExit { .. } => { reveal(unmap_pci_bar_2m_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_pci_bar_2m_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `pci_bar` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn pci_bar_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires pci_bar_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush {
        map_pci_bar_4k_enter_to_2m_flush_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed {
        map_pci_bar_2m_flushed_to_unmap_pci_bar_4k_flushed_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        unmap_pci_bar_4k_exit_to_2m_exit_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    }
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

/// A step of the `ipc` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn ipc_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires ipc_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcBlock { .. } => { reveal(ipc_block_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_block_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcRendezvous { .. } => { reveal(ipc_rendezvous_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_rendezvous_changed);
            ipc_rendezvous_implies_iotlb_step_facts(l, u, u2, d, s);
        },
        StepLabel::IpcCallHandoff { .. } => { reveal(ipc_call_handoff_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_call_handoff_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcAcceptCall { .. } => { reveal(ipc_accept_call_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_accept_call_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyHandoff { .. } => { reveal(ipc_reply_handoff_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_reply_handoff_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcEndpointTransit { .. } => { reveal(ipc_endpoint_transit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_endpoint_transit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => { ipc_step_implies_iotlb_step_facts_rest(l, u, u2, d, s); },
    }
}

/// `ipc_step_implies_iotlb_step_facts_rest` for the labels `IpcEndpointFinish`, `IpcPagesEnter`, `IpcPagesLockTables`,
/// `IpcPagesCheck`.
proof fn ipc_endpoint_finish_to_pages_check_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId,
    s: RwLockContainerPtr)
    requires l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck,
        (l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyWake || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is SetPager), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_endpoint_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesEnter { .. } => { reveal(ipc_pages_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_pages_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesLockTables { .. } => { reveal(ipc_pages_lock_tables_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_pages_lock_tables_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesCheck { .. } => { reveal(ipc_pages_check_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_pages_check_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `ipc_step_implies_iotlb_step_facts_rest` for the labels `IpcPagesDowngrade`, `IpcPagesUnlockTables`, `IpcPagesFinish`,
/// `IpcReplyDanglingCallerLocked`.
proof fn ipc_pages_downgrade_to_reply_dangling_caller_locked_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU,
    d: CpuId, s: RwLockContainerPtr)
    requires l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyDanglingCallerLocked,
        (l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyWake || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is SetPager), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcPagesDowngrade => { reveal(ipc_pages_downgrade_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_pages_downgrade_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesUnlockTables => { reveal(ipc_pages_unlock_tables_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_pages_unlock_tables_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcPagesFinish { .. } => { reveal(ipc_pages_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_pages_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyDanglingCallerLocked => { reveal(ipc_reply_wake_take_over_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_reply_dangling_caller_locked_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `ipc_step_implies_iotlb_step_facts_rest` for the labels `IpcReplyDanglingCallerFreed`, `IpcReplyWake`, `SetPager`.
proof fn ipc_reply_dangling_caller_freed_to_set_pager_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId,
    s: RwLockContainerPtr)
    requires l is IpcReplyDanglingCallerFreed || l is IpcReplyWake || l is SetPager,
        (l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyWake || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is SetPager), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step);
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step);
    match l {
        StepLabel::IpcReplyDanglingCallerFreed => { reveal(ipc_reply_wake_take_over_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_reply_dangling_caller_freed_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::IpcReplyWake { .. } => { reveal(ipc_reply_wake_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_reply_wake_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::SetPager { .. } => { reveal(set_pager_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(set_pager_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

pub proof fn ipc_step_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires (l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyWake || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is SetPager), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is IpcEndpointFinish || l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck {
        ipc_endpoint_finish_to_pages_check_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    } else if l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish || l is IpcReplyDanglingCallerLocked {
        ipc_pages_downgrade_to_reply_dangling_caller_locked_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    } else {
        ipc_reply_dangling_caller_freed_to_set_pager_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// The labels of the pager family: `share_caller_4k` and `unmap_caller_4k`, which act on the page table of the running thread's
/// recorded caller.
pub open spec fn pager_label(l: StepLabel) -> bool {
    ||| l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter
    ||| l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed || l is UnmapCaller4kRefund || l is UnmapCaller4kExit
}

/// `pager_step_implies_iotlb_step_facts` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`, `ShareCaller4kDowngrade`,
/// `ShareCaller4kExit`, `ShareCaller4kRelease`, `UnmapCaller4kEnter`.
proof fn share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::ShareCaller4kHold { .. } => { reveal(share_caller_4k_hold_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_caller_4k_hold_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kEnter { .. } => { reveal(share_caller_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_caller_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_caller_4k_downgrade_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_caller_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(share_caller_4k_release_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kEnter { .. } => { reveal(unmap_caller_4k_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_caller_4k_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `pager_step_implies_iotlb_step_facts` for the labels `UnmapCaller4kLeaf`, `UnmapCaller4kTlbFlush`, `UnmapCaller4kTlbVaFlush`,
/// `UnmapCaller4kFlushed`, `UnmapCaller4kRefund`, `UnmapCaller4kExit`.
proof fn unmap_caller_4k_leaf_to_exit_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed || l is UnmapCaller4kRefund || l is UnmapCaller4kExit,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_caller_4k_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(caller_process_tlb_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kTlbVaFlush => { reveal(unmap_caller_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_va_flushed); reveal(caller_process_tlb_va_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_caller_4k_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kRefund => { reveal(unmap_caller_4k_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_refund_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(unmap_caller_4k_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the pager family keeps the PCID of every process alive before and after it.
pub proof fn pager_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires pager_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter {
        share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        unmap_caller_4k_leaf_to_exit_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    }
}

/// `kill_container_step_implies_iotlb_step_facts` for the labels `KillContainerEnter`, `KillContainerMarkChild`,
/// `KillContainerMarkRoot`, `KillContainerRetireRoot`, `KillContainerCpus`, `KillContainerMoveCpu`.
proof fn kill_container_enter_to_move_cpu_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillContainerEnter { .. } => { reveal(kill_container_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMarkChild => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_mark_child_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMarkRoot => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_mark_root_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerRetireRoot => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_retire_root_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerCpus => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_mark_cpu_set_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMoveCpu => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_move_cpu_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_container_step_implies_iotlb_step_facts` for the labels `KillContainerPages`, `KillContainerMovePage`,
/// `KillContainerRetireStage`, `KillContainerRetire`, `KillContainerFinish`.
proof fn kill_container_pages_to_finish_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillContainerPages || l is KillContainerMovePage || l is KillContainerRetireStage || l is KillContainerRetire || l is KillContainerFinish,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillContainerPages => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_start_pages_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerMovePage { .. } => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_move_page_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerRetireStage => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_start_retire_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerRetire => { reveal(kill_container_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_retire_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillContainerFinish => { reveal(kill_container_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_container_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `kill_container` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn kill_container_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires kill_container_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu {
        kill_container_enter_to_move_cpu_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        kill_container_pages_to_finish_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    }
}

/// `kill_process_step_implies_iotlb_step_facts` for the labels `KillProcessEnter`, `KillProcessMarkChild`,
/// `KillProcessDanglingCallerWoken`, `KillProcessDanglingCallerFreed`, `KillProcessLockDeadCaller`, `KillProcessDangling`.
proof fn kill_process_enter_to_dangling_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken
        || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDangling,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessMarkChild => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_mark_child_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingCallerWoken => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_dangling_caller_woken_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingCallerFreed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_dangling_caller_freed_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessLockDeadCaller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_lock_dead_caller_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDangling => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_make_dangling_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_iotlb_step_facts` for the labels `KillProcessMarkThread`, `KillProcessDequeueScheduled`,
/// `KillProcessDequeueEndpoint`, `KillProcessCpuToIdle`, `KillProcessUnlink`.
proof fn kill_process_mark_thread_to_unlink_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessCpuToIdle
        || l is KillProcessUnlink,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessMarkThread => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_mark_thread_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDequeueScheduled => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_scheduled_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_waiting_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessCpuToIdle => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_running_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessUnlink => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_unlink_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_iotlb_step_facts` for the labels `KillProcessDescriptorDropped`, `KillProcessDeadCallerLocked`,
/// `KillProcessDeadCallerFreed`, `KillProcessWaitingDescriptorDropped`, `KillProcessWaitingEndpointReleased`.
proof fn kill_process_descriptor_dropped_to_waiting_endpoint_released_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU,
    d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessDescriptorDropped || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed
        || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessDescriptorDropped => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDeadCallerLocked => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDeadCallerFreed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessWaitingDescriptorDropped => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessWaitingEndpointReleased => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_iotlb_step_facts` for the labels `KillProcessWaitingEndpointReleasedToKiller`,
/// `KillProcessCallerWoken`, `KillProcessDanglingReclaimed`, `KillProcessEndpointReleased`,
/// `KillProcessDanglingReclaimedToKiller`.
proof fn kill_process_waiting_endpoint_released_to_killer_to_dangling_reclaimed_to_killer_steps_implies_iotlb_step_facts(l: StepLabel,
    u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken || l is KillProcessDanglingReclaimed
        || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessCallerWoken => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingReclaimed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessEndpointReleased => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessDanglingReclaimedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `kill_process` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn kill_process_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires kill_process_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed
        || l is KillProcessLockDeadCaller || l is KillProcessDangling {
        kill_process_enter_to_dangling_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessCpuToIdle
        || l is KillProcessUnlink {
        kill_process_mark_thread_to_unlink_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is KillProcessDescriptorDropped || l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed
        || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased {
        kill_process_descriptor_dropped_to_waiting_endpoint_released_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken || l is KillProcessDanglingReclaimed
        || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller {
        kill_process_waiting_endpoint_released_to_killer_to_dangling_reclaimed_to_killer_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        kill_process_step_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// `kill_process_step_implies_iotlb_step_facts_rest` for the labels `KillProcessEndpointReleasedToKiller`,
/// `KillProcessLockTable`, `KillProcessTableHidden`, `KillProcessTlbCleared`, `KillProcessFlushed`.
proof fn kill_process_endpoint_released_to_killer_to_flushed_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU,
    d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden
        || l is KillProcessTlbCleared || l is KillProcessFlushed,
        (l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessEndpointReleasedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessLockTable => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_lock_table_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessTableHidden => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessTlbCleared => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessFlushed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_record_flush_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_iotlb_step_facts_rest` for the labels `KillProcessUnownFunctions`, `KillProcessIommuLeaf`,
/// `KillProcessRefund`, `KillProcessQuota`, `KillProcessUnlockTable`.
proof fn kill_process_unown_functions_to_unlock_table_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId,
    s: RwLockContainerPtr)
    requires l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota
        || l is KillProcessUnlockTable,
        (l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessUnownFunctions => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process_pci_functions_released); reveal(kill_process_unown_functions_step);
            pci_functions_released_implies_iotlb_entries_kept_or_present(u, u2, kill_process_target(u, d), d); reveal(kernel_u_iotlb_domain_attached_wf);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessIommuLeaf => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process_iommu_leaf_removed); reveal(kill_process_iommu_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessRefund => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d);
            reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_process_quota_increased); reveal(kill_process_refund_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessQuota => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_return_quota_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessUnlockTable => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_unlock_table_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `kill_process_step_implies_iotlb_step_facts_rest` for the labels `KillProcessZombify`, `KillProcessZombieVictim`,
/// `KillProcessZombieRetire`, `KillProcessRetire`, `KillProcessFinish`.
proof fn kill_process_zombify_to_finish_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire
        || l is KillProcessFinish,
        (l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessZombify => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_zombify_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessZombieVictim => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_zombie_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessZombieRetire => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_start_retire_zombie_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessRetire => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_retire_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::KillProcessFinish => { reveal(kill_process_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_exit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

pub proof fn kill_process_step_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires (l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota || l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden || l is KillProcessTlbCleared
        || l is KillProcessFlushed {
        kill_process_endpoint_released_to_killer_to_flushed_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    } else if l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota
        || l is KillProcessUnlockTable {
        kill_process_unown_functions_to_unlock_table_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    } else {
        kill_process_zombify_to_finish_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// `thread_exit_step_implies_iotlb_step_facts` for the labels `ThreadExitDanglingCallerLocked`, `ThreadExitEnterHeld`,
/// `ThreadExitEnter`.
proof fn thread_exit_dangling_caller_locked_to_enter_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId,
    s: RwLockContainerPtr)
    requires l is ThreadExitDanglingCallerLocked || l is ThreadExitEnterHeld || l is ThreadExitEnter,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::ThreadExitDanglingCallerLocked => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_dangling_caller_locked_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitEnterHeld => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_enter_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitEnter => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_enter_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `thread_exit_step_implies_iotlb_step_facts` for the labels `ThreadExitDrop`, `ThreadExitRelease`, `ThreadExitLockTable`.
proof fn thread_exit_drop_to_lock_table_steps_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable,
        labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::ThreadExitDrop => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_drop_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_drop_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitRelease => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_drop_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_endpoint_released); reveal(thread_exit_release_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitLockTable => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_lock_table_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_lock_table_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// A step of the `thread_exit` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn thread_exit_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires thread_exit_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is ThreadExitDanglingCallerLocked || l is ThreadExitEnterHeld || l is ThreadExitEnter {
        thread_exit_dangling_caller_locked_to_enter_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else if l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable {
        thread_exit_drop_to_lock_table_steps_implies_iotlb_step_facts(l, u, u2, d, s);
    } else {
        thread_exit_step_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    }
}

/// `thread_exit_step_implies_iotlb_step_facts_rest` for the labels `ThreadExitTableHidden`, `ThreadExitTlbFlush`,
/// `ThreadExitFlushed`, `ThreadExitUnown`.
proof fn thread_exit_table_hidden_to_unown_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown,
        (l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::ThreadExitTableHidden => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_reclaim_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(process_pagetable_lowest_l4_hidden);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitTlbFlush => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(current_process_tlb_flush_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitFlushed => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_flush_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_record_flush_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitUnown => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unown_functions_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process_pci_functions_released); reveal(thread_exit_unown_functions_step);
            pci_functions_released_implies_iotlb_entries_kept_or_present(u, u2, u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].owning_prc, d);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `thread_exit_step_implies_iotlb_step_facts_rest` for the labels `ThreadExitIommuLeaf`, `ThreadExitRefund`, `ThreadExitQuota`.
proof fn thread_exit_iommu_leaf_to_quota_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota,
        (l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::ThreadExitIommuLeaf => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_reclaim_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_process_iommu_leaf_removed); reveal(thread_exit_iommu_leaf_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitRefund => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_reclaim_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d);
            reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(thread_exit_refund_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitQuota => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_return_quota_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_return_quota_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

/// `thread_exit_step_implies_iotlb_step_facts_rest` for the labels `ThreadExitUnlockTable`, `ThreadExitFinish`,
/// `ThreadExitZombie`.
proof fn thread_exit_unlock_table_to_zombie_steps_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId,
    s: RwLockContainerPtr)
    requires l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie,
        (l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::ThreadExitUnlockTable => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_unlock_table_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_unlock_table_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitFinish => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_exit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_thread_exit_changed); reveal(thread_exit_exit_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        StepLabel::ThreadExitZombie => { reveal(thread_exit_reclaim_step_pre); reveal(thread_exit_zombify_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(thread_exit_zombify_step);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },
        _ => {},
    }
}

pub proof fn thread_exit_step_implies_iotlb_step_facts_rest(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires (l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    if l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown {
        thread_exit_table_hidden_to_unown_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    } else if l is ThreadExitIommuLeaf || l is ThreadExitRefund || l is ThreadExitQuota {
        thread_exit_iommu_leaf_to_quota_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
    } else {
        thread_exit_unlock_table_to_zombie_steps_implies_iotlb_step_facts_rest(l, u, u2, d, s);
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
