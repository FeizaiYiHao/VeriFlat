//! The IOTLB step facts of `kill_container`, `kill_process` and `thread_exit`, with the frames of their killed-thread
//! reclaim steps (used by `iotlb_steps`).
use vstd::prelude::*;
use crate::*;
use crate::pcid::*;
use crate::iotlb::*;
use crate::iotlb_special::*;
use crate::iotlb_steps::*;
use veriflat_noninterference::steps_in_domain;
use veriflat_map_4k::*;
use veriflat_syscall_kill_process::{syscall_kill_container::syscall_kill_container_spec::*, syscall_kill_process::syscall_kill_process_spec::*};
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;

verus! {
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

/// A step of the `kill_process` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn kill_process_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires kill_process_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_enter_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessMarkChild => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_mark_child_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDanglingCallerWoken => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_dangling_caller_woken_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDanglingCallerFreed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_dangling_caller_freed_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessLockDeadCaller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_lock_dead_caller_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDangling => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_make_dangling_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessMarkThread => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_mark_thread_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDequeueScheduled => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_scheduled_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_waiting_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessMarkCpu => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_mark_running_victim_cpu_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set
                && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessCpuToIdle => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_kill_running_victim_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessUnlink => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kill_process_unlink_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDescriptorDropped => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDeadCallerLocked => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDeadCallerFreed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessWaitingDescriptorDropped => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessWaitingEndpointReleased => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessWaitingEndpointReleasedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessCallerWoken => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDanglingReclaimed => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessEndpointReleased => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::KillProcessDanglingReclaimedToKiller => { reveal(kill_process_middle_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); killed_thread_reclaim_implies_mappings_not_grown(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn);
            iotlb_and_owners_kept_implies_entries_kept(u, u2);
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
            assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {};
            mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
        },        _ => { kill_process_step_implies_iotlb_step_facts_rest(l, u, u2, d, s); },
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
            thread_exit_finish_held_state(u, u2, d);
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
} // verus!
