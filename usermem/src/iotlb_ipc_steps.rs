//! The IOTLB step facts of the IPC steps and of the pager steps on a caller's memory (used by `iotlb_steps`).
use vstd::prelude::*;
use crate::*;
use crate::pcid::*;
use crate::iotlb::*;
use crate::iotlb_special::*;
use crate::iotlb_steps::*;
use veriflat_noninterference::steps_in_domain;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*, syscall_ipc_share_caller_4k_spec::*, syscall_ipc_spec::*,
    syscall_ipc_unmap_caller_4k_spec::*};

verus! {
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
        },        StepLabel::IpcRendezvous { .. } => { reveal(ipc_rendezvous_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_rendezvous_changed);
            ipc_rendezvous_implies_iotlb_step_facts(l, u, u2, d, s);
        },        StepLabel::IpcCallHandoff { .. } => { reveal(ipc_call_handoff_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_call_handoff_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::IpcAcceptCall { .. } => { reveal(ipc_accept_call_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_accept_call_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::IpcReplyHandoff { .. } => { reveal(ipc_reply_handoff_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_ipc_reply_handoff_changed);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        StepLabel::IpcEndpointTransit { .. } => { reveal(ipc_endpoint_transit_step_pre); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(ipc_endpoint_transit_step);
            assert(u2.iommu_tlb == u.iommu_tlb && u2.iommu_root_table.owners == u.iommu_root_table.owners && u2.ctn_mp.dom() == u.ctn_mp.dom());
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies u2.prc_mp.dom().contains(p) && process_mappings_eq(u2.prc_mp[p], u.prc_mp[p]) by {};
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set && u2.ctn_mp[c].owned_prcs == u.ctn_mp[c].owned_prcs by {};
            mem_layout_kept_implies_iotlb_step_facts(u, u2, l, d, s);
        },        _ => { ipc_step_implies_iotlb_step_facts_rest(l, u, u2, d, s); },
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
} // verus!
