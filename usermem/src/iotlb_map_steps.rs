//! The IOTLB step facts of the mapping families: the 4K, 2M and 1G map and unmap calls, the IOMMU calls, and the PCI BAR
//! calls (used by `iotlb_steps`).
use vstd::prelude::*;
use crate::*;
use crate::pcid::*;
use crate::iotlb::*;
use crate::iotlb_special::*;
use crate::iotlb_steps::*;
use veriflat_noninterference::steps_in_domain;
use veriflat_map_4k::*;
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;
use veriflat_syscall_unmap_2m::syscall_unmap_2m::syscall_unmap_2m_spec::*;
use veriflat_map_4k::map_4k::mmap_1g_install_directory_spec::*;
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::*;
use veriflat_syscall_unmap_1g::syscall_unmap_1g::syscall_unmap_1g_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;

verus! {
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

/// A step of the `pci_bar` family of a cpu of the domain rooted at `s` gives the IOTLB step facts.
pub proof fn pci_bar_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires pci_bar_label(l), labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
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
} // verus!
