//! The IOTLB step facts of the steps that grow a mapping, change the IOTLB, or change a PCI function's owner.
use vstd::prelude::*;
use crate::*;
use crate::iotlb::*;
use crate::iotlb_steps::*;
use crate::ni::*;
use crate::cpu_tlb::*;
use crate::cpu_tlb_special::*;
use veriflat_noninterference::{in_domain, steps_in_domain, memory_view};
use veriflat_noninterference::ni_pci_bar::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::*;
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;

verus! {
/// A step that grows the layout only at the mapping of kind `kind` at `va` of process `p`, whose frame `frame` of `size` bytes
/// holds only bytes that no IOTLB translation and no translation of a cpu outside the stepping domain `s` names, that `s`
/// already maps, or that a 4K share leaf copies from outside `s`, gives the IOTLB step facts.
pub proof fn grown_at_fresh_frame_implies_iotlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr, p: RwLockProcessPtr,
    kind: int, va: VAddr, frame: int, size: int)
    requires
        mem_layout_grown_at(old, new, p, kind, va), kernel_u_ownership_wf(old), old.ctn_mp.dom().contains(s), 0 <= kind < 4,
        view_leaf(memory_view(new, s), kind, (p, va)).0 ==> view_leaf(memory_view(new, s), kind, (p, va)).1 == frame,
        view_leaf(memory_view(new, s), kind, (p, va)).2 == size,
        forall|a: PAddr| #![trigger translation_free_byte(old, s, a)] frame <= a < frame + size
            ==> translation_free_byte(old, s, a) || share_4k_copied_byte_from_outside(old, l, d, s, a) || domain_maps_byte(old, s, a),
    ensures iotlb_step_facts(old, new, l, d, s),
{
    reveal(kernel_u_process_ownership_wf);
    assert forall|q: RwLockProcessPtr| #![trigger new.prc_mp[q]] old.prc_mp.dom().contains(q) && new.prc_mp.dom().contains(q) implies new.prc_mp[q].owning_ctn == old.prc_mp[q].owning_ctn by {};
    if new.ctn_mp.dom().contains(s) {
        mem_layout_grown_at_implies_new_byte_in_mapping(old, new, p, kind, va, s);
        assert forall|a: PAddr| #![trigger domain_maps_byte(new, s, a)] domain_maps_byte(new, s, a) && !domain_maps_byte(old, s, a)
            implies translation_free_byte(old, s, a) || share_4k_copied_byte_from_outside(old, l, d, s, a) by { assert(translation_free_byte(old, s, a) || share_4k_copied_byte_from_outside(old, l, d, s, a) || domain_maps_byte(old, s, a)); };
    }
}

/// An mmap 4K leaf maps a frame no IOTLB translation names.
pub proof fn mmap_4k_map_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is Mmap4kLeaf, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let p = thread.owning_prc;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap4k_range.view()[progress->Mmap4k_mapped as int];
    let frame = u2.prc_mp[p].pt->Some_0.mapping_4k[va].addr;
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 0, va) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x1000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        no_usable_translation_overlaps_frame_implies_iotlb_free_byte(u, PageSize::SZ4k, frame, a); no_usable_translation_overlaps_frame_implies_cpu_tlbs_free_byte(u, s, PageSize::SZ4k, frame, a);
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 0, va, frame as int, 0x1000);
}

/// An mmap 2M leaf maps a frame no IOTLB translation names.
pub proof fn mmap_2m_map_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is Mmap2mLeaf, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(mmap_2m_leaf_step_pre); reveal(mmap_2m_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let p = thread.owning_prc;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap2m_range.view()[progress->Mmap2m_mapped as int];
    let frame = u2.prc_mp[p].pt->Some_0.mapping_2m[va].addr;
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 2, va) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x200000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        no_usable_translation_overlaps_frame_implies_iotlb_free_byte(u, PageSize::SZ2m, frame, a); no_usable_translation_overlaps_frame_implies_cpu_tlbs_free_byte(u, s, PageSize::SZ2m, frame, a);
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 2, va, frame as int, 0x200000);
}

/// An mmap 1G leaf maps a frame no IOTLB translation names.
pub proof fn mmap_1g_map_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is Mmap1gLeaf, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(mmap_1g_leaf_step_pre); reveal(mmap_1g_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let p = thread.owning_prc;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->Mmap1g_range.view()[progress->Mmap1g_mapped as int];
    let frame = u2.prc_mp[p].pt->Some_0.mapping_1g[va].addr;
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 3, va) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x40000000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        no_usable_translation_overlaps_frame_implies_iotlb_free_byte(u, PageSize::SZ1g, frame, a); no_usable_translation_overlaps_frame_implies_cpu_tlbs_free_byte(u, s, PageSize::SZ1g, frame, a);
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 3, va, frame as int, 0x40000000);
}

/// A 4K share leaf copies the frame of the source's mapping: a frame of the stepping domain when the source is in it, the
/// honest-peer case otherwise.
pub proof fn share_4k_copy_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is Share4kLeaf, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let progress = thread.syscall_progress->Some_0;
    let p = share_4k_objects(u, d).target;
    let src = share_4k_source_process(u, d);
    let va = progress->Share4k_target_range.view()[progress->Share4k_shared as int];
    let sva = progress->Share4k_source_range.view()[progress->Share4k_shared as int];
    let frame = share_4k_shared_frame(u, d);
    assert(u2.prc_mp[p].pt->Some_0.mapping_4k[va].addr == frame);
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 0, va) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x1000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        if in_domain(u, s, u.prc_mp[src].owning_ctn) { assert(memory_view(u, s).pt_4k[(src, sva)] == frame); }
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 0, va, frame as int, 0x1000);
}

/// An IOMMU 4K map leaf maps into the IOMMU table the frame of the process's own 4K page-table leaf.
pub proof fn iommu_map_4k_copy_step_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is IommuMap4kLeaf, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(iommu_map_4k_leaf_step_pre); reveal(iommu_map_4k_leaf_step); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let p = thread.owning_prc;
    let progress = thread.syscall_progress->Some_0;
    let va = progress->IommuMap4k_va_range.view()[progress->IommuMap4k_mapped as int];
    let iova = progress->IommuMap4k_iova_range.view()[progress->IommuMap4k_mapped as int];
    let frame = u.prc_mp[p].pt->Some_0.mapping_4k[va].addr;
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 1, iova) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert(in_domain(u, s, u.prc_mp[p].owning_ctn));
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x1000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        assert(memory_view(u, s).pt_4k[(p, va)] == frame);
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 1, iova, frame as int, 0x1000);
}

/// A byte of a BAR 4K page or of a 4K page of a BAR 2M chunk is named by no IOTLB translation: those name 4K-aligned non-BAR
/// frames.
pub proof fn bar_byte_implies_iotlb_free_byte(u: KernelU, slot: usize, index: usize, huge: bool, a: PAddr)
    requires
        kernel_u_ownership_wf(u), kernel_u_iotlb_domain_attached_wf(u), slot < u.pci_bars.len(),
        !huge ==> u.pci_bars[slot as int].spec_page_4k(index) is Some && map_pci_bar_4k_page(u, slot, index) <= a < map_pci_bar_4k_page(u, slot, index) + 0x1000,
        huge ==> u.pci_bars[slot as int].spec_page_2m(index) is Some && map_pci_bar_2m_page(u, slot, index) <= a < map_pci_bar_2m_page(u, slot, index) + 0x200000,
    ensures iotlb_free_byte(u, a),
{
    reveal(kernel_u_io_leaf_wf); reveal(kernel_u_iotlb_domain_attached_wf);
    assert forall|did: VtdDomainId, iova: VAddr| #![trigger iotlb_entry_covers(u, did, iova, a)] !iotlb_entry_covers(u, did, iova, a) by {
        if iotlb_entry_covers(u, did, iova, a) {
            let f = u.iommu_tlb[did].tlb_4k[iova].addr;
            assert(f % 0x1000 == 0 && !pci_bar_page(u.pci_bars, f));
            if huge {
                bar_slot_chunk_page_implies_function_of_page(u.pci_bars, slot, index, map_pci_bar_2m_page(u, slot, index));
                aligned_frames_sharing_byte_implies_nested(f as int, 0x1000, map_pci_bar_2m_page(u, slot, index) as int, 0x200000, a as int);
                bar_slot_chunk_page_implies_function_of_page(u.pci_bars, slot, index, f);
            } else {
                bar_slot_page_implies_function_of_page(u.pci_bars, slot, index);
                aligned_frames_sharing_byte_implies_nested(f as int, 0x1000, map_pci_bar_4k_page(u, slot, index) as int, 0x1000, a as int);
            }
        }
    };
}

/// A 4K BAR map maps a BAR page, which no IOTLB translation names.
pub proof fn map_pci_bar_4k_exit_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is MapPciBar4kExit, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(map_pci_bar_4k_exit_step_pre); reveal(map_pci_bar_4k_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let p = thread.owning_prc;
    let va = thread.syscall_progress->Some_0->MapPciBar4k_va;
    let (slot, index) = (l->MapPciBar4kExit_bar_slot, l->MapPciBar4kExit_page_index);
    let frame = map_pci_bar_4k_page(u, slot, index);
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 0, va) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x1000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        bar_byte_implies_iotlb_free_byte(u, slot, index, false, a); bar_byte_of_owned_function_implies_cpu_tlbs_free_byte(u, d, p, s, slot, index, false, a);
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 0, va, frame as int, 0x1000);
}

/// A 2M BAR map maps a BAR chunk, no 4K page of which an IOTLB translation names.
pub proof fn map_pci_bar_2m_exit_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is MapPciBar2mExit, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(map_pci_bar_2m_exit_step_pre); reveal(map_pci_bar_2m_exit_step); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let p = thread.owning_prc;
    let va = thread.syscall_progress->Some_0->MapPciBar2m_va;
    let (slot, index) = (l->MapPciBar2mExit_bar_slot, l->MapPciBar2mExit_chunk_index);
    let frame = map_pci_bar_2m_page(u, slot, index);
    iotlb_and_owners_kept_implies_entries_kept(u, u2);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies (if q == p { process_mappings_grown_at(u2.prc_mp[q], u.prc_mp[q], 2, va) }
        else if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|a: PAddr| #![trigger translation_free_byte(u, s, a)] frame <= a < frame + 0x200000 implies translation_free_byte(u, s, a) || share_4k_copied_byte_from_outside(u, l, d, s, a) || domain_maps_byte(u, s, a) by {
        bar_byte_implies_iotlb_free_byte(u, slot, index, true, a); bar_byte_of_owned_function_implies_cpu_tlbs_free_byte(u, d, p, s, slot, index, true, a);
    };
    grown_at_fresh_frame_implies_iotlb_step_facts(u, u2, l, d, s, p, 2, va, frame as int, 0x200000);
}

/// The step facts of a step that keeps every mapping and subtree and whose IOTLB entries are kept or present.
pub proof fn mappings_kept_and_iotlb_kept_or_present_implies_iotlb_step_facts(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires
        iotlb_entries_kept_or_present(u, u2), kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(s),
        forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) ==> u.prc_mp.dom().contains(q) && process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]),
        forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) ==> u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set,
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies
        (if u.prc_mp.dom().contains(q) { process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) } else { process_mappings_empty(u2.prc_mp[q]) }) by {};
    assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger u2.ctn_mp[c].subtree_set.contains(e)]
        u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(e) && u2.ctn_mp[c].subtree_set.contains(e) implies u.ctn_mp[c].subtree_set.contains(e) by {
        assert(u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set);
    };
    mem_layout_not_grown_implies_iotlb_step_facts(u, u2, l, d, s);
}

/// An IOMMU unmap flush leaves in the IOTLB of the table's DID only present leaves.
pub proof fn iommu_unmap_4k_flush_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is IommuUnmap4kFlush, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(iommu_unmap_4k_flush_step); cpu_ownership_wf_implies_current_objects_live(u, d);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let did = u.prc_mp[thread.owning_prc].it->Some_0.did;
    if did is Some { iotlb_replaced_by_cacheable_implies_entries_kept_or_present(u, u2, did->Some_0); } else { iotlb_and_owners_kept_implies_entries_kept(u, u2); }
    mappings_kept_and_iotlb_kept_or_present_implies_iotlb_step_facts(u, u2, l, d, s);
}

/// A PCI claim gives an unowned function an owner; no DID anchored there caches a translation.
pub proof fn pci_claim_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is PciClaim, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(pci_claim_step); reveal(kernel_u_pci_claim_changed); reveal(kernel_u_iotlb_matches_present_wf); reveal(kernel_u_iotlb_domain_attached_wf); cpu_ownership_wf_implies_current_objects_live(u, d);
    assert forall|did2: VtdDomainId, iova: VAddr| #![trigger u2.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
        u2.iommu_tlb.dom().contains(did2) && u2.iommu_tlb[did2].tlb_4k.dom().contains(iova) implies {
            ||| u.iommu_tlb.dom().contains(did2) && u.iommu_tlb[did2].tlb_4k.dom().contains(iova) && u.iommu_tlb[did2].tlb_4k[iova].addr == u2.iommu_tlb[did2].tlb_4k[iova].addr
                && (did_owner(u2, did2) == did_owner(u, did2) || did_owner(u2, did2) is None)
            ||| iotlb_entry_present_in_owner_table(u2, did2, iova)
        } by {
        assert(u.iommu_tlb[did2].tlb_4k.dom().contains(iova));
        let anchor = pci_bdf_of_did(did2);
        assert(pci_bdf_valid(anchor.0, anchor.1, anchor.2) && did_owner(u, did2) is Some);
    };
    mappings_kept_and_iotlb_kept_or_present_implies_iotlb_step_facts(u, u2, l, d, s);
}

/// A process giving up its PCI functions makes them unowned and empties the IOTLB of its table's DID, the only DID anchored at
/// one of them that may cache a translation.
pub proof fn pci_functions_released_implies_iotlb_entries_kept_or_present(u: KernelU, u2: KernelU, prc_ptr: RwLockProcessPtr, thread_id: LockThreadId)
    requires kernel_u_process_pci_functions_released(u, u2, prc_ptr, thread_id), kernel_u_iotlb_domain_attached_wf(u),
    ensures iotlb_entries_kept_or_present(u, u2),
{
    reveal(kernel_u_process_pci_functions_released); reveal(kernel_u_iotlb_domain_attached_wf);
    let process = u.prc_mp[prc_ptr];
    assert forall|did2: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
        u.iommu_tlb.dom().contains(did2) && u.iommu_tlb[did2].tlb_4k.dom().contains(iova) implies did_owner(u2, did2) == did_owner(u, did2) || did_owner(u2, did2) is None by {
        let anchor = pci_bdf_of_did(did2);
        assert(pci_bdf_valid(anchor.0, anchor.1, anchor.2));
    };
    if process.it is Some && process.it->Some_0.did is Some {
        iotlb_replaced_by_cacheable_implies_entries_kept_or_present(u, u2, process.it->Some_0.did->Some_0);
    } else {
        assert forall|did2: VtdDomainId, iova: VAddr| #![trigger u2.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
            u2.iommu_tlb.dom().contains(did2) && u2.iommu_tlb[did2].tlb_4k.dom().contains(iova) implies {
                ||| u.iommu_tlb.dom().contains(did2) && u.iommu_tlb[did2].tlb_4k.dom().contains(iova) && u.iommu_tlb[did2].tlb_4k[iova].addr == u2.iommu_tlb[did2].tlb_4k[iova].addr
                    && (did_owner(u2, did2) == did_owner(u, did2) || did_owner(u2, did2) is None)
                ||| iotlb_entry_present_in_owner_table(u2, did2, iova)
            } by { assert(u.iommu_tlb[did2].tlb_4k.dom().contains(iova)); };
    }
}

/// An IPC rendezvous keeps every mapping; a PCI handover moves one function to the receiver, flushes the sender's DID when
/// the function was attached under it, and no other DID anchored at the function caches a translation.
pub proof fn ipc_rendezvous_changed_implies_iotlb_entries_kept_or_present(u: KernelU, u2: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType, cpu_transfer: Option<(CpuId, RwLockThreadPtr)>,
    pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>)
    requires
        kernel_u_ipc_rendezvous_changed(u, u2, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        kernel_u_iotlb_domain_attached_wf(u),
        pci_transfer matches Some((bdf, sender, _)) ==> u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(sender),
    ensures iotlb_entries_kept_or_present(u, u2),
{
    reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_u_iotlb_domain_attached_wf);
    match pci_transfer {
        Some((bdf, sender, receiver)) => {
            let old_did = match u.prc_mp[sender].it { Some(t) => t.did, None => None };
            let flushed = u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && old_did is Some;
            assert forall|did2: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
                !(flushed && did2 == old_did->Some_0) && u.iommu_tlb.dom().contains(did2) && u.iommu_tlb[did2].tlb_4k.dom().contains(iova)
                implies did_owner(u2, did2) == did_owner(u, did2) by {
                let anchor = pci_bdf_of_did(did2);
                if anchor == bdf { assert(u.prc_mp[sender].it is Some && u.prc_mp[sender].it->Some_0.did == Some(did2)); }
            };
            if flushed {
                iotlb_replaced_by_cacheable_implies_entries_kept_or_present(u, u2, old_did->Some_0);
            } else {
                assert forall|did2: VtdDomainId, iova: VAddr| #![trigger u2.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
                    u2.iommu_tlb.dom().contains(did2) && u2.iommu_tlb[did2].tlb_4k.dom().contains(iova) implies {
                        ||| u.iommu_tlb.dom().contains(did2) && u.iommu_tlb[did2].tlb_4k.dom().contains(iova) && u.iommu_tlb[did2].tlb_4k[iova].addr == u2.iommu_tlb[did2].tlb_4k[iova].addr
                            && (did_owner(u2, did2) == did_owner(u, did2) || did_owner(u2, did2) is None)
                        ||| iotlb_entry_present_in_owner_table(u2, did2, iova)
                    } by { assert(u.iommu_tlb[did2].tlb_4k.dom().contains(iova)); };
            }
        },
        None => { iotlb_and_owners_kept_implies_entries_kept(u, u2); },
    }
}
/// An IPC rendezvous gives the IOTLB step facts: it keeps every mapping, and a PCI handover moves a function its sender owns.
pub proof fn ipc_rendezvous_implies_iotlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is IpcRendezvous, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s),
    ensures iotlb_step_facts(u, u2, l, d, s),
{
    reveal(ipc_rendezvous_step_pre); reveal(ipc_rendezvous_step); cpu_ownership_wf_implies_current_objects_live(u, d); reveal(kernel_u_pci_ownership_wf);
    let (edp_idx, waiting_state, payload) = (l->IpcRendezvous_channel_index, l->IpcRendezvous_waiting_state, l->IpcRendezvous_payload);
    let thrd_ptr = u.cpu_arr[d as int].current_thrd->Some_0;
    let edp_ptr = u.thrd_mp[thrd_ptr].edp_descriptors[edp_idx as int]->Some_0;
    let result = ipc_rendezvous_result(u, d, edp_idx, waiting_state, payload);
    let peer_thrd_ptr = u.edp_mp[edp_ptr].queue[0];
    let pci_transfer = ipc_pci_transfer(u, d, edp_idx, waiting_state, payload, result);
    reveal(kernel_u_ipc_rendezvous_changed);
    if pci_transfer is Some {
        let (bdf, sender, receiver) = pci_transfer->Some_0;
        assert(u.prc_mp.dom().contains(sender) && u.prc_mp[sender].pt is Some);
        assert(u.prc_mp[sender].pt->Some_0.pci_functions.dom().contains(bdf));
        assert(u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(sender));
    }
    ipc_rendezvous_changed_implies_iotlb_entries_kept_or_present(u, u2, d, thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr,
        ipc_peer_result(payload, result, u.thrd_mp[peer_thrd_ptr].state), ipc_cpu_transfer(u, d, edp_idx, payload, result), pci_transfer);
    reveal(kernel_u_ipc_rendezvous_changed);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[q]] u2.prc_mp.dom().contains(q) implies u.prc_mp.dom().contains(q) && process_mappings_not_grown(u2.prc_mp[q], u.prc_mp[q]) by {};
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u2.ctn_mp.dom().contains(c) && u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].subtree_set == u.ctn_mp[c].subtree_set by {};
    mappings_kept_and_iotlb_kept_or_present_implies_iotlb_step_facts(u, u2, l, d, s);
}
} // verus!
