use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
// Each hardware environment event of `kernel_env_step_spec.rs` preserves `KernelK::inv` and stays within the framing of a
// thread's step boundary.

pub proof fn kernel_k_cpu_tlb_filled_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_cpu_tlb_filled(pre, post, cpu_id, pcid, added, added_cache),
    ensures post.inv(),
{
    let cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
    let filled = single_tlb_union(pre.cpu_tlb.spec_index((cpu_id, pcid)), added);
    let cache = pre.cpu_tlb.structure_cache((cpu_id, pcid));
    if pcid != KERNEL_DEFAULT_PCID && !(cpu.current_pcid == pcid && cpu.current_pt is Some) {
        assert(filled.tlb_4k =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k);
        assert(filled.tlb_2m =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m);
        assert(filled.tlb_1g =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g);
        assert(cache.l4_entries.union_prefer_right(added_cache.l4_entries) =~= cache.l4_entries && cache.l3_entries.union_prefer_right(added_cache.l3_entries) =~= cache.l3_entries
            && cache.l2_entries.union_prefer_right(added_cache.l2_entries) =~= cache.l2_entries);
    }
    assert(post.cpu_tlb.inv()) by { reveal(CpuTLB::inv); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match);
        reveal(cpu_dirty_map_covers_nonempty_caches); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
    };
    kernel_k_cpu_tlb_filled_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre, post, cpu_id, pcid, added, added_cache);
}

/// Part of `kernel_k_cpu_tlb_filled_implies_inv_preserved`: the CPU TLB and paging-structure-cache invariants and the
/// coverage of pending stores after the fill, proved apart from the other conjuncts of `inv()` so that their goals do not
/// share one query; one case lemma for a fill that changes nothing (a PCID that is neither the default one nor the cpu's
/// current one) and one for the others.
proof fn kernel_k_cpu_tlb_filled_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_cpu_tlb_filled(pre, post, cpu_id, pcid, added, added_cache),
    ensures
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
{
    let cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
    if pcid == KERNEL_DEFAULT_PCID {
        kernel_k_cpu_tlb_filled_default_or_current_pcid_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre, post, cpu_id, pcid, added, added_cache);
    } else if cpu.current_pcid == pcid && cpu.current_pt is Some {
        kernel_k_cpu_tlb_filled_default_or_current_pcid_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre, post, cpu_id, pcid, added, added_cache);
    } else {
        kernel_k_cpu_tlb_filled_other_pcid_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre, post, cpu_id, pcid, added, added_cache);
    }
}

/// Case of `kernel_k_cpu_tlb_filled_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered`: a PCID that is
/// neither the default one nor the cpu's current one, for which the walker may cache nothing, so the fill changes
/// nothing.
proof fn kernel_k_cpu_tlb_filled_other_pcid_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_cpu_tlb_filled(pre, post, cpu_id, pcid, added, added_cache),
        pcid != KERNEL_DEFAULT_PCID,
        !(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid && pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pt is Some),
    ensures
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
{
    let filled = single_tlb_union(pre.cpu_tlb.spec_index((cpu_id, pcid)), added);
    let cache = pre.cpu_tlb.structure_cache((cpu_id, pcid));
    assert(filled.tlb_4k =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k);
    assert(filled.tlb_2m =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m);
    assert(filled.tlb_1g =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g);
    assert(cache.l4_entries.union_prefer_right(added_cache.l4_entries) =~= cache.l4_entries && cache.l3_entries.union_prefer_right(added_cache.l3_entries) =~= cache.l3_entries
        && cache.l2_entries.union_prefer_right(added_cache.l2_entries) =~= cache.l2_entries);
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        broadcast use cpu_dirty_map_wf_pagetable_at; reveal(cpu_tlb_wf); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        broadcast use cpu_dirty_map_wf_pagetable_at; reveal(cpu_structure_cache_wf); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
    };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); reveal(cpu_tlb_wf); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id);
        process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
    };
}

/// Case of `kernel_k_cpu_tlb_filled_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered`: the default PCID
/// or the cpu's current one.
proof fn kernel_k_cpu_tlb_filled_default_or_current_pcid_implies_cpu_tlb_wf_structure_cache_wf_and_pending_stores_covered(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_cpu_tlb_filled(pre, post, cpu_id, pcid, added, added_cache),
        pcid == KERNEL_DEFAULT_PCID || (pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid && pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pt is Some),
    ensures
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb),
{
    let filled = single_tlb_union(pre.cpu_tlb.spec_index((cpu_id, pcid)), added);
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        broadcast use cpu_dirty_map_wf_pagetable_at; reveal(cpu_tlb_wf); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
        assert(filled.tlb_4k() =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k().union_prefer_right(added.tlb_4k())
            && filled.tlb_2m() =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m().union_prefer_right(added.tlb_2m())
            && filled.tlb_1g() =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g().union_prefer_right(added.tlb_1g()));
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        broadcast use cpu_dirty_map_wf_pagetable_at; reveal(cpu_structure_cache_wf); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id); process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
    };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by {
        reveal(pending_stores_covered_by_tlb); reveal(cpu_tlb_wf); cpu_array_wf_at(pre.cpu_arr, pre.dflt_pt.view(), cpu_id);
        process_cpu_wf_at(pre.prc_mp, pre.cpu_arr, cpu_id);
        assert forall|c: CpuId, s: PendingStore| #![trigger post.cpu_op.view().store_buffer(c).contains(s)]
            index_valid(NUM_CPUS, c) && post.cpu_op.view().store_buffer(c).contains(s) implies {
                let tlb = single_tlb_of_size(post.cpu_tlb.spec_index((c, s.pcid)), s.size);
                &&& pcid_valid(s.pcid)
                &&& s.pcid != KERNEL_DEFAULT_PCID
                &&& post.cpu_hw_cr3_pcid.spec_index(c as int).view().1 == s.pcid
                &&& tlb.dom().contains(s.base_va)
                &&& tlb.spec_index(s.base_va).write
                &&& tlb.spec_index(s.base_va).addr == s.frame
            } by {
            pending_stores_covered_by_tlb_at(pre.cpu_op.view(), pre.cpu_hw_cr3_pcid, pre.cpu_tlb, c, s);
            if c == cpu_id && s.pcid == pcid {
                assert(filled.tlb_4k() =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k().union_prefer_right(added.tlb_4k())
                    && filled.tlb_2m() =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m().union_prefer_right(added.tlb_2m())
                    && filled.tlb_1g() =~= pre.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g().union_prefer_right(added.tlb_1g()));
            }
        };
    };
}

/// Part of `kernel_k_iommu_tlb_filled_implies_inv_preserved`: the IOTLB invariant after the fill, in a context that holds
/// only the invariants it reads.
proof fn kernel_k_iommu_tlb_filled_implies_iommu_tlb_wf(pre: KernelK, post: KernelK, did: VtdDomainId, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        iommu_tlb_wf(pre.iommu_tlb, pre.irt.view(), pre.prc_mp, pre.it_mp),
        process_iommu_root_table_wf(pre.irt.view(), pre.prc_mp, pre.it_mp),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        kernel_k_iommu_tlb_filled(pre, post, did, added, added_cache),
    ensures iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp),
{
    let did_bdf = pci_bdf_of_did(did);
    let filled = single_tlb_union(pre.iommu_tlb.spec_index(did), added);
    if pre.irt.view().spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) != Some(did) {
        assert(filled.tlb_1g =~= pre.iommu_tlb.spec_index(did).tlb_1g);
    }
    reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf);
}

pub proof fn kernel_k_iommu_tlb_filled_implies_inv_preserved(pre: KernelK, post: KernelK, did: VtdDomainId, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_iommu_tlb_filled(pre, post, did, added, added_cache),
    ensures
        post.inv(),
        forall|it: RwLockPageTableRoot| #![trigger iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, it)]
            pre.it_mp.dom().contains(it) && iommu_table_tlb_entries_present(pre.iommu_tlb, pre.irt.view(), pre.it_mp, it) ==> iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, it),
{
    let did_bdf = pci_bdf_of_did(did);
    let filled = single_tlb_union(pre.iommu_tlb.spec_index(did), added);
    let cache = post.iommu_tlb.structure_cache(did);
    if pre.irt.view().spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) != Some(did) {
        assert(filled.tlb_1g =~= pre.iommu_tlb.spec_index(did).tlb_1g);
        assert(cache.l4_entries.dom() =~= pre.iommu_tlb.structure_cache(did).l4_entries.dom() && cache.l3_entries.dom() =~= pre.iommu_tlb.structure_cache(did).l3_entries.dom()
            && cache.l2_entries.dom() =~= pre.iommu_tlb.structure_cache(did).l2_entries.dom());
    }
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(post.iommu_tlb.inv()) by { reveal(IommuTLB::inv); };
    kernel_k_iommu_tlb_filled_implies_iommu_tlb_wf(pre, post, did, added, added_cache);
    assert(pending_dma_covered_by_iotlb(post.iommu_tlb)) by {
        assert(pci_bdf_valid(pci_bdf_of_did(did).0, pci_bdf_of_did(did).1, pci_bdf_of_did(did).2)) by (nonlinear_arith) requires vtd_domain_id_valid(did);
        reveal(process_iommu_root_table_wf); pre.irt.view().wf_context_entry_at(did_bdf.0, did_bdf.1, did_bdf.2); reveal(pending_dma_covered_by_iotlb); reveal(iommu_tlb_wf);
    };
    reveal(iommu_table_tlb_entries_present); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf);
}

pub proof fn kernel_k_iommu_context_cache_filled_implies_inv_preserved(pre: KernelK, post: KernelK, bdf: PciBdf, entry: (PageTableRoot, VtdDomainId))
    requires
        pre.inv(),
        kernel_k_iommu_context_cache_filled(pre, post, bdf, entry),
    ensures post.inv(),
{
    assert(post.iommu_tlb.inv()) by { reveal(IommuTLB::inv); pre.irt.view().wf_context_entry_at(bdf.0, bdf.1, bdf.2); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(pending_dma_covered_by_iotlb(post.iommu_tlb)) by { reveal(pending_dma_covered_by_iotlb); };
}

pub proof fn kernel_k_trap_enter_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, kernel_regs: Registers)
    requires
        pre.inv(),
        kernel_k_trap_enter(pre, post, cpu_id, kernel_regs),
    ensures post.inv(),
{
    assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
    assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by { reveal(cpu_hw_cr3_pcid_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by {
        let a = pre.cpu_trap_frame.view().view();
        let b = post.cpu_trap_frame.view().view();
        reveal(cpu_trap_frame_wf);
        assert_maps_equal!(b, if a.dom().contains(cpu_id) { a.insert(cpu_id, b[cpu_id]) } else { a }, c => { if c != cpu_id { vstd::map::axiom_map_remove_different(a, c, cpu_id); vstd::map::axiom_map_remove_different(b, c, cpu_id); } });
    };
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id implies
        post.cpu_op.view().view()[c as int] == pre.cpu_op.view().view()[c as int] by {}
    other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id);
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_trap_return_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_trap_return(pre, post, cpu_id),
    ensures post.inv(),
{
    assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
    assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by { reveal(cpu_hw_cr3_pcid_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id implies
        post.cpu_op.view().view()[c as int] == pre.cpu_op.view().view()[c as int] by {}
    other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id);
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_trap_divert_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_trap_divert(pre, post, cpu_id),
    ensures post.inv(),
{
    assert(cpu_op_wf(post.cpu_op.view().view(), post.cpu_arr)) by { reveal(cpu_op_wf); };
    assert(cpu_hw_cr3_pcid_wf(post.cpu_hw_cr3_pcid, post.cpu_arr, post.pcid_needflush, post.cpu_op.view().view())) by { reveal(cpu_hw_cr3_pcid_wf); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id implies
        post.cpu_op.view().view()[c as int] == pre.cpu_op.view().view()[c as int] by {}
    other_cpus_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id);
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_regs_written_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, regs: Registers)
    requires
        pre.inv(),
        kernel_k_regs_written(pre, post, cpu_id, regs),
    ensures post.inv(),
{}

pub proof fn kernel_k_fp_regs_written_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, fp: FpState)
    requires
        pre.inv(),
        kernel_k_fp_regs_written(pre, post, cpu_id, fp),
    ensures post.inv(),
{ assert(cpu_fp_wf(post.cpu_fp.view().view(), post.cpu_arr)) by { reveal(cpu_fp_wf); }; }

pub proof fn kernel_k_trap_return_values_written_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64)
    requires
        pre.inv(),
        kernel_k_trap_return_values_written(pre, post, cpu_id, rax, rdx, rsi),
    ensures post.inv(),
{
    assert(cpu_trap_frame_wf(post.cpu_trap_frame.view().view(), post.cpu_arr)) by {
        let a = pre.cpu_trap_frame.view().view();
        let b = post.cpu_trap_frame.view().view();
        reveal(cpu_trap_frame_wf);
        assert_maps_equal!(b, if a.dom().contains(cpu_id) { a.insert(cpu_id, b[cpu_id]) } else { a }, c => { if c != cpu_id { vstd::map::axiom_map_remove_different(a, c, cpu_id); vstd::map::axiom_map_remove_different(b, c, cpu_id); } });
    };
}

pub proof fn kernel_k_user_store_issued_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, store: PendingStore)
    requires
        pre.inv(),
        kernel_k_user_store_issued(pre, post, cpu_id, store),
    ensures post.inv(),
{
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    cpu_op_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view());
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_user_store_committed_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, store: PendingStore)
    requires
        pre.inv(),
        kernel_k_user_store_committed(pre, post, cpu_id, store),
    ensures post.inv(),
{
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    cpu_op_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view());
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_dma_issued_implies_inv_preserved(pre: KernelK, post: KernelK, bdf: PciBdf, dma: PendingDma)
    requires
        pre.inv(),
        kernel_k_dma_issued(pre, post, bdf, dma),
    ensures post.inv(),
{
    assert(post.iommu_tlb.inv()) by { reveal(IommuTLB::inv); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(pending_dma_covered_by_iotlb(post.iommu_tlb)) by { reveal(pending_dma_covered_by_iotlb); reveal(IommuTLB::inv); };
}

pub proof fn kernel_k_dma_completed_implies_inv_preserved(pre: KernelK, post: KernelK, dma: PendingDma)
    requires
        pre.inv(),
        kernel_k_dma_completed(pre, post, dma),
    ensures post.inv(),
{
    assert(post.iommu_tlb.inv()) by { reveal(IommuTLB::inv); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(pending_dma_covered_by_iotlb(post.iommu_tlb)) by { reveal(pending_dma_covered_by_iotlb); };
}

pub proof fn kernel_k_timer_raised_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_timer_raised(pre, post, cpu_id),
    ensures post.inv(),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    let s = pre.cpu_op.view().interrupts()[cpu_id as int];
    let state = CpuInterruptState { pending: s.pending.insert(InterruptVector::Timer), ..s };
    assert(state.pending.contains(InterruptVector::Timer));
    one_cpu_interrupt_state_changed_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id, state);
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

/// A wake-up IPI sent to cpu `cpu_id` in a sender's step (`ipi_wake_for_work`) keeps `inv()`: only the target's pending
/// vectors change, and only if the target exists; then the target is not halting with no vector pending.
pub proof fn ipi_wake_for_work_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_op: post.cpu_op, ..pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers(),
        post.cpu_op.view().interrupts() == if cpu_present(cpu_id) {
            pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState {
                pending: pre.cpu_op.view().interrupts()[cpu_id as int].pending.insert(InterruptVector::Wake), ..pre.cpu_op.view().interrupts()[cpu_id as int]
            })
        } else { pre.cpu_op.view().interrupts() },
        post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided(),
    ensures
        post.inv(),
        cpu_op_unchanged_or_wake_raised(pre.cpu_op.view(), post.cpu_op.view(), cpu_id),
        cpu_present(cpu_id) ==> !cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    if cpu_present(cpu_id) {
        let s = pre.cpu_op.view().interrupts()[cpu_id as int];
        let state = CpuInterruptState { pending: s.pending.insert(InterruptVector::Wake), ..s };
        assert(state.pending.contains(InterruptVector::Wake));
        one_cpu_interrupt_state_changed_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id, state);
        assert(post.cpu_op.view().interrupts()[cpu_id as int].pending.contains(InterruptVector::Wake));
    } else {
        cpu_op_unchanged_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view());
    }
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_interrupt_delivered_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId, vector: InterruptVector)
    requires
        pre.inv(),
        kernel_k_interrupt_delivered(pre, post, cpu_id, vector),
    ensures post.inv(),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    let s = pre.cpu_op.view().interrupts()[cpu_id as int];
    one_cpu_interrupt_state_changed_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id, CpuInterruptState { pending: s.pending.remove(vector), halted: false, ..s });
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_sti_hlt_executed_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_sti_hlt_executed(pre, post, cpu_id),
    ensures post.inv(),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id implies {
        &&& post.cpu_op.view().interrupts()[c as int].interrupt_flag == pre.cpu_op.view().interrupts()[c as int].interrupt_flag
        &&& post.cpu_op.view().interrupts()[c as int].halted == pre.cpu_op.view().interrupts()[c as int].halted
        &&& post.cpu_op.view().halt_decided()[c as int] == pre.cpu_op.view().halt_decided()[c as int]
    } by {}
    assert(pre.cpu_op.view().view()[cpu_id as int] is Idle || pre.cpu_op.view().view()[cpu_id as int] is Off);
    assert(cpu_interrupt_state_wf(post.cpu_op.view())) by { reveal(cpu_interrupt_state_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(cpus_halting_with_no_vector_pending_were_so_in_same_op(pre.cpu_op.view(), post.cpu_op.view()));
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_interrupts_enabled_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_interrupts_enabled(pre, post, cpu_id),
    ensures post.inv(),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    let s = pre.cpu_op.view().interrupts()[cpu_id as int];
    one_cpu_interrupt_state_changed_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id, CpuInterruptState { interrupt_flag: true, ..s });
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

pub proof fn kernel_k_halt_ended_implies_inv_preserved(pre: KernelK, post: KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_halt_ended(pre, post, cpu_id),
    ensures post.inv(),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    let s = pre.cpu_op.view().interrupts()[cpu_id as int];
    one_cpu_interrupt_state_changed_implies_interrupt_state_wf_and_no_new_halting_cpu(pre.cpu_op.view(), post.cpu_op.view(), cpu_id, CpuInterruptState { halted: false, ..s });
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), post.cpu_hw_cr3_pcid, post.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre, post);
}

// Each environment event below happens while a thread is between two of its kernel sections. Its boundary lemma
// shows that the event stays within the step boundary's trusted framing of that thread, given the thread's local
// context `lctx` aligned with the pre-state; alignment keeps every remote cpu the thread holds outside a kernel step.

/// A trap entry on another cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn remote_kernel_k_trap_enter_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, kernel_regs: Registers, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_trap_enter(pre, post, cpu_id, kernel_regs),
        typed_lock_maps_aligned(&pre, &lctx),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_trap_enter_implies_inv_preserved(pre, post, cpu_id, kernel_regs); };
    vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), lctx.cpu_id(), cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), lctx.cpu_id(), cpu_id);
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A trap return on another cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn remote_kernel_k_trap_return_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_trap_return(pre, post, cpu_id),
        typed_lock_maps_aligned(&pre, &lctx),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_trap_return_implies_inv_preserved(pre, post, cpu_id); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A trap diversion of another, marked cpu to its idle loop stays within the step-boundary framing of a thread between
/// its sections.
pub proof fn remote_kernel_k_trap_divert_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_trap_divert(pre, post, cpu_id),
        typed_lock_maps_aligned(&pre, &lctx),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_trap_divert_implies_inv_preserved(pre, post, cpu_id); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A register write on another cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn remote_kernel_k_regs_written_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, regs: Registers, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_regs_written(pre, post, cpu_id, regs),
        typed_lock_maps_aligned(&pre, &lctx),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_regs_written_implies_inv_preserved(pre, post, cpu_id, regs); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A write of extended registers on another cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn remote_kernel_k_fp_regs_written_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, fp: FpState, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_fp_regs_written(pre, post, cpu_id, fp),
        typed_lock_maps_aligned(&pre, &lctx),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_fp_regs_written_implies_inv_preserved(pre, post, cpu_id, fp); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// The trap glue of another cpu writing its return values stays within the step-boundary framing of a thread between its
/// sections.
pub proof fn remote_kernel_k_trap_return_values_written_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_trap_return_values_written(pre, post, cpu_id, rax, rdx, rsi),
        typed_lock_maps_aligned(&pre, &lctx),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_trap_return_values_written_implies_inv_preserved(pre, post, cpu_id, rax, rdx, rsi); };
    vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), lctx.cpu_id(), cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), lctx.cpu_id(), cpu_id);
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A CPU TLB fill stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_cpu_tlb_filled_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_cpu_tlb_filled(pre, post, cpu_id, pcid, added, added_cache),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_cpu_tlb_filled_implies_inv_preserved(pre, post, cpu_id, pcid, added, added_cache); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// An IOTLB fill stays within the step-boundary framing of a thread between its sections: the domain of a write-held
/// IOMMU table gains only present leaves of that table.
pub proof fn kernel_k_iommu_tlb_filled_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, did: VtdDomainId, added: SingleTLB, added_cache: PagingStructureCache,
    lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_iommu_tlb_filled(pre, post, did, added, added_cache),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    kernel_k_iommu_tlb_filled_implies_inv_preserved(pre, post, did, added, added_cache);
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A context-cache fill stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_iommu_context_cache_filled_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, bdf: PciBdf, entry: (PageTableRoot, VtdDomainId), lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_iommu_context_cache_filled(pre, post, bdf, entry),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_iommu_context_cache_filled_implies_inv_preserved(pre, post, bdf, entry); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
    reveal(iommu_table_tlb_entries_present);
}

/// The running-to-idle IPI of `CpuOpArray::ipi_running_to_idle`, which drains the target's store buffer, with the writes
/// `CpuLockedArray::ipi_remote_running_to_idle` makes to the target cpu object and hardware cr3/pcid word, its removal of
/// the target's slot of `cpu_trap_frame` and its reset of the target's extended registers, stays within the step-boundary
/// framing of a thread between its sections that does not hold the target. The IPI runs inside the sender's section, so the
/// invariant after it is assumed.
pub proof fn cpu_op_ipi_running_to_idle_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, default_cr3: PageTableRoot, lctx: LocalContext)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_op: post.cpu_op, cpu_arr: post.cpu_arr, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, cpu_trap_frame: post.cpu_trap_frame, cpu_fp: post.cpu_fp, ..pre }),
        post.cpu_fp.view().view() == pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state()),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle),
        post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id),
        post.cpu_arr.inv(),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().is_init(),
        post.cpu_arr.spec_index(cpu_id).view().view().wf(),
        post.cpu_arr.spec_index(cpu_id).view().locking_thread() == pre.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        post.cpu_arr.spec_index(cpu_id).view().killer_info() == pre.cpu_arr.spec_index(cpu_id).view().killer_info(),
        post.cpu_arr.spec_index(cpu_id).view().view_rodata() == pre.cpu_arr.spec_index(cpu_id).view().view_rodata(),
        post.cpu_arr.spec_index(cpu_id).view().view_ghost() == pre.cpu_arr.spec_index(cpu_id).view().view_ghost(),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == (CpuView { state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None,
            current_cr3: default_cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false, ..pre.cpu_arr.spec_index(cpu_id).view().view().view() }),
        post.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == pre.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm(),
        post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).inv(),
        post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == (default_cr3, KERNEL_DEFAULT_PCID),
        post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu(),
        forall|other_cpu_id: CpuId| #![trigger post.cpu_hw_cr3_pcid.spec_index(other_cpu_id as int)] #![trigger pre.cpu_hw_cr3_pcid.spec_index(other_cpu_id as int)]
            index_valid(NUM_CPUS, other_cpu_id) && other_cpu_id != cpu_id ==> post.cpu_hw_cr3_pcid.spec_index(other_cpu_id as int) == pre.cpu_hw_cr3_pcid.spec_index(other_cpu_id as int),
        typed_lock_maps_aligned(&pre, &lctx),
        post.inv(),
        !lctx.cpu_lock_map().dom().contains(cpu_id),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned);
    reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// The wake-up IPI of `CpuOpArray::mark_idle_after_wake`, which leaves every store buffer unchanged, stays within the step-boundary
/// framing of a thread between its sections that does not run on the target. The IPI runs inside the waker's section, so the
/// invariant after it is assumed.
pub proof fn cpu_op_woken_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        post == (KernelK { cpu_op: post.cpu_op, ..pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle),
        post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers(),
        typed_lock_maps_aligned(&pre, &lctx),
        post.inv(),
        cpu_id != lctx.cpu_id(),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A user store issued on a cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_user_store_issued_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, store: PendingStore, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_user_store_issued(pre, post, cpu_id, store),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_user_store_issued_implies_inv_preserved(pre, post, cpu_id, store); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A user store committed from a cpu's store buffer stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_user_store_committed_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, store: PendingStore, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_user_store_committed(pre, post, cpu_id, store),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_user_store_committed_implies_inv_preserved(pre, post, cpu_id, store); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A DMA request a device issues stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_dma_issued_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, bdf: PciBdf, dma: PendingDma, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_dma_issued(pre, post, bdf, dma),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_dma_issued_implies_inv_preserved(pre, post, bdf, dma); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
    reveal(iommu_table_tlb_entries_present);
}

/// A completed DMA request stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_dma_completed_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, dma: PendingDma, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_dma_completed(pre, post, dma),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_dma_completed_implies_inv_preserved(pre, post, dma); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
    reveal(iommu_table_tlb_entries_present);
}

/// The timer raising its vector on any cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_timer_raised_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_timer_raised(pre, post, cpu_id),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_timer_raised_implies_inv_preserved(pre, post, cpu_id); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// A delivery on any cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_interrupt_delivered_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, vector: InterruptVector, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_interrupt_delivered(pre, post, cpu_id, vector),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_interrupt_delivered_implies_inv_preserved(pre, post, cpu_id, vector); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// `sti; hlt` on any cpu stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_sti_hlt_executed_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_sti_hlt_executed(pre, post, cpu_id),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_sti_hlt_executed_implies_inv_preserved(pre, post, cpu_id); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// The `sti` before a cpu's first kernel step stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_interrupts_enabled_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_interrupts_enabled(pre, post, cpu_id),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_interrupts_enabled_implies_inv_preserved(pre, post, cpu_id); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}

/// The end of a halt outside the model stays within the step-boundary framing of a thread between its sections.
pub proof fn kernel_k_halt_ended_implies_kernel_step_boundary_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_k_halt_ended(pre, post, cpu_id),
        typed_lock_maps_aligned(&pre, &lctx),
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(post.inv()) by { kernel_k_halt_ended_implies_inv_preserved(pre, post, cpu_id); };
    held_kernel_objects_unchanged_reflexive(&pre, &lctx);
    assert(held_owner_rodata_unchanged(pre, post, lctx)) by { reveal(container_thread_wf); reveal(process_thread_wf); reveal(container_process_wf); reveal(container_owned_pages_wf); };
    reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
}
}
