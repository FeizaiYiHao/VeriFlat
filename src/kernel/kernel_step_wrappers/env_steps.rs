use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
/// Under the kernel invariant, a TLB that is `cpu_tlb_subset_of_cacheable` for CPU `cpu_id` and `pcid` in K is
/// `cpu_tlb_subset_of_cacheable_u` in the U state of K.
pub proof fn cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(krnl: &KernelK, cpu_id: CpuId, pcid: Pcid, tlb: SingleTLB, cache: PagingStructureCache)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_tlb_subset_of_cacheable(*krnl, cpu_id, pcid, tlb, cache),
    ensures
        cpu_tlb_subset_of_cacheable_u(kernel_k_to_kernel_u_unfolded(*krnl), cpu_id, pcid, tlb),
        cpu_tlb_subset_of_cacheable_u(kernel_k_to_kernel_u(*krnl), cpu_id, pcid, tlb),
{
    let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_user_projection_at(krnl, cpu_id);
    if pcid != KERNEL_DEFAULT_PCID && cpu.current_pcid == pcid && cpu.current_pt is Some {
        cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, cpu.current_prc->Some_0); kernel_process_user_projection_at(krnl, cpu.current_prc->Some_0);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), cpu.current_pt->Some_0); reveal(WholePageTable::wf_mapping_4k); reveal(WholePageTable::wf_mapping_2m); reveal(PageTableHigher::wf_mapping_1g);
        broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip,
            WholePageTable::spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq, WholePageTable::spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq;
    }
    assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u_unfolded(*krnl)) by { reveal(kernel_k_to_kernel_u); };
}

/// Under the kernel invariant, a TLB that is `iommu_tlb_subset_of_cacheable` for domain `did` in K is
/// `iommu_tlb_subset_of_cacheable_u` in the U state of K; when the owner of `pci_bdf_of_did(did)` is a zombie, its emptied IOMMU
/// table backs no translation.
pub proof fn iommu_tlb_subset_of_cacheable_implies_iommu_tlb_subset_of_cacheable_u(krnl: &KernelK, did: VtdDomainId, tlb: SingleTLB)
    requires
        krnl.inv(),
        vtd_domain_id_valid(did),
        iommu_tlb_subset_of_cacheable(*krnl, did, tlb),
    ensures
        iommu_tlb_subset_of_cacheable_u(kernel_k_to_kernel_u_unfolded(*krnl), did, tlb),
        iommu_tlb_subset_of_cacheable_u(kernel_k_to_kernel_u(*krnl), did, tlb),
{
    let did_bdf = pci_bdf_of_did(did);
    let root_table = krnl.irt.view();
    assert(pci_bdf_valid(pci_bdf_of_did(did).0, pci_bdf_of_did(did).1, pci_bdf_of_did(did).2)) by (nonlinear_arith) requires vtd_domain_id_valid(did);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(krnl); root_table.to_u_eq_owners_and_attached();
    if root_table.spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) == Some(did) {
        let owner = root_table.spec_index_owner(did_bdf.0, did_bdf.1, did_bdf.2)->Some_0;
        let it = krnl.prc_mp.spec_index(owner).view().it_ptr->Some_0;
        assert({
            &&& root_table.spec_index_owner(did_bdf.0, did_bdf.1, did_bdf.2) is Some
            &&& krnl.prc_mp.dom().contains(owner)
            &&& root_table.spec_index_iommu_root(did_bdf.0, did_bdf.1, did_bdf.2) is Some
            &&& krnl.prc_mp.spec_index(owner).view().it_ptr is Some
            &&& krnl.it_mp.dom().contains(it)
            &&& krnl.it_mp.spec_index(it).view().did == Some(did)
        }) by { reveal(process_iommu_root_table_wf); root_table.wf_context_entry_at(did_bdf.0, did_bdf.1, did_bdf.2); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, owner); };
        process_objects_wf_at(krnl.prc_mp, owner); kernel_process_user_projection_at(krnl, owner);
        process_emptied_tables_wf_at(krnl.prc_mp, krnl.pt_mp, krnl.pt_lower.view(), krnl.it_mp, krnl.pg_arr, owner);
        if krnl.prc_mp.spec_index(owner).view().zombie {
            assert(tlb.tlb_4k().dom() =~= Set::<VAddr>::empty() && tlb.tlb_2m().dom() =~= Set::<VAddr>::empty() && tlb.tlb_1g().dom() =~= Set::<VAddr>::empty());
        }
    }
    assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u_unfolded(*krnl)) by { reveal(kernel_k_to_kernel_u); };
}

/// A register write on cpu `cpu_id` is its U step: the registers of the thread the cpu runs become `regs`.
pub proof fn kernel_k_regs_written_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, regs: Registers)
    requires
        pre.inv(),
        kernel_k_regs_written(*pre, *post, cpu_id, regs),
    ensures
        kernel_u_regs_written_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_u_regs_written_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, regs),
{
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let t = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(pre.thrd_mp, pre.cpu_arr, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(kernel_u_regs_written_step_pre(pre_u, cpu_id)) by { reveal(kernel_u_regs_written_step_pre); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(t, ThreadU { regs, ..pre_u.thrd_mp[t] }), x => {
        if pre.thrd_mp.dom().contains(x) { kernel_thread_projection_at(pre, x); kernel_thread_projection_at(post, x); thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, x); }
    });
    assert(kernel_u_regs_written_step(pre_u, post_u, cpu_id, regs)) by { reveal(kernel_u_regs_written_step); reveal(kernel_k_to_kernel_u); };
}

/// A write of extended registers on cpu `cpu_id` is its U step: the extended registers of the thread the cpu runs become `fp`.
pub proof fn kernel_k_fp_regs_written_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, fp: FpState)
    requires
        pre.inv(),
        kernel_k_fp_regs_written(*pre, *post, cpu_id, fp),
    ensures
        kernel_u_fp_regs_written_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_u_fp_regs_written_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, fp),
{
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let t = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(pre.thrd_mp, pre.cpu_arr, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_thread_projection_at(pre, t);
    assert(pre.cpu_fp.view().view().len() == NUM_CPUS) by { reveal(cpu_fp_wf); };
    assert(kernel_u_fp_regs_written_step_pre(pre_u, cpu_id)) by { reveal(kernel_u_fp_regs_written_step_pre); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(t, ThreadU { fp: Some(fp), ..pre_u.thrd_mp[t] }), x => {
        if pre.thrd_mp.dom().contains(x) { kernel_thread_projection_at(pre, x); kernel_thread_projection_at(post, x); thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, x); }
    });
    assert(kernel_u_fp_regs_written_step(pre_u, post_u, cpu_id, fp)) by { reveal(kernel_u_fp_regs_written_step); reveal(kernel_k_to_kernel_u); };
}

/// Writing the return values on cpu `cpu_id` is its U step: `rax`, `rdx` and `rsi` of the thread the cpu runs take them.
pub proof fn kernel_k_trap_return_values_written_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64)
    requires
        pre.inv(),
        kernel_k_trap_return_values_written(*pre, *post, cpu_id, rax, rdx, rsi),
    ensures
        kernel_u_trap_return_values_written_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_u_trap_return_values_written_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, rax, rdx, rsi),
{
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let t = pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    let thread = pre_u.thrd_mp[t];
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(pre.thrd_mp, pre.cpu_arr, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(kernel_u_trap_return_values_written_step_pre(pre_u, cpu_id)) by { reveal(kernel_u_trap_return_values_written_step_pre); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_thread_projection_at(pre, t);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(t, ThreadU { regs: Registers { rax, rdx, rsi, ..thread.regs }, ..thread }), x => {
        let c = pre.thrd_mp.spec_index(x).view().state->RUNNING_cpu_id;
        if pre.thrd_mp.dom().contains(x) { kernel_thread_projection_at(pre, x); kernel_thread_projection_at(post, x); thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, x); }
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
    assert(kernel_u_trap_return_values_written_step(pre_u, post_u, cpu_id, rax, rdx, rsi)) by { reveal(kernel_u_trap_return_values_written_step); reveal(kernel_k_to_kernel_u); };
}

/// Under the kernel invariant a CPU TLB fill in K is the U step `kernel_u_cpu_tlb_filled_step` when the projection shows
/// `(cpu_id, pcid)`; under a user PCID other than the cpu's current one that is marked for a flush, the projection shows nothing
/// there before or after, and the fill leaves the U state unchanged.
pub proof fn kernel_k_cpu_tlb_filled_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_cpu_tlb_filled(*pre, *post, cpu_id, pcid, added, added_cache),
    ensures
        pcid == KERNEL_DEFAULT_PCID || !pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid
            ==> kernel_u_cpu_tlb_filled_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, pcid, added),
        pcid != KERNEL_DEFAULT_PCID && pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush && pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
            ==> kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{
    reveal(kernel_k_to_kernel_u);
    assert(pre.cpu_tlb.view().dom().contains((cpu_id, pcid))) by { reveal(CpuTLB::inv); };
    if pcid == KERNEL_DEFAULT_PCID || !pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid {
        reveal(kernel_u_cpu_tlb_filled_step); cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(pre, cpu_id, pcid, added, added_cache);
        assert_maps_equal!(cpu_tlb_to_u(*post), cpu_tlb_to_u(*pre).insert((cpu_id, pcid), single_tlb_union(cpu_tlb_to_u(*pre)[(cpu_id, pcid)], added)));
    } else { assert_maps_equal!(cpu_tlb_to_u(*post), cpu_tlb_to_u(*pre)); }
}

/// Under the kernel invariant an IOTLB fill in K is the U step `kernel_u_iommu_tlb_filled_step`.
pub proof fn kernel_k_iommu_tlb_filled_implies_u_step(pre: &KernelK, post: &KernelK, did: VtdDomainId, added: SingleTLB, added_cache: PagingStructureCache)
    requires
        pre.inv(),
        kernel_k_iommu_tlb_filled(*pre, *post, did, added, added_cache),
    ensures kernel_u_iommu_tlb_filled_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), did, added),
{
    reveal(kernel_u_iommu_tlb_filled_step); reveal(kernel_k_to_kernel_u);
    iommu_tlb_subset_of_cacheable_implies_iommu_tlb_subset_of_cacheable_u(pre, did, added);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}

/// A context-cache fill leaves the U state unchanged.
pub proof fn kernel_k_iommu_context_cache_filled_implies_u_step(pre: &KernelK, post: &KernelK, bdf: PciBdf, entry: (PageTableRoot, VtdDomainId))
    requires
        pre.inv(),
        kernel_k_iommu_context_cache_filled(*pre, *post, bdf, entry),
    ensures kernel_u_iommu_context_cache_filled_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post)),
{ reveal(kernel_u_iommu_context_cache_filled_step); reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A user store issued on cpu `cpu_id` leaves the U state unchanged: store buffers are not user-visible.
pub proof fn kernel_k_user_store_issued_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId, store: PendingStore)
    requires kernel_k_user_store_issued(*pre, *post, cpu_id, store),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A user store committed from cpu `cpu_id`'s store buffer leaves the U state unchanged.
pub proof fn kernel_k_user_store_committed_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId, store: PendingStore)
    requires kernel_k_user_store_committed(*pre, *post, cpu_id, store),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A DMA request issued by the device at `bdf` leaves the U state unchanged: pending DMA is not user-visible.
pub proof fn kernel_k_dma_issued_implies_u_unchanged(pre: &KernelK, post: &KernelK, bdf: PciBdf, dma: PendingDma)
    requires kernel_k_dma_issued(*pre, *post, bdf, dma),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// The timer raising its vector on cpu `cpu_id` leaves the U state unchanged: the interrupt hardware is not user-visible.
pub proof fn kernel_k_timer_raised_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires kernel_k_timer_raised(*pre, *post, cpu_id),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A delivery on cpu `cpu_id` leaves the U state unchanged.
pub proof fn kernel_k_interrupt_delivered_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId, vector: InterruptVector)
    requires kernel_k_interrupt_delivered(*pre, *post, cpu_id, vector),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// `sti; hlt` on cpu `cpu_id` leaves the U state unchanged.
pub proof fn kernel_k_sti_hlt_executed_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires kernel_k_sti_hlt_executed(*pre, *post, cpu_id),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// The `sti` before cpu `cpu_id`'s first kernel step leaves the U state unchanged.
pub proof fn kernel_k_interrupts_enabled_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires kernel_k_interrupts_enabled(*pre, *post, cpu_id),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A halt of cpu `cpu_id` ended outside the model leaves the U state unchanged.
pub proof fn kernel_k_halt_ended_implies_u_unchanged(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires kernel_k_halt_ended(*pre, *post, cpu_id),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A completed DMA request leaves the U state unchanged.
pub proof fn kernel_k_dma_completed_implies_u_unchanged(pre: &KernelK, post: &KernelK, dma: PendingDma)
    requires kernel_k_dma_completed(*pre, *post, dma),
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ reveal(kernel_k_to_kernel_u); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); }

/// A trap entry on cpu `cpu_id` is the U step `kernel_u_trap_enter_step`: the frame of its trap-frame slot takes the registers the
/// running thread had in user mode, so no thread's registers change.
pub proof fn kernel_k_trap_enter_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, kernel_regs: Registers)
    requires
        pre.inv(),
        kernel_k_trap_enter(*pre, *post, cpu_id, kernel_regs),
    ensures
        kernel_u_trap_enter_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_u_trap_enter_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
{
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(kernel_u_trap_enter_step_pre(pre_u, cpu_id)) by { reveal(kernel_u_trap_enter_step_pre); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, x => {
        let c = pre.thrd_mp.spec_index(x).view().state->RUNNING_cpu_id;
        if pre.thrd_mp.dom().contains(x) { kernel_thread_projection_at(pre, x); kernel_thread_projection_at(post, x); thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, x); }
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
    assert(kernel_u_trap_enter_step(pre_u, post_u, cpu_id)) by {
        reveal(kernel_u_trap_enter_step); reveal(kernel_k_to_kernel_u);
        assert(post_u.cpu_arr =~= pre_u.cpu_arr.update(cpu_id as int, CpuU { op: CpuOpState::Trap, ..pre_u.cpu_arr[cpu_id as int] }));
    };
}

/// A trap return on cpu `cpu_id` is the U step `kernel_u_trap_return_step`: the cpu loads the frame of its trap-frame slot, so no
/// thread's registers change.
pub proof fn kernel_k_trap_return_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_trap_return(*pre, *post, cpu_id),
    ensures
        kernel_u_trap_return_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_u_trap_return_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
{
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(kernel_u_trap_return_step_pre(pre_u, cpu_id)) by { reveal(kernel_u_trap_return_step_pre); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, x => {
        if pre.thrd_mp.dom().contains(x) { kernel_thread_projection_at(pre, x); kernel_thread_projection_at(post, x); }
    });
    assert(kernel_u_trap_return_step(pre_u, post_u, cpu_id)) by {
        reveal(kernel_u_trap_return_step); reveal(kernel_k_to_kernel_u);
        assert(post_u.cpu_arr =~= pre_u.cpu_arr.update(cpu_id as int, CpuU { op: CpuOpState::User, ..pre_u.cpu_arr[cpu_id as int] }));
    };
}

/// A trap divert on cpu `cpu_id` is the U step `kernel_u_trap_divert_step`: the cpu stays out of user mode, so no thread's
/// registers change.
pub proof fn kernel_k_trap_divert_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires
        pre.inv(),
        kernel_k_trap_divert(*pre, *post, cpu_id),
    ensures
        kernel_u_trap_divert_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_u_trap_divert_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
{
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    cpu_op_wf_at(pre.cpu_op.view().view(), pre.cpu_arr, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(kernel_u_trap_divert_step_pre(pre_u, cpu_id)) by { reveal(kernel_u_trap_divert_step_pre); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, x => {
        if pre.thrd_mp.dom().contains(x) { kernel_thread_projection_at(pre, x); kernel_thread_projection_at(post, x); }
    });
    assert(kernel_u_trap_divert_step(pre_u, post_u, cpu_id)) by {
        reveal(kernel_u_trap_divert_step); reveal(kernel_k_to_kernel_u);
        assert(post_u.cpu_arr =~= pre_u.cpu_arr.update(cpu_id as int, CpuU { op: CpuOpState::Idle, ..pre_u.cpu_arr[cpu_id as int] }));
    };
}
}
