//! TLB safety: every translation a cpu may use for a user access, every IOTLB translation, every pending user store and every
//! pending DMA request names the head of a page mapped at that size, never a free, staged, or kernel-object page; every cached
//! directory or context entry names a page-table page of the table it belongs to; a cpu in user mode runs a covered PCID.
use vstd::prelude::*;
use crate::*;

verus! {
/// A translation that cpu `cpu_id` caches under a user PCID that is current or not marked for flush is a non-empty leaf of the cpu's
/// dirty table for that PCID. Its frame is the head of a `Mapped4k`, `Mapped2m` or `Mapped1g` page of the leaf's size that records the
/// leaf, so it is not free, staged, or an object page; every page inside a cached 2M or 1G frame belongs to that mapped block. An I/O leaf
/// names a BAR page, which is never a managed page.
pub proof fn kernel_inv_implies_cached_translation_names_mapped_page_at(k: KernelK, cpu_id: CpuId, pcid: Pcid, va: VAddr, j: PageIndex)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        !k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
    ensures
        ({
            let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let tlb = k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k();
            let leaf = c.spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
            let idx = page_ptr2page_index(tlb[va].addr);
            tlb.dom().contains(va) ==> {
                &&& k.pt_mp.dom().contains(pt) && leaf is Some && leaf->0.addr == tlb[va].addr
                &&& !leaf->0.perm.is_io ==> index_valid(NUM_PAGES, idx) && k.pg_arr.spec_index(idx).view().view().state == PageState::Mapped4k
                    && k.pg_arr.spec_index(idx).view().view().mappings().contains((pt, va))
                &&& leaf->0.perm.is_io ==> pci_bar_page(k.pci_bars.view(), tlb[va].addr)
                    && (index_valid(NUM_PAGES, idx) ==> k.pg_arr.spec_index(idx).view().view().state is Unavailable)
            }
        }),
        ({
            let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let tlb = k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m();
            let leaf = c.spec_nonempty_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
            let idx = page_ptr2page_index(tlb[va].addr);
            tlb.dom().contains(va) ==> {
                &&& k.pt_mp.dom().contains(pt) && leaf is Some && leaf->0.addr == tlb[va].addr
                &&& !leaf->0.perm.is_io ==> index_valid(NUM_PAGES, idx) && k.pg_arr.spec_index(idx).view().view().state == PageState::Mapped2m
                    && k.pg_arr.spec_index(idx).view().view().mappings().contains((pt, va))
                    && (index_valid(NUM_PAGES, j) && page_index_is_2m_tail_of(idx, j) ==> k.pg_arr.spec_index(j).view().view().state is Merged2m)
                &&& leaf->0.perm.is_io ==> pci_bar_2m_page(k.pci_bars.view(), tlb[va].addr)
            }
        }),
        ({
            let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let tlb = k.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g();
            let leaf = c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va));
            let idx = page_ptr2page_index(tlb[va].addr);
            tlb.dom().contains(va) ==> {
                &&& k.pt_mp.dom().contains(pt) && leaf is Some && leaf->0.addr == tlb[va].addr
                &&& index_valid(NUM_PAGES, idx) && k.pg_arr.spec_index(idx).view().view().state == PageState::Mapped1g
                &&& k.pg_arr.spec_index(idx).view().view().mappings().contains((pt, va))
                &&& index_valid(NUM_PAGES, j) && page_index_is_1g_tail_of(idx, j) ==> k.pg_arr.spec_index(j).view().view().state is Merged1g
            }
        }),
{
    let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
    let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
    let tlb = k.cpu_tlb.spec_index((cpu_id, pcid));
    let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    cpu_tlb_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid);
    cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
    if tlb.tlb_4k().dom().contains(va) {
        let leaf = c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0;
        let idx = page_ptr2page_index(leaf.addr);
        spec_va_4k_valid_index_roundtrip(va); mapped_4k_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i, l2i, l1i);
        pagetable_pci_mappings_wf_nonempty_4k_at(k.pci_bars.view(), k.pt_mp, k.pt_lower.view(), pt, l4i, l3i, l2i, l1i);
        if leaf.perm.is_io && index_valid(NUM_PAGES, idx) {
            let bars = k.pci_bars.view();
            assert(page_index2page_ptr(idx) == leaf.addr) by {
                assert(leaf.addr % 0x1000 == 0) by { assert(PAGE_SZ_4K == 0x1000) by (compute); };
            };
            pci_bar_pages_unavailable_wf_at(bars, k.pg_arr, idx);
        }
    }
    if tlb.tlb_2m().dom().contains(va) {
        let leaf = c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0;
        spec_va_2m_valid_index_roundtrip(va); mapped_2m_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i, l2i);
        pagetable_pci_mappings_wf_nonempty_2m_at(k.pci_bars.view(), k.pt_mp, k.pt_lower.view(), pt, l4i, l3i, l2i);
        hugepage_2m_wf_tail_forward_at(k.pg_arr, page_ptr2page_index(leaf.addr), j);
    }
    if tlb.tlb_1g().dom().contains(va) {
        let leaf = c.spec_nonempty_1g_l3(l4i, l3i)->0;
        spec_va_1g_valid_index_roundtrip(va); mapped_1g_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i);
        hugepage_1g_wf_tail_forward_at(k.pg_arr, page_ptr2page_index(leaf.addr), j);
    }
}

/// An IOTLB translation of domain `did` at `iova` is a 4K leaf of the IOMMU table that carries `did`, and its frame is a `Mapped4k` page
/// that records that leaf.
pub proof fn kernel_inv_implies_iotlb_translation_names_mapped_page_at(k: KernelK, did: VtdDomainId, iova: VAddr)
    requires
        k.inv(),
        vtd_domain_id_valid(did),
        k.iommu_tlb.spec_index(did).tlb_4k().dom().contains(iova),
    ensures
        ({
            let anchor = pci_bdf_of_did(did);
            let it = k.prc_mp.spec_index(k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
            let frame = k.iommu_tlb.spec_index(did).tlb_4k()[iova].addr;
            let page = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view();
            &&& k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().did == Some(did)
            &&& k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) && k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == frame
            &&& page.state == PageState::Mapped4k && page.iommu_mappings().contains((it, iova))
        }),
{
    let anchor = pci_bdf_of_did(did);
    let it = k.prc_mp.spec_index(k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
    assert(k.irt.view().spec_index_iommu_did(anchor.0, anchor.1, anchor.2) == Some(did)) by { reveal(iommu_tlb_wf); };
    k.irt.view().wf_context_entry_at(anchor.0, anchor.1, anchor.2);
    process_iommu_root_table_wf_function_at(k.irt.view(), k.prc_mp, k.it_mp, anchor.0, anchor.1, anchor.2);
    assert(k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) && k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == k.iommu_tlb.spec_index(did).tlb_4k()[iova].addr)
        by { reveal(iommu_tlb_wf); };
    page_mappings_iommu_table_wf_table_at(k.ctn_mp, k.prc_mp, k.it_mp, k.pg_arr, it, iova);
}

/// A pending user store of cpu `c` targets the head of a `Mapped*` page of its size, or for a 4K or 2M store a BAR page or 2M BAR chunk.
pub proof fn kernel_inv_implies_pending_store_names_mapped_page_at(k: KernelK, c: CpuId, s: PendingStore)
    requires
        k.inv(),
        index_valid(NUM_CPUS, c),
        k.cpu_op.store_buffer(c).contains(s),
    ensures
        ({
            let page = k.pg_arr.spec_index(page_ptr2page_index(s.frame)).view().view();
            &&& s.size is SZ4k ==> page.state == PageState::Mapped4k || pci_bar_page(k.pci_bars.view(), s.frame)
            &&& s.size is SZ2m ==> page.state == PageState::Mapped2m || pci_bar_2m_page(k.pci_bars.view(), s.frame)
            &&& s.size is SZ1g ==> page.state == PageState::Mapped1g
        }),
{
    pending_stores_covered_by_tlb_at(k.cpu_op.view(), k.cpu_hw_cr3_pcid, k.cpu_tlb, c, s); store_buffers_empty_in_step_or_off_at(k.cpu_op.view(), c);
    cpu_hw_cr3_pcid_wf_at(k.cpu_hw_cr3_pcid, k.cpu_arr, k.pcid_needflush, k.cpu_op.view().view(), c);
    kernel_inv_implies_cached_translation_names_mapped_page_at(k, c, s.pcid, s.base_va, 0);
}

/// A pending DMA request targets a `Mapped4k` page.
pub proof fn kernel_inv_implies_pending_dma_names_mapped_page_at(k: KernelK, r: PendingDma)
    requires
        k.inv(),
        k.iommu_tlb.pending_dma().contains(r),
    ensures k.pg_arr.spec_index(page_ptr2page_index(r.frame)).view().view().state == PageState::Mapped4k,
{ pending_dma_covered_by_iotlb_at(k.iommu_tlb, r); kernel_inv_implies_iotlb_translation_names_mapped_page_at(k, r.did, r.iova); }

/// A cpu that runs user code, or is on its trap path, has in CR3 the PCID of its live, non-zombie current process, never the
/// kernel's, publishes that (cr3, pcid), keeps a dirty slot naming that process and table, and its cr3 is the root page of that table.
pub proof fn kernel_inv_implies_user_mode_cpu_translates_under_current_process_pcid_at(k: KernelK, cpu_id: CpuId)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        k.cpu_op.view().view()[cpu_id as int] is User || k.cpu_op.view().view()[cpu_id as int] is Trap,
    ensures
        ({
            let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
            let prc = cpu.current_prc->Some_0;
            let pt = k.prc_mp.spec_index(prc).view().pt_ptr;
            let slot = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(cpu.current_pcid);
            let st = k.pg_arr.spec_index(page_ptr2page_index(cpu.current_cr3)).view().view().state;
            &&& k.cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& pcid_valid(cpu.current_pcid) && cpu.current_pcid != KERNEL_DEFAULT_PCID
            &&& cpu.current_prc is Some && k.prc_mp.dom().contains(prc) && !k.prc_mp.spec_index(prc).view().zombie
            &&& k.prc_mp.spec_index(prc).view().pcid == cpu.current_pcid
            &&& cpu.current_pt == Some(pt) && k.pt_mp.dom().contains(pt) && cpu.current_cr3 == k.pt_mp.spec_index(pt).view().higher.cr3
            &&& slot is Some && slot->Some_0.prc_ptr == prc && slot->Some_0.pt_ptr == pt
            &&& page_ptr_valid(cpu.current_cr3) && st is Allocated4k && st->Allocated4k_state is PageTable
            &&& st->Allocated4k_state->PageTable_pt_root == pt && st->Allocated4k_state->PageTable_table_type == PT_TYPE
        }),
{
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    let prc = cpu.current_prc->Some_0;
    let pt = k.prc_mp.spec_index(prc).view().pt_ptr;
    cpu_op_wf_at(k.cpu_op.view().view(), k.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(k.thrd_mp, k.cpu_arr, cpu_id); process_cpu_wf_at(k.prc_mp, k.cpu_arr, cpu_id);
    process_objects_wf_at(k.prc_mp, prc); process_pagetable_wf_process_at(k.prc_mp, k.pt_mp, prc);
    cpu_hw_cr3_pcid_wf_at(k.cpu_hw_cr3_pcid, k.cpu_arr, k.pcid_needflush, k.cpu_op.view().view(), cpu_id);
    pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), pt); whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).higher.wf_l4_cr3_at();
    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, cpu.current_cr3);
}

/// A directory entry that cpu `cpu_id` caches under a user PCID that is current or not marked for flush is a non-empty entry of the
/// cpu's dirty table for that PCID and names an L3, L2 or L1 page of that table, a page-table page of that table and of no other.
pub proof fn kernel_inv_implies_cached_directory_entry_names_table_page_at(k: KernelK, cpu_id: CpuId, pcid: Pcid, l4i: L4Index, l3i: L3Index,
    l2i: L2Index, other: RwLockPageTableRoot)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        !k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
    ensures
        ({
            let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let page = k.cpu_tlb.structure_cache((cpu_id, pcid)).l4_entries[l4i];
            let st = k.pg_arr.spec_index(page_ptr2page_index(page)).view().view().state;
            k.cpu_tlb.structure_cache((cpu_id, pcid)).l4_entries.dom().contains(l4i) ==> {
                &&& k.pt_mp.dom().contains(pt) && c.spec_nonempty_l4(l4i) is Some && c.spec_nonempty_l4(l4i)->0.addr == page && c.higher.l3_tables.view().dom().contains(page)
                &&& page_ptr_valid(page) && st is Allocated4k && st->Allocated4k_state is PageTable
                &&& st->Allocated4k_state->PageTable_pt_root == pt && st->Allocated4k_state->PageTable_table_type == PT_TYPE
                &&& k.pt_mp.dom().contains(other) && whole_pagetable(k.pt_mp, k.pt_lower.view(), other).page_closure().contains(page) ==> other == pt
            }
        }),
        ({
            let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let page = k.cpu_tlb.structure_cache((cpu_id, pcid)).l3_entries[(l4i, l3i)];
            let st = k.pg_arr.spec_index(page_ptr2page_index(page)).view().view().state;
            k.cpu_tlb.structure_cache((cpu_id, pcid)).l3_entries.dom().contains((l4i, l3i)) ==> {
                &&& k.pt_mp.dom().contains(pt) && c.spec_nonempty_l3(l4i, l3i) is Some && c.spec_nonempty_l3(l4i, l3i)->0.addr == page && c.lower.l2_tables.dom().contains(page)
                &&& page_ptr_valid(page) && st is Allocated4k && st->Allocated4k_state is PageTable
                &&& st->Allocated4k_state->PageTable_pt_root == pt && st->Allocated4k_state->PageTable_table_type == PT_TYPE
                &&& k.pt_mp.dom().contains(other) && whole_pagetable(k.pt_mp, k.pt_lower.view(), other).page_closure().contains(page) ==> other == pt
            }
        }),
        ({
            let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let page = k.cpu_tlb.structure_cache((cpu_id, pcid)).l2_entries[(l4i, l3i, l2i)];
            let st = k.pg_arr.spec_index(page_ptr2page_index(page)).view().view().state;
            k.cpu_tlb.structure_cache((cpu_id, pcid)).l2_entries.dom().contains((l4i, l3i, l2i)) ==> {
                &&& k.pt_mp.dom().contains(pt) && c.spec_nonempty_l2(l4i, l3i, l2i) is Some && c.spec_nonempty_l2(l4i, l3i, l2i)->0.addr == page
                    && c.lower.l1_rev_mp.dom().contains(page)
                &&& page_ptr_valid(page) && st is Allocated4k && st->Allocated4k_state is PageTable
                &&& st->Allocated4k_state->PageTable_pt_root == pt && st->Allocated4k_state->PageTable_table_type == PT_TYPE
                &&& k.pt_mp.dom().contains(other) && whole_pagetable(k.pt_mp, k.pt_lower.view(), other).page_closure().contains(page) ==> other == pt
            }
        }),
{
    let pt = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
    let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
    let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
    let oc = whole_pagetable(k.pt_mp, k.pt_lower.view(), other);
    cpu_structure_cache_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid);
    cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
    if !cache.is_empty() {
        pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), pt);
        if cache.l4_entries.dom().contains(l4i) {
            let page = cache.l4_entries[l4i];
            c.higher.wf_l4_at(l4i); pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, page);
            if k.pt_mp.dom().contains(other) && oc.page_closure().contains(page) { pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, other, page); }
        }
        if cache.l3_entries.dom().contains((l4i, l3i)) {
            let page = cache.l3_entries[(l4i, l3i)];
            c.higher.wf_l4_at(l4i); c.l3_links_l2_wf_at(c.spec_nonempty_l4(l4i)->0.addr, l3i); pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, page);
            if k.pt_mp.dom().contains(other) && oc.page_closure().contains(page) { pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, other, page); }
        }
        if cache.l2_entries.dom().contains((l4i, l3i, l2i)) {
            let page = cache.l2_entries[(l4i, l3i, l2i)];
            c.higher.wf_l4_at(l4i); c.l3_links_l2_wf_at(c.spec_nonempty_l4(l4i)->0.addr, l3i); c.wf_l2_at(c.spec_nonempty_l3(l4i, l3i)->0.addr, l2i);
            pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, page);
            if k.pt_mp.dom().contains(other) && oc.page_closure().contains(page) { pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, other, page); }
        }
    }
}

/// A directory entry the remapping unit caches for domain `did` is a present, resolving non-leaf entry of the IOMMU table that carries
/// `did` and names an L3, L2 or L1 page of that table, an IOMMU page-table page of that table.
pub proof fn kernel_inv_implies_iommu_cached_directory_entry_names_table_page_at(k: KernelK, did: VtdDomainId, l4i: L4Index, l3i: L3Index, l2i: L2Index)
    requires
        k.inv(),
        vtd_domain_id_valid(did),
    ensures
        ({
            let anchor = pci_bdf_of_did(did);
            let it = k.prc_mp.spec_index(k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
            let t = k.it_mp.spec_index(it).view();
            let page = k.iommu_tlb.structure_cache(did).l4_entries[l4i];
            let st = k.pg_arr.spec_index(page_ptr2page_index(page)).view().view().state;
            k.iommu_tlb.structure_cache(did).l4_entries.dom().contains(l4i) ==> {
                &&& k.it_mp.dom().contains(it) && t.did == Some(did)
                &&& t.spec_resolve_mapping_l4(l4i) is Some && t.spec_resolve_mapping_l4(l4i)->0.addr == page && t.l3_tables.view().dom().contains(page)
                &&& st is Allocated4k && st->Allocated4k_state is PageTable && st->Allocated4k_state->PageTable_pt_root == it
                &&& st->Allocated4k_state->PageTable_table_type == IOMMU_TYPE
            }
        }),
        ({
            let anchor = pci_bdf_of_did(did);
            let it = k.prc_mp.spec_index(k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
            let t = k.it_mp.spec_index(it).view();
            let page = k.iommu_tlb.structure_cache(did).l3_entries[(l4i, l3i)];
            let st = k.pg_arr.spec_index(page_ptr2page_index(page)).view().view().state;
            k.iommu_tlb.structure_cache(did).l3_entries.dom().contains((l4i, l3i)) ==> {
                &&& k.it_mp.dom().contains(it) && t.did == Some(did)
                &&& t.spec_resolve_mapping_l3(l4i, l3i) is Some && t.spec_resolve_mapping_l3(l4i, l3i)->0.addr == page && t.l2_tables.view().dom().contains(page)
                &&& st is Allocated4k && st->Allocated4k_state is PageTable && st->Allocated4k_state->PageTable_pt_root == it
                &&& st->Allocated4k_state->PageTable_table_type == IOMMU_TYPE
            }
        }),
        ({
            let anchor = pci_bdf_of_did(did);
            let it = k.prc_mp.spec_index(k.irt.view().spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
            let t = k.it_mp.spec_index(it).view();
            let page = k.iommu_tlb.structure_cache(did).l2_entries[(l4i, l3i, l2i)];
            let st = k.pg_arr.spec_index(page_ptr2page_index(page)).view().view().state;
            k.iommu_tlb.structure_cache(did).l2_entries.dom().contains((l4i, l3i, l2i)) ==> {
                &&& k.it_mp.dom().contains(it) && t.did == Some(did)
                &&& t.spec_resolve_mapping_l2(l4i, l3i, l2i) is Some && t.spec_resolve_mapping_l2(l4i, l3i, l2i)->0.addr == page && t.l1_tables.view().dom().contains(page)
                &&& st is Allocated4k && st->Allocated4k_state is PageTable && st->Allocated4k_state->PageTable_pt_root == it
                &&& st->Allocated4k_state->PageTable_table_type == IOMMU_TYPE
            }
        }),
{
    let irt = k.irt.view();
    let anchor = pci_bdf_of_did(did);
    let it = k.prc_mp.spec_index(irt.spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0).view().it_ptr->Some_0;
    let t = k.it_mp.spec_index(it).view();
    let cache = k.iommu_tlb.structure_cache(did);
    iommu_structure_cache_wf_at(k.iommu_tlb, irt, k.it_mp, it, did);
    if !cache.is_empty() {
        irt.wf_context_entry_at(anchor.0, anchor.1, anchor.2); process_iommu_root_table_wf_function_at(irt, k.prc_mp, k.it_mp, anchor.0, anchor.1, anchor.2);
        iommu_table_objects_wf_at(k.it_mp, it);
        if cache.l4_entries.dom().contains(l4i) {
            t.wf_l4_at(l4i); iommu_table_pages_wf_closure_page_at(k.it_mp, k.pg_arr, it, cache.l4_entries[l4i]);
        }
        if cache.l3_entries.dom().contains((l4i, l3i)) {
            t.wf_l4_at(l4i); t.wf_l3_at(t.l4_entry(l4i).addr, l3i); iommu_table_pages_wf_closure_page_at(k.it_mp, k.pg_arr, it, cache.l3_entries[(l4i, l3i)]);
        }
        if cache.l2_entries.dom().contains((l4i, l3i, l2i)) {
            t.wf_l4_at(l4i); t.wf_l3_at(t.l4_entry(l4i).addr, l3i); t.wf_l2_at(t.l3_entry(t.l4_entry(l4i).addr, l3i).addr, l2i);
            iommu_table_pages_wf_closure_page_at(k.it_mp, k.pg_arr, it, cache.l2_entries[(l4i, l3i, l2i)]);
        }
    }
}

/// A context entry the remapping unit caches for B/D/F `bdf` is the present context entry of `bdf`: its root is the root page of the
/// IOMMU table of `bdf`'s owner process, which carries the cached DID, and that page is an IOMMU page-table page of that table.
pub proof fn kernel_inv_implies_cached_context_entry_names_table_root_at(k: KernelK, bdf: PciBdf)
    requires
        k.inv(),
        k.iommu_tlb.context_cache().dom().contains(bdf),
    ensures
        ({
            let prc = k.irt.view().spec_index_owner(bdf.0, bdf.1, bdf.2)->Some_0;
            let it = k.prc_mp.spec_index(prc).view().it_ptr->Some_0;
            let root = k.iommu_tlb.context_cache()[bdf].0;
            let st = k.pg_arr.spec_index(page_ptr2page_index(root)).view().view().state;
            &&& pci_bdf_valid(bdf.0, bdf.1, bdf.2)
            &&& k.irt.view().spec_index_iommu_root(bdf.0, bdf.1, bdf.2) == Some(root) && k.irt.view().spec_index_iommu_did(bdf.0, bdf.1, bdf.2) == Some(k.iommu_tlb.context_cache()[bdf].1)
            &&& k.prc_mp.dom().contains(prc) && k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().prc_ptr == prc
            &&& k.it_mp.spec_index(it).view().cr3 == root && k.it_mp.spec_index(it).view().did == Some(k.iommu_tlb.context_cache()[bdf].1)
            &&& st is Allocated4k && st->Allocated4k_state is PageTable && st->Allocated4k_state->PageTable_pt_root == it
            &&& st->Allocated4k_state->PageTable_table_type == IOMMU_TYPE
        }),
{
    let irt = k.irt.view();
    let prc = irt.spec_index_owner(bdf.0, bdf.1, bdf.2)->Some_0;
    let it = k.prc_mp.spec_index(prc).view().it_ptr->Some_0;
    assert(pci_bdf_valid(bdf.0, bdf.1, bdf.2) && irt.spec_index_iommu_root(bdf.0, bdf.1, bdf.2) == Some(k.iommu_tlb.context_cache()[bdf].0)
        && irt.spec_index_iommu_did(bdf.0, bdf.1, bdf.2) == Some(k.iommu_tlb.context_cache()[bdf].1)) by { reveal(IommuTLB::inv); reveal(iommu_tlb_wf); };
    process_iommu_root_table_wf_function_at(irt, k.prc_mp, k.it_mp, bdf.0, bdf.1, bdf.2);
    iommu_table_objects_wf_at(k.it_mp, it); k.it_mp.spec_index(it).view().wf_l4_at(0);
    iommu_table_pages_wf_closure_page_at(k.it_mp, k.pg_arr, it, k.iommu_tlb.context_cache()[bdf].0);
}
}
