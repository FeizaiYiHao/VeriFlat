use vstd::prelude::*;
use crate::*;

verus! {
// Hardware environment events: a CPU or a remapping unit caches what its walker may read at any time, also inside a
// kernel section. A walker reads only present leaves of the table it runs, so each event adds only such translations.

/// `tlb` with the entries of `added` cached on top; an entry `added` names wins.
pub open spec fn single_tlb_union(tlb: SingleTLB, added: SingleTLB) -> SingleTLB {
    SingleTLB { tlb_4k: tlb.tlb_4k.union_prefer_right(added.tlb_4k), tlb_2m: tlb.tlb_2m.union_prefer_right(added.tlb_2m), tlb_1g: tlb.tlb_1g.union_prefer_right(added.tlb_1g) }
}

/// `tlb` and `cache` hold only what CPU `cpu_id` may cache under `pcid` in state `k`: present leaves and present non-leaf
/// entries of the table it runs when `pcid` is its current PCID, nothing for another non-default PCID. The default PCID is
/// unconstrained: the model does not track it.
pub open spec fn cpu_tlb_subset_of_cacheable(k: KernelK, cpu_id: CpuId, pcid: Pcid, tlb: SingleTLB, cache: PagingStructureCache) -> bool {
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    if pcid == KERNEL_DEFAULT_PCID {
        true
    } else if cpu.current_pcid == pcid && cpu.current_pt is Some {
        let table = whole_pagetable(k.pt_mp, k.pt_lower.view(), cpu.current_pt->Some_0);
        single_tlb_subset_of_present_pagetable(tlb, table) && single_structure_cache_subset_of_present_pagetable(cache, table)
    } else {
        tlb.is_empty() && cache.is_empty()
    }
}

/// `tlb` holds only what the IOTLB may cache for domain `did` in state `k`: present leaves of the IOMMU table attached at
/// `did_bdf`, the B/D/F `pci_bdf_of_did(did)`, when `did_bdf` carries `did`, and nothing otherwise. Managed IOMMU words satisfy W
/// implies R, so hardware R-or-W reachability is exactly this present/R view.
pub open spec fn iommu_tlb_subset_of_cacheable(k: KernelK, did: VtdDomainId, tlb: SingleTLB) -> bool {
    let did_bdf = pci_bdf_of_did(did);
    let root_table = k.irt.view();
    if root_table.spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) == Some(did) {
        let iommu_table = k.it_mp.spec_index(k.prc_mp.spec_index(root_table.spec_index_owner(did_bdf.0, did_bdf.1, did_bdf.2)->Some_0).view().it_ptr->Some_0);
        single_iotlb_subset_of_present_iommu_table(tlb, iommu_table.view())
    } else {
        tlb.is_empty()
    }
}

/// Every directory entry `cache` keeps is a present non-leaf entry of `table` whose path resolves, naming the table page it
/// links.
pub open spec fn single_structure_cache_subset_of_present_iommu_table(cache: PagingStructureCache, table: IommuTable) -> bool {
    &&& forall|l4i: L4Index| #![trigger cache.l4_entries.dom().contains(l4i)]
        cache.l4_entries.dom().contains(l4i) ==> pei_valid(l4i) && table.spec_resolve_mapping_l4(l4i) is Some && table.spec_resolve_mapping_l4(l4i)->0.addr == cache.l4_entries.spec_index(l4i)
    &&& forall|key: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(key)]
        cache.l3_entries.dom().contains(key) ==> pei_valid(key.0) && pei_valid(key.1) && table.spec_resolve_mapping_l3(key.0, key.1) is Some
            && table.spec_resolve_mapping_l3(key.0, key.1)->0.addr == cache.l3_entries.spec_index(key)
    &&& forall|key: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(key)]
        cache.l2_entries.dom().contains(key) ==> pei_valid(key.0) && pei_valid(key.1) && pei_valid(key.2) && table.spec_resolve_mapping_l2(key.0, key.1, key.2) is Some
            && table.spec_resolve_mapping_l2(key.0, key.1, key.2)->0.addr == cache.l2_entries.spec_index(key)
}

/// `cache` holds only what the paging-structure caches may hold for domain `did` in state `k`: present non-leaf entries of the
/// IOMMU table attached at `did_bdf`, the B/D/F `pci_bdf_of_did(did)`, when `did_bdf` carries `did`, and nothing otherwise.
pub open spec fn iommu_structure_cache_subset_of_cacheable(k: KernelK, did: VtdDomainId, cache: PagingStructureCache) -> bool {
    let did_bdf = pci_bdf_of_did(did);
    let root_table = k.irt.view();
    if root_table.spec_index_iommu_did(did_bdf.0, did_bdf.1, did_bdf.2) == Some(did) {
        let iommu_table = k.it_mp.spec_index(k.prc_mp.spec_index(root_table.spec_index_owner(did_bdf.0, did_bdf.1, did_bdf.2)->Some_0).view().it_ptr->Some_0);
        single_structure_cache_subset_of_present_iommu_table(cache, iommu_table.view())
    } else {
        cache.is_empty()
    }
}

/// The context entry of `bdf` is present with exactly root `entry.0` and domain `entry.1`.
pub open spec fn iommu_context_entry_matches(k: KernelK, bdf: PciBdf, entry: (PageTableRoot, VtdDomainId)) -> bool {
    &&& pci_bdf_valid(bdf.0, bdf.1, bdf.2)
    &&& k.irt.view().spec_index_iommu_root(bdf.0, bdf.1, bdf.2) == Some(entry.0)
    &&& k.irt.view().spec_index_iommu_did(bdf.0, bdf.1, bdf.2) == Some(entry.1)
}

/// Every cached translation names a leaf of the U page table `table`, which shows only present leaves.
pub open spec fn single_tlb_subset_of_pagetable_u(tlb: SingleTLB, table: PageTableU) -> bool {
    &&& forall|va: VAddr| #![trigger tlb.tlb_4k().dom().contains(va)] tlb.tlb_4k().dom().contains(va)
        ==> table.mapping_4k.dom().contains(va) && spec_tlb_entry_equal_to_map_entry(tlb.tlb_4k().spec_index(va), table.mapping_4k.spec_index(va))
    &&& forall|va: VAddr| #![trigger tlb.tlb_2m().dom().contains(va)] tlb.tlb_2m().dom().contains(va)
        ==> table.mapping_2m.dom().contains(va) && spec_tlb_entry_equal_to_map_entry(tlb.tlb_2m().spec_index(va), table.mapping_2m.spec_index(va))
    &&& forall|va: VAddr| #![trigger tlb.tlb_1g().dom().contains(va)] tlb.tlb_1g().dom().contains(va)
        ==> table.mapping_1g.dom().contains(va) && spec_tlb_entry_equal_to_map_entry(tlb.tlb_1g().spec_index(va), table.mapping_1g.spec_index(va))
}

/// U form of `cpu_tlb_subset_of_cacheable`: `tlb` holds only leaves of the U page table of the process CPU `cpu_id` runs when
/// `pcid` is that process's PCID, and nothing for another non-default PCID.
pub open spec fn cpu_tlb_subset_of_cacheable_u(u: KernelU, cpu_id: CpuId, pcid: Pcid, tlb: SingleTLB) -> bool {
    let current_prc_ptr = u.cpu_arr.spec_index(cpu_id as int).current_prc;
    let process = u.prc_mp.spec_index(current_prc_ptr->Some_0);
    if pcid == KERNEL_DEFAULT_PCID {
        true
    } else if current_prc_ptr is Some && u.prc_mp.dom().contains(current_prc_ptr->Some_0) && process.pcid == pcid && process.pt is Some {
        single_tlb_subset_of_pagetable_u(tlb, process.pt->Some_0)
    } else {
        tlb.is_empty()
    }
}

/// `entry` is the translation of the present 4K leaf at `va` of `table`: one entry of
/// `single_tlb_subset_of_present_pagetable`.
pub open spec fn tlb_4k_entry_present_in_pagetable(entry: TLBEntry, table: WholePageTable, va: VAddr) -> bool {
    let nonempty = table.spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    let leaf = table.spec_resolve_mapping_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    &&& va_4k_valid(va)
    &&& table.kernel_l4_end() <= spec_v2l4index(va)
    &&& nonempty is Some
    &&& spec_tlb_entry_equal_to_page_entry(entry, nonempty->0)
    &&& leaf is Some
    &&& leaf->0.perm.present
}

/// `entry` is the translation of the present 2M leaf at `va` of `table`: one entry of
/// `single_tlb_subset_of_present_pagetable`.
pub open spec fn tlb_2m_entry_present_in_pagetable(entry: TLBEntry, table: WholePageTable, va: VAddr) -> bool {
    let nonempty = table.spec_nonempty_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
    let leaf = table.spec_resolve_mapping_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
    &&& va_2m_valid(va)
    &&& table.kernel_l4_end() <= spec_v2l4index(va)
    &&& nonempty is Some
    &&& spec_tlb_entry_equal_to_page_entry(entry, nonempty->0)
    &&& leaf is Some
    &&& leaf->0.perm.present
}

/// `entry` is the translation of the present 1G leaf at `va` of `table`: one entry of
/// `single_tlb_subset_of_present_pagetable`.
pub open spec fn tlb_1g_entry_present_in_pagetable(entry: TLBEntry, table: WholePageTable, va: VAddr) -> bool {
    let nonempty = table.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va));
    let leaf = table.spec_resolve_mapping_1g_l3(spec_v2l4index(va), spec_v2l3index(va));
    &&& va_1g_valid(va)
    &&& table.kernel_l4_end() <= spec_v2l4index(va)
    &&& nonempty is Some
    &&& spec_tlb_entry_equal_to_page_entry(entry, nonempty->0)
    &&& leaf is Some
    &&& leaf->0.perm.present
}

/// Every translation `tlb` caches is one `old_tlb` caches alike that a per-address flush of `len` pages from `start_va` does
/// not drop, or a present leaf of `table`: the TLB of one `(cpu, pcid)` right after such a flush while it runs `table`.
pub open spec fn single_tlb_va_range_flushed_kept_or_present(old_tlb: SingleTLB, tlb: SingleTLB, table: WholePageTable, start_va: VAddr, len: usize, stride_2m: bool) -> bool {
    &&& forall|va: VAddr| #![trigger tlb.tlb_4k().dom().contains(va)] #![trigger tlb.tlb_4k().spec_index(va)] tlb.tlb_4k().dom().contains(va)
        ==> (!va_range_flush_drops_4k(start_va, len, stride_2m, va) && old_tlb.tlb_4k().contains_pair(va, tlb.tlb_4k().spec_index(va))) || tlb_4k_entry_present_in_pagetable(tlb.tlb_4k().spec_index(va), table, va)
    &&& forall|va: VAddr| #![trigger tlb.tlb_2m().dom().contains(va)] #![trigger tlb.tlb_2m().spec_index(va)] tlb.tlb_2m().dom().contains(va)
        ==> (!va_range_flush_drops_2m(start_va, len, stride_2m, va) && old_tlb.tlb_2m().contains_pair(va, tlb.tlb_2m().spec_index(va))) || tlb_2m_entry_present_in_pagetable(tlb.tlb_2m().spec_index(va), table, va)
    &&& forall|va: VAddr| #![trigger tlb.tlb_1g().dom().contains(va)] #![trigger tlb.tlb_1g().spec_index(va)] tlb.tlb_1g().dom().contains(va)
        ==> (!va_range_flush_drops_1g(start_va, len, stride_2m, va) && old_tlb.tlb_1g().contains_pair(va, tlb.tlb_1g().spec_index(va))) || tlb_1g_entry_present_in_pagetable(tlb.tlb_1g().spec_index(va), table, va)
}

/// The structure-cache form of `single_tlb_va_range_flushed_kept_or_present`: every directory entry `cache` keeps is one
/// `old_cache` keeps alike that the flush does not drop, or a non-empty entry of `table` whose path resolves.
pub open spec fn single_structure_cache_va_range_flushed_kept_or_present(old_cache: PagingStructureCache, cache: PagingStructureCache, table: WholePageTable, start_va: VAddr, len: usize,
    stride_2m: bool) -> bool
{
    &&& forall|l4i: L4Index| #![trigger cache.l4_entries.dom().contains(l4i)] #![trigger cache.l4_entries.spec_index(l4i)] cache.l4_entries.dom().contains(l4i)
        ==> (!va_range_flush_drops_l4_entry(start_va, len, stride_2m, l4i) && old_cache.l4_entries.contains_pair(l4i, cache.l4_entries.spec_index(l4i)))
            || (table.kernel_l4_end() <= l4i && pei_valid(l4i) && table.spec_nonempty_l4(l4i) is Some && table.spec_nonempty_l4(l4i)->0.addr == cache.l4_entries.spec_index(l4i)
                && table.spec_resolve_mapping_l4(l4i) is Some)
    &&& forall|idx: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(idx)] #![trigger cache.l3_entries.spec_index(idx)] cache.l3_entries.dom().contains(idx)
        ==> (!va_range_flush_drops_1g(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, 0, 0))) && old_cache.l3_entries.contains_pair(idx, cache.l3_entries.spec_index(idx)))
            || (table.kernel_l4_end() <= idx.0 && pei_valid(idx.0) && pei_valid(idx.1) && table.spec_nonempty_l3(idx.0, idx.1) is Some
                && table.spec_nonempty_l3(idx.0, idx.1)->0.addr == cache.l3_entries.spec_index(idx) && table.spec_resolve_mapping_l3(idx.0, idx.1) is Some)
    &&& forall|idx: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(idx)] #![trigger cache.l2_entries.spec_index(idx)] cache.l2_entries.dom().contains(idx)
        ==> (!va_range_flush_drops_2m(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, idx.2, 0))) && old_cache.l2_entries.contains_pair(idx, cache.l2_entries.spec_index(idx)))
            || (table.kernel_l4_end() <= idx.0 && pei_valid(idx.0) && pei_valid(idx.1) && pei_valid(idx.2) && table.spec_nonempty_l2(idx.0, idx.1, idx.2) is Some
                && table.spec_nonempty_l2(idx.0, idx.1, idx.2)->0.addr == cache.l2_entries.spec_index(idx) && table.spec_resolve_mapping_l2(idx.0, idx.1, idx.2) is Some)
}

/// A page walk in `table` that starts at its root or at an entry of `cache` may read the L3 page of L4 index `l4i`: the root
/// entry is present, or `cache` holds it, present in `table` or hidden there.
pub open spec fn walk_reaches_l3_page(table: WholePageTable, cache: PagingStructureCache, l4i: L4Index) -> bool {
    cache.l4_entries.dom().contains(l4i) || table.spec_resolve_mapping_l4(l4i) is Some
}

/// The L2 page of `(l4i, l3i)`: `cache` holds the L3 entry, or the walk reads it present in the L3 page.
pub open spec fn walk_reaches_l2_page(table: WholePageTable, cache: PagingStructureCache, l4i: L4Index, l3i: L3Index) -> bool {
    ||| cache.l3_entries.dom().contains((l4i, l3i))
    ||| walk_reaches_l3_page(table, cache, l4i) && table.spec_nonempty_l3(l4i, l3i) is Some && table.spec_nonempty_l3(l4i, l3i)->0.perm.present
}

/// The L1 page of `(l4i, l3i, l2i)`: `cache` holds the L2 entry, or the walk reads it present in the L2 page.
pub open spec fn walk_reaches_l1_page(table: WholePageTable, cache: PagingStructureCache, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> bool {
    ||| cache.l2_entries.dom().contains((l4i, l3i, l2i))
    ||| walk_reaches_l2_page(table, cache, l4i, l3i) && table.spec_nonempty_l2(l4i, l3i, l2i) is Some && table.spec_nonempty_l2(l4i, l3i, l2i)->0.perm.present
}

/// `single_tlb_va_range_flushed_kept_or_present` with every walk the processor may make: a translation that is not kept is a
/// present leaf of `table` read by a walk from the root or from an entry of `old_cache`, even one `table` no longer resolves.
pub open spec fn single_tlb_va_range_flushed_kept_or_walked(old_tlb: SingleTLB, tlb: SingleTLB, old_cache: PagingStructureCache, table: WholePageTable, start_va: VAddr, len: usize,
    stride_2m: bool) -> bool
{
    &&& forall|va: VAddr| #![trigger tlb.tlb_4k().dom().contains(va)] #![trigger tlb.tlb_4k().spec_index(va)] tlb.tlb_4k().dom().contains(va)
        ==> (!va_range_flush_drops_4k(start_va, len, stride_2m, va) && old_tlb.tlb_4k().contains_pair(va, tlb.tlb_4k().spec_index(va))) || {
            let leaf = table.spec_nonempty_4k_l1(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
            &&& va_4k_valid(va) && table.kernel_l4_end() <= spec_v2l4index(va)
            &&& walk_reaches_l1_page(table, old_cache, spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va))
            &&& leaf is Some && leaf->0.perm.present && spec_tlb_entry_equal_to_page_entry(tlb.tlb_4k().spec_index(va), leaf->0)
        }
    &&& forall|va: VAddr| #![trigger tlb.tlb_2m().dom().contains(va)] #![trigger tlb.tlb_2m().spec_index(va)] tlb.tlb_2m().dom().contains(va)
        ==> (!va_range_flush_drops_2m(start_va, len, stride_2m, va) && old_tlb.tlb_2m().contains_pair(va, tlb.tlb_2m().spec_index(va))) || {
            let leaf = table.spec_nonempty_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
            &&& va_2m_valid(va) && table.kernel_l4_end() <= spec_v2l4index(va)
            &&& walk_reaches_l2_page(table, old_cache, spec_v2l4index(va), spec_v2l3index(va))
            &&& leaf is Some && leaf->0.perm.present && spec_tlb_entry_equal_to_page_entry(tlb.tlb_2m().spec_index(va), leaf->0)
        }
    &&& forall|va: VAddr| #![trigger tlb.tlb_1g().dom().contains(va)] #![trigger tlb.tlb_1g().spec_index(va)] tlb.tlb_1g().dom().contains(va)
        ==> (!va_range_flush_drops_1g(start_va, len, stride_2m, va) && old_tlb.tlb_1g().contains_pair(va, tlb.tlb_1g().spec_index(va))) || {
            let leaf = table.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va));
            &&& va_1g_valid(va) && table.kernel_l4_end() <= spec_v2l4index(va)
            &&& walk_reaches_l3_page(table, old_cache, spec_v2l4index(va))
            &&& leaf is Some && leaf->0.perm.present && spec_tlb_entry_equal_to_page_entry(tlb.tlb_1g().spec_index(va), leaf->0)
        }
}

/// The structure-cache form of `single_tlb_va_range_flushed_kept_or_walked`: a directory entry that is not kept is a present
/// entry of `table` read by such a walk.
pub open spec fn single_structure_cache_va_range_flushed_kept_or_walked(old_cache: PagingStructureCache, cache: PagingStructureCache, table: WholePageTable, start_va: VAddr, len: usize,
    stride_2m: bool) -> bool
{
    &&& forall|l4i: L4Index| #![trigger cache.l4_entries.dom().contains(l4i)] #![trigger cache.l4_entries.spec_index(l4i)] cache.l4_entries.dom().contains(l4i)
        ==> (!va_range_flush_drops_l4_entry(start_va, len, stride_2m, l4i) && old_cache.l4_entries.contains_pair(l4i, cache.l4_entries.spec_index(l4i))) || {
            let entry = table.spec_nonempty_l4(l4i);
            &&& table.kernel_l4_end() <= l4i && pei_valid(l4i)
            &&& entry is Some && entry->0.perm.present && entry->0.addr == cache.l4_entries.spec_index(l4i)
        }
    &&& forall|idx: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(idx)] #![trigger cache.l3_entries.spec_index(idx)] cache.l3_entries.dom().contains(idx)
        ==> (!va_range_flush_drops_1g(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, 0, 0))) && old_cache.l3_entries.contains_pair(idx, cache.l3_entries.spec_index(idx))) || {
            let entry = table.spec_nonempty_l3(idx.0, idx.1);
            &&& table.kernel_l4_end() <= idx.0 && pei_valid(idx.0) && pei_valid(idx.1)
            &&& walk_reaches_l3_page(table, old_cache, idx.0)
            &&& entry is Some && entry->0.perm.present && entry->0.addr == cache.l3_entries.spec_index(idx)
        }
    &&& forall|idx: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(idx)] #![trigger cache.l2_entries.spec_index(idx)] cache.l2_entries.dom().contains(idx)
        ==> (!va_range_flush_drops_2m(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, idx.2, 0))) && old_cache.l2_entries.contains_pair(idx, cache.l2_entries.spec_index(idx))) || {
            let entry = table.spec_nonempty_l2(idx.0, idx.1, idx.2);
            &&& table.kernel_l4_end() <= idx.0 && pei_valid(idx.0) && pei_valid(idx.1) && pei_valid(idx.2)
            &&& walk_reaches_l2_page(table, old_cache, idx.0, idx.1)
            &&& entry is Some && entry->0.perm.present && entry->0.addr == cache.l2_entries.spec_index(idx)
        }
}

/// What the processor guarantees of `(cpu_id, pcid)` in state `k` right after a per-address flush of `len` pages from `start_va`
/// that found `old_tlb` and `old_cache`. A cpu that does not run `pcid` starts no walk under it and keeps only what the flush does
/// not drop. One that runs it may also load what a walk from the root of its table or from any entry of `old_cache` reads: a walk
/// may run before the flush drops the entry it starts from. The pages those walks read are known only while the cpu's cr3 roots a
/// well-formed table of `k` that holds every entry of `old_cache`; otherwise nothing is promised.
pub open spec fn cpu_tlb_va_range_flushed_kept_or_walked(k: KernelK, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, old_tlb: SingleTLB, tlb: SingleTLB,
    old_cache: PagingStructureCache, cache: PagingStructureCache) -> bool
{
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    let table = whole_pagetable(k.pt_mp, k.pt_lower.view(), cpu.current_pt->Some_0);
    if cpu.current_pcid == pcid {
        cpu.current_pt is Some && k.pt_mp.dom().contains(cpu.current_pt->Some_0) && cpu.current_cr3 == table.higher.cr3 && table.wf()
            && single_structure_cache_subset_of_whole_pagetable(old_cache, table) ==> {
            &&& single_tlb_va_range_flushed_kept_or_walked(old_tlb, tlb, old_cache, table, start_va, len, stride_2m)
            &&& single_structure_cache_va_range_flushed_kept_or_walked(old_cache, cache, table, start_va, len, stride_2m)
        }
    } else {
        single_tlb_va_range_flushed_kept(old_tlb, tlb, start_va, len, stride_2m) && single_structure_cache_va_range_flushed_kept(old_cache, cache, start_va, len, stride_2m)
    }
}

/// What the kernel proves from `cpu_tlb_va_range_flushed_kept_or_walked` while no thread write-holds the table the cpu runs
/// (`running_table_not_wlocked_implies_va_range_flush_loads_only_resolving_entries`): `(cpu_id, pcid)` holds the translations and
/// directory entries of `old_tlb` and `old_cache` the flush does not drop, plus present leaves and directory entries on
/// resolving paths of that table when `pcid` is its current PCID.
pub open spec fn cpu_tlb_va_range_flushed(k: KernelK, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, old_tlb: SingleTLB, tlb: SingleTLB, old_cache: PagingStructureCache,
    cache: PagingStructureCache) -> bool
{
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    if cpu.current_pcid == pcid && cpu.current_pt is Some {
        let table = whole_pagetable(k.pt_mp, k.pt_lower.view(), cpu.current_pt->Some_0);
        single_tlb_va_range_flushed_kept_or_present(old_tlb, tlb, table, start_va, len, stride_2m) && single_structure_cache_va_range_flushed_kept_or_present(old_cache, cache, table, start_va, len, stride_2m)
    } else {
        single_tlb_va_range_flushed_kept(old_tlb, tlb, start_va, len, stride_2m) && single_structure_cache_va_range_flushed_kept(old_cache, cache, start_va, len, stride_2m)
    }
}

/// U form of `single_tlb_va_range_flushed_kept_or_present`: a translation the flush keeps, or a leaf of the U page table `table`.
pub open spec fn single_tlb_va_range_flushed_kept_or_present_u(old_tlb: SingleTLB, tlb: SingleTLB, table: PageTableU, start_va: VAddr, len: usize, stride_2m: bool) -> bool {
    &&& forall|va: VAddr| #![trigger tlb.tlb_4k().dom().contains(va)] #![trigger tlb.tlb_4k().spec_index(va)] tlb.tlb_4k().dom().contains(va)
        ==> (!va_range_flush_drops_4k(start_va, len, stride_2m, va) && old_tlb.tlb_4k().contains_pair(va, tlb.tlb_4k().spec_index(va)))
            || (table.mapping_4k.dom().contains(va) && spec_tlb_entry_equal_to_map_entry(tlb.tlb_4k().spec_index(va), table.mapping_4k.spec_index(va)))
    &&& forall|va: VAddr| #![trigger tlb.tlb_2m().dom().contains(va)] #![trigger tlb.tlb_2m().spec_index(va)] tlb.tlb_2m().dom().contains(va)
        ==> (!va_range_flush_drops_2m(start_va, len, stride_2m, va) && old_tlb.tlb_2m().contains_pair(va, tlb.tlb_2m().spec_index(va)))
            || (table.mapping_2m.dom().contains(va) && spec_tlb_entry_equal_to_map_entry(tlb.tlb_2m().spec_index(va), table.mapping_2m.spec_index(va)))
    &&& forall|va: VAddr| #![trigger tlb.tlb_1g().dom().contains(va)] #![trigger tlb.tlb_1g().spec_index(va)] tlb.tlb_1g().dom().contains(va)
        ==> (!va_range_flush_drops_1g(start_va, len, stride_2m, va) && old_tlb.tlb_1g().contains_pair(va, tlb.tlb_1g().spec_index(va)))
            || (table.mapping_1g.dom().contains(va) && spec_tlb_entry_equal_to_map_entry(tlb.tlb_1g().spec_index(va), table.mapping_1g.spec_index(va)))
}

/// U form of `cpu_tlb_va_range_flushed`: the translations of `old_tlb` the flush keeps, plus leaves of the U page table of
/// the process CPU `cpu_id` runs when `pcid` is that process's PCID.
pub open spec fn cpu_tlb_va_range_flushed_u(u: KernelU, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, old_tlb: SingleTLB, tlb: SingleTLB) -> bool {
    let current_prc_ptr = u.cpu_arr.spec_index(cpu_id as int).current_prc;
    let process = u.prc_mp.spec_index(current_prc_ptr->Some_0);
    if current_prc_ptr is Some && u.prc_mp.dom().contains(current_prc_ptr->Some_0) && process.pcid == pcid && process.pt is Some {
        single_tlb_va_range_flushed_kept_or_present_u(old_tlb, tlb, process.pt->Some_0, start_va, len, stride_2m)
    } else {
        single_tlb_va_range_flushed_kept(old_tlb, tlb, start_va, len, stride_2m)
    }
}

/// U form of `iommu_tlb_subset_of_cacheable`: `tlb` holds only leaves of the U IOMMU table of the owner of `did_bdf`, the B/D/F
/// `pci_bdf_of_did(did)`, when `did_bdf` is attached and that table carries `did`, and nothing otherwise.
pub open spec fn iommu_tlb_subset_of_cacheable_u(u: KernelU, did: VtdDomainId, tlb: SingleTLB) -> bool {
    let did_bdf = pci_bdf_of_did(did);
    let owner_prc_ptr = u.iommu_root_table.owners.spec_index(did_bdf.0 as int).spec_index(did_bdf.1 as int).spec_index(did_bdf.2 as int)->Some_0;
    let owner = u.prc_mp.spec_index(owner_prc_ptr);
    if u.iommu_root_table.attached.spec_index(did_bdf.0 as int).spec_index(did_bdf.1 as int).spec_index(did_bdf.2 as int)
        && u.iommu_root_table.owners.spec_index(did_bdf.0 as int).spec_index(did_bdf.1 as int).spec_index(did_bdf.2 as int) is Some
        && u.prc_mp.dom().contains(owner_prc_ptr) && owner.it is Some && owner.it->Some_0.did == Some(did) {
        single_tlb_subset_of_pagetable_u(tlb, owner.it->Some_0)
    } else {
        tlb.is_empty()
    }
}

/// CPU `cpu_id` caches translations `added` and paging-structure entries `added_cache` under `pcid`; nothing else changes.
pub open spec fn kernel_k_cpu_tlb_filled(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, added_cache: PagingStructureCache) -> bool {
    let cache = pre.cpu_tlb.structure_cache((cpu_id, pcid));
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pcid_valid(pcid)
    &&& cpu_tlb_subset_of_cacheable(pre, cpu_id, pcid, added, added_cache)
    &&& post == (KernelK { cpu_tlb: post.cpu_tlb, ..pre })
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view().insert((cpu_id, pcid), single_tlb_union(pre.cpu_tlb.spec_index((cpu_id, pcid)), added))
    &&& post.cpu_tlb.structure_caches() == pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), PagingStructureCache {
        l4_entries: cache.l4_entries.union_prefer_right(added_cache.l4_entries), l3_entries: cache.l3_entries.union_prefer_right(added_cache.l3_entries), l2_entries: cache.l2_entries.union_prefer_right(added_cache.l2_entries) })
    &&& forall|other_cpu_id: CpuId, other_pcid: Pcid|
        #![trigger post.cpu_tlb.spec_index((other_cpu_id, other_pcid))] #![trigger pre.cpu_tlb.spec_index((other_cpu_id, other_pcid))] #![trigger post.cpu_tlb.structure_cache((other_cpu_id, other_pcid))] #![trigger pre.cpu_tlb.structure_cache((other_cpu_id, other_pcid))]
        (other_cpu_id, other_pcid) != (cpu_id, pcid) ==> post.cpu_tlb.spec_index((other_cpu_id, other_pcid)) == pre.cpu_tlb.spec_index((other_cpu_id, other_pcid)) && post.cpu_tlb.structure_cache((other_cpu_id, other_pcid)) == pre.cpu_tlb.structure_cache((other_cpu_id, other_pcid))
}

/// The IOTLB caches translations `added` and paging-structure entries `added_cache` for domain `did`; nothing else changes.
pub open spec fn kernel_k_iommu_tlb_filled(pre: KernelK, post: KernelK, did: VtdDomainId, added: SingleTLB, added_cache: PagingStructureCache) -> bool {
    let cache = pre.iommu_tlb.structure_cache(did);
    &&& vtd_domain_id_valid(did)
    &&& iommu_tlb_subset_of_cacheable(pre, did, added)
    &&& iommu_structure_cache_subset_of_cacheable(pre, did, added_cache)
    &&& post == (KernelK { iommu_tlb: post.iommu_tlb, ..pre })
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view().insert(did, single_tlb_union(pre.iommu_tlb.spec_index(did), added))
    &&& post.iommu_tlb.structure_caches() == pre.iommu_tlb.structure_caches().insert(did, PagingStructureCache {
        l4_entries: cache.l4_entries.union_prefer_right(added_cache.l4_entries), l3_entries: cache.l3_entries.union_prefer_right(added_cache.l3_entries), l2_entries: cache.l2_entries.union_prefer_right(added_cache.l2_entries) })
    &&& forall|other_did: VtdDomainId| #![trigger post.iommu_tlb.spec_index(other_did)] #![trigger pre.iommu_tlb.spec_index(other_did)] other_did != did ==> post.iommu_tlb.spec_index(other_did) == pre.iommu_tlb.spec_index(other_did)
    &&& post.iommu_tlb.context_cache() == pre.iommu_tlb.context_cache()
    &&& post.iommu_tlb.pending_dma() == pre.iommu_tlb.pending_dma()
}

/// The context cache caches the present context entry of `bdf`; nothing else changes.
pub open spec fn kernel_k_iommu_context_cache_filled(pre: KernelK, post: KernelK, bdf: PciBdf, entry: (PageTableRoot, VtdDomainId)) -> bool {
    &&& iommu_context_entry_matches(pre, bdf, entry)
    &&& post == (KernelK { iommu_tlb: post.iommu_tlb, ..pre })
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& forall|did: VtdDomainId| #![trigger post.iommu_tlb.spec_index(did)] #![trigger pre.iommu_tlb.spec_index(did)] post.iommu_tlb.spec_index(did) == pre.iommu_tlb.spec_index(did)
    &&& post.iommu_tlb.structure_caches() == pre.iommu_tlb.structure_caches()
    &&& post.iommu_tlb.context_cache() == pre.iommu_tlb.context_cache().insert(bdf, entry)
    &&& post.iommu_tlb.pending_dma() == pre.iommu_tlb.pending_dma()
}

/// Cpu `cpu_id` leaves user mode for its trap path at `syscall` or an interrupt gate: the trap handler saves the cpu's
/// registers into the frame of its trap-frame slot and runs on with the unconstrained registers `kernel_regs`; nothing else
/// changes.
pub open spec fn kernel_k_trap_enter(pre: KernelK, post: KernelK, cpu_id: CpuId, kernel_regs: Registers) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is User
    &&& post == (KernelK { cpu_op: post.cpu_op, cpu_regs: post.cpu_regs, cpu_trap_frame: post.cpu_trap_frame, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Trap)
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view().update(cpu_id as int, kernel_regs)
    &&& post.cpu_trap_frame.view().view().dom() == pre.cpu_trap_frame.view().view().dom()
    &&& post.cpu_trap_frame.view().view().remove(cpu_id) == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).addr() == pre.cpu_trap_frame.view().view().spec_index(cpu_id).addr()
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == pre.cpu_regs.view().view().spec_index(cpu_id as int)
}

/// Cpu `cpu_id` returns from its trap path to user mode at `sysretq` or `iretq`, loading its registers from the frame of its
/// trap-frame slot; nothing else changes.
pub open spec fn kernel_k_trap_return(pre: KernelK, post: KernelK, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is Trap
    &&& post == (KernelK { cpu_op: post.cpu_op, cpu_regs: post.cpu_regs, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::User)
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view().update(cpu_id as int, pre.cpu_trap_frame.view().view().spec_index(cpu_id).value())
}

/// Cpu `cpu_id`, marked by a killer, leaves its trap path for its idle loop: at `restore_frame` after the running-to-idle IPI,
/// or into `run_idle` after a syscall, fault, or tick whose own-cpu lock returned at once on the mark; nothing else changes.
pub open spec fn kernel_k_trap_divert(pre: KernelK, post: KernelK, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is Trap
    &&& pre.cpu_arr.spec_index(cpu_id).view().being_killed()
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle)
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
}

/// User code on cpu `cpu_id`, which runs in user mode, writes `regs` to the cpu's registers; nothing else changes.
pub open spec fn kernel_k_regs_written(pre: KernelK, post: KernelK, cpu_id: CpuId, regs: Registers) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is User
    &&& post == (KernelK { cpu_regs: post.cpu_regs, ..pre })
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view().update(cpu_id as int, regs)
}

/// User code on cpu `cpu_id`, which runs in user mode with its extended registers enabled, writes `fp`, content of this machine's components, to them;
/// nothing else changes.
pub open spec fn kernel_k_fp_regs_written(pre: KernelK, post: KernelK, cpu_id: CpuId, fp: FpState) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is User
    &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().fp_on
    &&& fp_state_wf(fp)
    &&& post == (KernelK { cpu_fp: post.cpu_fp, ..pre })
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view().update(cpu_id as int, fp)
}

/// The trap glue of cpu `cpu_id` writes a syscall's return values `rax`, `rdx` and `rsi` into the frame of its trap-frame
/// slot; nothing else changes.
pub open spec fn kernel_k_trap_return_values_written(pre: KernelK, post: KernelK, cpu_id: CpuId, rax: u64, rdx: u64, rsi: u64) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is Trap
    &&& post == (KernelK { cpu_trap_frame: post.cpu_trap_frame, ..pre })
    &&& post.cpu_trap_frame.view().view().dom() == pre.cpu_trap_frame.view().view().dom()
    &&& post.cpu_trap_frame.view().view().remove(cpu_id) == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).addr() == pre.cpu_trap_frame.view().view().spec_index(cpu_id).addr()
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == (Registers { rax, rdx, rsi, ..pre.cpu_trap_frame.view().view().spec_index(cpu_id).value() })
}

/// Cpu `cpu_id`, in user mode, issues the user store `store`: translated through the writable TLB entry of size `store.size` at
/// `store.base_va` under the non-default PCID of its hardware cr3/pcid word, it will write into the frame at `store.frame`. The
/// store waits in the cpu's store buffer; nothing else changes.
pub open spec fn kernel_k_user_store_issued(pre: KernelK, post: KernelK, cpu_id: CpuId, store: PendingStore) -> bool {
    let tlb = single_tlb_of_size(pre.cpu_tlb.spec_index((cpu_id, store.pcid)), store.size);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().spec_index(cpu_id as int) is User
    &&& pcid_valid(store.pcid)
    &&& store.pcid != KERNEL_DEFAULT_PCID
    &&& pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view().1 == store.pcid
    &&& tlb.dom().contains(store.base_va)
    &&& tlb.spec_index(store.base_va).write
    &&& tlb.spec_index(store.base_va).addr == store.frame
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers().insert(cpu_id, pre.cpu_op.view().store_buffer(cpu_id).insert(store))
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
}

/// The store buffer of cpu `cpu_id` writes its pending user store `store` to memory; nothing else changes.
pub open spec fn kernel_k_user_store_committed(pre: KernelK, post: KernelK, cpu_id: CpuId, store: PendingStore) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().store_buffer(cpu_id).contains(store)
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers().insert(cpu_id, pre.cpu_op.view().store_buffer(cpu_id).remove(store))
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
}

/// The device at B/D/F `bdf` issues the DMA request `dma`: the remapping units translate it through the domain the context
/// cache names for `bdf` and that domain's 4K IOTLB entry at `dma.iova`, writable for a write, to the frame at `dma.frame`.
/// The request stays pending until it completes; nothing else changes.
pub open spec fn kernel_k_dma_issued(pre: KernelK, post: KernelK, bdf: PciBdf, dma: PendingDma) -> bool {
    let tlb = pre.iommu_tlb.spec_index(dma.did).tlb_4k();
    &&& pre.iommu_tlb.context_cache().dom().contains(bdf)
    &&& pre.iommu_tlb.context_cache().spec_index(bdf).1 == dma.did
    &&& tlb.dom().contains(dma.iova)
    &&& tlb.spec_index(dma.iova).addr == dma.frame
    &&& dma.write ==> tlb.spec_index(dma.iova).write
    &&& post == (KernelK { iommu_tlb: post.iommu_tlb, ..pre })
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& forall|did: VtdDomainId| #![trigger post.iommu_tlb.spec_index(did)] #![trigger pre.iommu_tlb.spec_index(did)] post.iommu_tlb.spec_index(did) == pre.iommu_tlb.spec_index(did)
    &&& post.iommu_tlb.context_cache() == pre.iommu_tlb.context_cache()
    &&& post.iommu_tlb.structure_caches() == pre.iommu_tlb.structure_caches()
    &&& post.iommu_tlb.pending_dma() == pre.iommu_tlb.pending_dma().insert(dma)
}

/// The local APIC timer of cpu `cpu_id` raises the timer vector: it joins the cpu's pending vectors; nothing else changes.
/// The model lets this happen at any time. The glue's timer is one-shot: armed with `TICK` (`start_timer`), it raises its
/// vector once, when the count runs out, and that vector stays pending until it is delivered; every run of the timer handler
/// re-arms the timer while `timer_on`, which is set when the cpu starts to run threads and cleared, with the timer stopped,
/// while it is Off; the timer keeps counting while the cpu is halted (CPUID.06H:EAX.ARAT, which a timer build requires at
/// boot). In the `no-timer` build its entry stays masked and nothing arms it, except that `reset_after=` unmasks it on cpu
/// 0 in TSC-deadline mode for one interrupt, whose delivery resets the machine.
pub open spec fn kernel_k_timer_raised(pre: KernelK, post: KernelK, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState {
        pending: pre.cpu_op.view().interrupts()[cpu_id as int].pending.insert(InterruptVector::Timer), ..pre.cpu_op.view().interrupts()[cpu_id as int]
    })
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
}

/// Cpu `cpu_id`, with its interrupt flag set, takes the pending vector `vector`: the local APIC dispatches it (from the IRR to
/// the ISR) and the cpu enters its gate; the vector leaves the pending vectors and the cpu is no longer halted; nothing else
/// changes. In user mode this dispatch starts the trap entry, which follows as `kernel_k_trap_enter`. What the handler does
/// next is ordinary trap-layer code, not part of this event.
pub open spec fn kernel_k_interrupt_delivered(pre: KernelK, post: KernelK, cpu_id: CpuId, vector: InterruptVector) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().interrupts()[cpu_id as int].pending.contains(vector)
    &&& pre.cpu_op.view().interrupts()[cpu_id as int].interrupt_flag
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState {
        pending: pre.cpu_op.view().interrupts()[cpu_id as int].pending.remove(vector), halted: false, ..pre.cpu_op.view().interrupts()[cpu_id as int]
    })
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
}

/// Cpu `cpu_id`, which decided to halt in its last kernel step, executes `sti; hlt` (`halt_until_interrupt`): its interrupt
/// flag is set and its halt decision is used up. Whether it is halted afterwards is left open, because each case occurs:
/// with no vector pending it halts; with a vector accepted by its local APIC it resumes at once and the vector is delivered
/// next (`kernel_k_interrupt_delivered`); with a vector still on its way it halts until the vector arrives; and an NMI
/// between the two instructions makes it skip the `hlt` (`handle_nmi`). The two instructions are one event because nothing
/// that changes model state is delivered between them: no maskable interrupt (the STI shadow), no NMI after which the
/// `hlt` still executes, and no SMI (platform assumption, TrustedBase §6.7). Nothing else changes.
pub open spec fn kernel_k_sti_hlt_executed(pre: KernelK, post: KernelK, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().halt_decided()[cpu_id as int]
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided().update(cpu_id as int, false)
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState {
        interrupt_flag: true, halted: post.cpu_op.view().interrupts()[cpu_id as int].halted, ..pre.cpu_op.view().interrupts()[cpu_id as int]
    })
}

/// Cpu `cpu_id`, outside a kernel step with its interrupt flag clear and no halt decided, executes `sti`: its flag is set;
/// nothing else changes. The trap layer does this once per cpu, before the cpu's first kernel step (`enter_first_thread`
/// on the boot cpu, `enter_off_cpu` on an AP), so that it calls every verified entry with the flag set (TrustedBase §6.1).
pub open spec fn kernel_k_interrupts_enabled(pre: KernelK, post: KernelK, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& !(pre.cpu_op.view().view().spec_index(cpu_id as int) is InStep)
    &&& !pre.cpu_op.view().interrupts()[cpu_id as int].interrupt_flag
    &&& !pre.cpu_op.view().halt_decided()[cpu_id as int]
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState {
        interrupt_flag: true, ..pre.cpu_op.view().interrupts()[cpu_id as int]
    })
}

/// A halted cpu `cpu_id` resumes without a `kernel_k_interrupt_delivered` of its own: an NMI of the platform; a flush
/// NMI that arrives after a halt begun later than its sender's step (the remote flushes run in the sender's Release
/// phase); an SMI whose handler does not restart the halt; a vector outside the model; or a further instance of a
/// modelled vector that was on its way while an earlier one was delivered, which the pending set does not hold
/// (TrustedBase §6.7). It is no longer halted; nothing else changes.
pub open spec fn kernel_k_halt_ended(pre: KernelK, post: KernelK, cpu_id: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().interrupts()[cpu_id as int].halted
    &&& post == (KernelK { cpu_op: post.cpu_op, ..pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState {
        halted: false, ..pre.cpu_op.view().interrupts()[cpu_id as int]
    })
}

/// The pending DMA request `dma` completes; nothing else changes.
pub open spec fn kernel_k_dma_completed(pre: KernelK, post: KernelK, dma: PendingDma) -> bool {
    &&& pre.iommu_tlb.pending_dma().contains(dma)
    &&& post == (KernelK { iommu_tlb: post.iommu_tlb, ..pre })
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& forall|did: VtdDomainId| #![trigger post.iommu_tlb.spec_index(did)] #![trigger pre.iommu_tlb.spec_index(did)] post.iommu_tlb.spec_index(did) == pre.iommu_tlb.spec_index(did)
    &&& post.iommu_tlb.context_cache() == pre.iommu_tlb.context_cache()
    &&& post.iommu_tlb.structure_caches() == pre.iommu_tlb.structure_caches()
    &&& post.iommu_tlb.pending_dma() == pre.iommu_tlb.pending_dma().remove(dma)
}

/// U step of `kernel_k_cpu_tlb_filled`: CPU `cpu_id` caches `added` under `pcid`.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_tlb_filled_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, pcid: Pcid, added: SingleTLB) -> bool {
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pcid_valid(pcid)
    &&& cpu_tlb_subset_of_cacheable_u(old_u, cpu_id, pcid, added)
    &&& new_u == (KernelU { cpu_tlb: old_u.cpu_tlb.insert((cpu_id, pcid), single_tlb_union(old_u.cpu_tlb.spec_index((cpu_id, pcid)), added)), ..old_u })
}

/// U step of `kernel_k_iommu_tlb_filled`: the IOTLB caches `added` for domain `did`.
#[verifier::opaque]
pub open spec fn kernel_u_iommu_tlb_filled_step(old_u: KernelU, new_u: KernelU, did: VtdDomainId, added: SingleTLB) -> bool {
    &&& vtd_domain_id_valid(did)
    &&& iommu_tlb_subset_of_cacheable_u(old_u, did, added)
    &&& new_u == (KernelU { iommu_tlb: old_u.iommu_tlb.insert(did, single_tlb_union(old_u.iommu_tlb.spec_index(did), added)), ..old_u })
}

/// U step of `kernel_k_iommu_context_cache_filled`: the context cache is not user-visible, so nothing changes.
#[verifier::opaque]
pub open spec fn kernel_u_iommu_context_cache_filled_step(old_u: KernelU, new_u: KernelU) -> bool { new_u == old_u }
}
