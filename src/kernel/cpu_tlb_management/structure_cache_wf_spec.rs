use vstd::prelude::*;
use crate::*;
verus! {
    /// Every directory entry a CPU's paging-structure cache keeps is a user entry the table still holds, present or as a
    /// placeholder, naming the same page: the structure-cache form of `single_tlb_subset_of_whole_pagetable`.
    pub open spec fn single_structure_cache_subset_of_whole_pagetable(cache: PagingStructureCache, table: WholePageTable) -> bool {
        &&& forall|l4i: L4Index| #![trigger cache.l4_entries.dom().contains(l4i)] #![trigger cache.l4_entries.spec_index(l4i)]
            cache.l4_entries.dom().contains(l4i) ==> table.kernel_l4_end() <= l4i && pei_valid(l4i) && table.spec_nonempty_l4(l4i) is Some && table.spec_nonempty_l4(l4i)->0.addr == cache.l4_entries.spec_index(l4i)
        &&& forall|idx: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(idx)] #![trigger cache.l3_entries.spec_index(idx)]
            cache.l3_entries.dom().contains(idx) ==> table.kernel_l4_end() <= idx.0 && pei_valid(idx.0) && pei_valid(idx.1)
                && table.spec_nonempty_l3(idx.0, idx.1) is Some && table.spec_nonempty_l3(idx.0, idx.1)->0.addr == cache.l3_entries.spec_index(idx)
        &&& forall|idx: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(idx)] #![trigger cache.l2_entries.spec_index(idx)]
            cache.l2_entries.dom().contains(idx) ==> table.kernel_l4_end() <= idx.0 && pei_valid(idx.0) && pei_valid(idx.1) && pei_valid(idx.2)
                && table.spec_nonempty_l2(idx.0, idx.1, idx.2) is Some && table.spec_nonempty_l2(idx.0, idx.1, idx.2)->0.addr == cache.l2_entries.spec_index(idx)
    }

    /// Every directory entry the cache keeps is non-empty and its path resolves: the shape after a flush or a CR3 write, the
    /// structure-cache form of `single_tlb_subset_of_present_pagetable`.
    pub open spec fn single_structure_cache_subset_of_present_pagetable(cache: PagingStructureCache, table: WholePageTable) -> bool {
        &&& single_structure_cache_subset_of_whole_pagetable(cache, table)
        &&& forall|l4i: L4Index| #![trigger cache.l4_entries.spec_index(l4i)] cache.l4_entries.dom().contains(l4i) ==> table.spec_resolve_mapping_l4(l4i) is Some
        &&& forall|idx: (L4Index, L3Index)| #![trigger cache.l3_entries.spec_index(idx)] cache.l3_entries.dom().contains(idx) ==> table.spec_resolve_mapping_l3(idx.0, idx.1) is Some
        &&& forall|idx: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.spec_index(idx)] cache.l2_entries.dom().contains(idx) ==> table.spec_resolve_mapping_l2(idx.0, idx.1, idx.2) is Some
    }

    /// The cache of CPU `cpu_id` keeps a directory entry the table no longer resolves only while `cpu_id` is listed stale
    /// for it: an L2 entry by the record of its 2M window while the L3 path still resolves, any other entry by the table
    /// record. The structure-cache form of `single_tlb_present_or_stale`.
    pub open spec fn single_structure_cache_present_or_stale(cache: PagingStructureCache, table: WholePageTable, cpu_id: CpuId) -> bool {
        &&& forall|l4i: L4Index| #![trigger cache.l4_entries.spec_index(l4i)]
            cache.l4_entries.dom().contains(l4i) && table.spec_resolve_mapping_l4(l4i) is None ==> table.higher.table_stale_cpus.view().contains(cpu_id)
        &&& forall|idx: (L4Index, L3Index)| #![trigger cache.l3_entries.spec_index(idx)]
            cache.l3_entries.dom().contains(idx) && table.spec_resolve_mapping_l3(idx.0, idx.1) is None ==> table.higher.table_stale_cpus.view().contains(cpu_id)
        &&& forall|idx: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.spec_index(idx)]
            cache.l2_entries.dom().contains(idx) && table.spec_resolve_mapping_l2(idx.0, idx.1, idx.2) is None ==> if table.spec_resolve_mapping_l3(idx.0, idx.1) is Some {
                let window_key = (table.window_l2_page(idx.0, idx.1), idx.2);
                &&& table.lower.window_stale_cpus.dom().contains(window_key)
                &&& table.lower.window_stale_cpus.spec_index(window_key).contains(cpu_id)
            } else {
                table.higher.table_stale_cpus.view().contains(cpu_id)
            }
    }

    /// No usable paging-structure cache names table page `pg_ptr`: under every non-default PCID that is current or not
    /// marked for flush, no CPU keeps an L4, L3, or L2 entry pointing at it. Inactive, marked PCIDs are flushed before
    /// their next activation, as in `cpu_structure_cache_wf`.
    pub open spec fn table_page_unreferenced_by_structure_caches(cpu_tlb: CpuTLB, cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray, pg_ptr: PageMapPtr) -> bool {
        forall|cpu_id: CpuId, pcid: Pcid|
            #![trigger cpu_tlb.structure_cache((cpu_id, pcid))]
            index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            && (!pcid_needflush.spec_index(cpu_id, pcid).view().needflush || cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) ==> {
                let cache = cpu_tlb.structure_cache((cpu_id, pcid));
                &&& forall|l4i: L4Index| #![trigger cache.l4_entries.dom().contains(l4i)] cache.l4_entries.dom().contains(l4i) ==> cache.l4_entries.spec_index(l4i) != pg_ptr
                &&& forall|idx: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(idx)] cache.l3_entries.dom().contains(idx) ==> cache.l3_entries.spec_index(idx) != pg_ptr
                &&& forall|idx: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(idx)] cache.l2_entries.dom().contains(idx) ==> cache.l2_entries.spec_index(idx) != pg_ptr
            }
    }

    /// A CPU keeps paging-structure entries under a PCID only for its dirty table: each is an entry the table holds, and
    /// one the table no longer resolves only while the CPU is listed stale for it. Inactive, marked PCIDs remain exempt
    /// until their next activation flush, as in `cpu_tlb_wf`. That the dirty entry exists and its table is in `pt_mp` is
    /// `cpu_dirty_map_wf` (`cpu_dirty_map_wf_nonempty_cache_at`).
    // Proof dependency (confirmed): cpu_dirty_map_covers_nonempty_caches, cpu_dirty_map_process_pcid_match, process_pagetable_wf.
    #[verifier::opaque]
    pub open spec fn cpu_structure_cache_wf(cpu_tlb: CpuTLB, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray) -> bool {
        forall|cpu_id: CpuId, pcid: Pcid|
            #![trigger cpu_tlb.structure_cache((cpu_id, pcid))]
            cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid)
                && !cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
                ==> {
                    let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
                    let table = whole_pagetable(pt_mp, pt_lower, dirty_entry->Some_0.pt_ptr);
                    &&& single_structure_cache_subset_of_whole_pagetable(cpu_tlb.structure_cache((cpu_id, pcid)), table)
                    &&& single_structure_cache_present_or_stale(cpu_tlb.structure_cache((cpu_id, pcid)), table, cpu_id)
                }
    }

    pub proof fn cpu_structure_cache_wf_at(cpu_tlb: CpuTLB, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, cpu_arr: CpuLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_id: CpuId, pcid: Pcid)
        requires cpu_structure_cache_wf(cpu_tlb, pt_mp, pt_lower, cpu_arr, pcid_needflush),
        ensures
            cpu_dirty_entry_live(cpu_arr, pcid_needflush, cpu_tlb, cpu_id, pcid) && !cpu_tlb.structure_cache((cpu_id, pcid)).is_empty() ==> {
                let dirty_entry = cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
                let table = whole_pagetable(pt_mp, pt_lower, dirty_entry->Some_0.pt_ptr);
                &&& single_structure_cache_subset_of_whole_pagetable(cpu_tlb.structure_cache((cpu_id, pcid)), table)
                &&& single_structure_cache_present_or_stale(cpu_tlb.structure_cache((cpu_id, pcid)), table, cpu_id)
            },
    { reveal(cpu_structure_cache_wf); }

    /// While no thread write-holds `table`, the only table CPU `cpu_id` can run under `pcid`, a per-address flush of that pair loads
    /// only present entries on resolving paths, whatever cached directory entry a walk starts from. The table record is empty,
    /// so every cached L4 and L3 entry resolves, and a cached L2 entry that does not resolve names a hidden L1 page, which holds
    /// no present entry.
    pub proof fn running_table_not_wlocked_implies_va_range_flush_loads_only_resolving_entries(k: KernelK, cpu_id: CpuId, pcid: Pcid, table: RwLockPageTableRoot, start_va: VAddr, len: usize,
        stride_2m: bool, tlb: SingleTLB, cache: PagingStructureCache)
        requires
            k.inv(),
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            k.pt_mp.dom().contains(table),
            !(k.pt_mp.spec_index(table).locking_thread() is Write),
            k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid
                ==> k.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == k.pt_mp.spec_index(table).view().higher.cr3,
            cpu_tlb_va_range_flushed_kept_or_walked(k, cpu_id, pcid, start_va, len, stride_2m, k.cpu_tlb.spec_index((cpu_id, pcid)), tlb, k.cpu_tlb.structure_cache((cpu_id, pcid)), cache),
        ensures cpu_tlb_va_range_flushed(k, cpu_id, pcid, start_va, len, stride_2m, k.cpu_tlb.spec_index((cpu_id, pcid)), tlb, k.cpu_tlb.structure_cache((cpu_id, pcid)), cache),
    {
        let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
        if cpu.current_pcid == pcid {
            let current_pt = cpu.current_pt->Some_0;
            cpu_array_wf_at(k.cpu_arr, k.dflt_pt.view(), cpu_id); process_cpu_wf_at(k.prc_mp, k.cpu_arr, cpu_id);
            process_pagetable_wf_process_at(k.prc_mp, k.pt_mp, cpu.current_prc->Some_0);
            pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), table); pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), current_pt);
            // Two tables with the same root page are the same table.
            assert(current_pt == table) by {
                reveal(PageTableHigher::wf_l4);
                pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, table, cpu.current_cr3);
                pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, current_pt, cpu.current_cr3);
            };
            cpu_structure_cache_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid);
            pagetable_table_stale_cpus_only_when_wlocked_at(k.pt_mp, table);
            broadcast use spec_va_4k_valid_index_roundtrip;
            reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2); reveal(WholePageTable::wf_l1);
        }
    }

    /// A page of a table whose user roots all fail to resolve and which lists no CPU stale is named by no usable
    /// paging-structure cache: a cached entry is held by the cache's dirty table, so naming `page` it is that table, whose
    /// unresolvable entries the empty table record cannot cover.
    pub proof fn held_table_page_under_unresolvable_path_with_empty_table_record_implies_unreferenced_by_structure_caches(k: KernelK, table: RwLockPageTableRoot, page: PageMapPtr)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).page_closure().contains(page),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).no_user_l4_entry_resolves(),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ensures table_page_unreferenced_by_structure_caches(k.cpu_tlb, k.cpu_arr, k.pcid_needflush, page),
    { broadcast use held_table_page_under_unresolvable_path_with_empty_table_record_implies_unreferenced_by_structure_cache_at; }

    /// Point form of `held_table_page_under_unresolvable_path_with_empty_table_record_implies_unreferenced_by_structure_caches`
    /// at one `(cpu_id, pcid)`.
    broadcast proof fn held_table_page_under_unresolvable_path_with_empty_table_record_implies_unreferenced_by_structure_cache_at(k: KernelK, table: RwLockPageTableRoot, page: PageMapPtr, cpu_id: CpuId,
        pcid: Pcid)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).page_closure().contains(page),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).no_user_l4_entry_resolves(),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ensures
            #![trigger k.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(k.pt_mp, k.pt_lower.view(), table).page_closure().contains(page)]
            index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            && (!k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) ==> {
                let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
                &&& forall|i: L4Index| #![trigger cache.l4_entries.dom().contains(i)] cache.l4_entries.dom().contains(i) ==> cache.l4_entries.spec_index(i) != page
                &&& forall|key: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(key)] cache.l3_entries.dom().contains(key) ==> cache.l3_entries.spec_index(key) != page
                &&& forall|key: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(key)] cache.l2_entries.dom().contains(key) ==> cache.l2_entries.spec_index(key) != page
            },
    {
        let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
        let dirty_ptr = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid).unwrap().pt_ptr;
        let dirty_table = whole_pagetable(k.pt_mp, k.pt_lower.view(), dirty_ptr);
        cpu_structure_cache_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid); cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
        if !cache.is_empty() && k.pt_mp.dom().contains(dirty_ptr) {
            pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), dirty_ptr);
            assert(dirty_table.page_closure().contains(page) ==> dirty_ptr == table) by {
                if dirty_table.page_closure().contains(page) {
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, dirty_ptr, page);
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, table, page);
                }
            };
            reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2);
        }
    }

    /// The L2 page that the non-empty L3 entry `(l4i, l3i)` of `table` links, or with `l1` the L1 page of its non-empty L2 entry `l2i`, is named
    /// by no usable paging-structure cache once the L3 path no longer resolves and the table lists no CPU stale: a cached entry naming
    /// the page is the non-empty L3 entry or an L2 entry under it, whose unresolvable path the empty table record cannot cover.
    pub proof fn held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_caches(k: KernelK, table: RwLockPageTableRoot,
        l4i: L4Index, l3i: L3Index, l2i: L2Index, l1: bool, page: PageMapPtr)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).kernel_l4_end() <= l4i,
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l3(l4i, l3i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_resolve_mapping_l3(l4i, l3i) is None,
            l1 ==> whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l2(l4i, l3i, l2i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
            page == (if l1 { whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l2(l4i, l3i, l2i)->0.addr } else { whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l3(l4i, l3i)->0.addr }),
        ensures table_page_unreferenced_by_structure_caches(k.cpu_tlb, k.cpu_arr, k.pcid_needflush, page),
    {
        broadcast use held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_cache_l2_page_at,
            held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_cache_l1_page_at;
    }

    /// Point form of `held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_caches` for the L2 page, at one `(cpu_id, pcid)`.
    broadcast proof fn held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_cache_l2_page_at(k: KernelK, table: RwLockPageTableRoot,
        l4i: L4Index, l3i: L3Index, cpu_id: CpuId, pcid: Pcid)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).kernel_l4_end() <= l4i,
            pei_valid(l4i),
            pei_valid(l3i),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l3(l4i, l3i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_resolve_mapping_l3(l4i, l3i) is None,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ensures
            #![trigger k.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_resolve_mapping_l3(l4i, l3i)]
            index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            && (!k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) ==> {
                let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
                let page = whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l3(l4i, l3i)->0.addr;
                &&& forall|i: L4Index| #![trigger cache.l4_entries.dom().contains(i)] cache.l4_entries.dom().contains(i) ==> cache.l4_entries.spec_index(i) != page
                &&& forall|key: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(key)] cache.l3_entries.dom().contains(key) ==> cache.l3_entries.spec_index(key) != page
                &&& forall|key: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(key)] cache.l2_entries.dom().contains(key) ==> cache.l2_entries.spec_index(key) != page
            },
    {
        let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
        let dirty_ptr = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid).unwrap().pt_ptr;
        let dirty_table = whole_pagetable(k.pt_mp, k.pt_lower.view(), dirty_ptr);
        let page = whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l3(l4i, l3i)->0.addr;
        cpu_structure_cache_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid); cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
        pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), table);
        reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2); reveal(WholePageTable::table_pages_wf);
        if !cache.is_empty() && k.pt_mp.dom().contains(dirty_ptr) {
            pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), dirty_ptr);
            assert(dirty_table.page_closure().contains(page) ==> dirty_ptr == table) by {
                if dirty_table.page_closure().contains(page) {
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, dirty_ptr, page);
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, table, page);
                }
            };
            broadcast use PageTableHigher::disjoint_l4_l3_implies_nonempty_l3_addr_unique_at;
        }
    }

    /// Point form of `held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_caches` for the L1 page, at one `(cpu_id, pcid)`.
    broadcast proof fn held_table_page_under_unresolvable_l3_entry_with_empty_table_record_implies_unreferenced_by_structure_cache_l1_page_at(k: KernelK, table: RwLockPageTableRoot,
        l4i: L4Index, l3i: L3Index, l2i: L2Index, cpu_id: CpuId, pcid: Pcid)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).kernel_l4_end() <= l4i,
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l3(l4i, l3i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_resolve_mapping_l3(l4i, l3i) is None,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l2(l4i, l3i, l2i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ensures
            #![trigger k.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l2(l4i, l3i, l2i)]
            index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            && (!k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) ==> {
                let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
                let page = whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l2(l4i, l3i, l2i)->0.addr;
                &&& forall|i: L4Index| #![trigger cache.l4_entries.dom().contains(i)] cache.l4_entries.dom().contains(i) ==> cache.l4_entries.spec_index(i) != page
                &&& forall|key: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(key)] cache.l3_entries.dom().contains(key) ==> cache.l3_entries.spec_index(key) != page
                &&& forall|key: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(key)] cache.l2_entries.dom().contains(key) ==> cache.l2_entries.spec_index(key) != page
            },
    {
        let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
        let dirty_ptr = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid).unwrap().pt_ptr;
        let dirty_table = whole_pagetable(k.pt_mp, k.pt_lower.view(), dirty_ptr);
        let page = whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_nonempty_l2(l4i, l3i, l2i)->0.addr;
        cpu_structure_cache_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid); cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
        pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), table);
        reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2); reveal(WholePageTable::table_pages_wf);
        if !cache.is_empty() && k.pt_mp.dom().contains(dirty_ptr) {
            pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), dirty_ptr);
            assert(dirty_table.page_closure().contains(page) ==> dirty_ptr == table) by {
                if dirty_table.page_closure().contains(page) {
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, dirty_ptr, page);
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, table, page);
                }
            };
            reveal(WholePageTable::disjoint_l2);
            broadcast use PageTableHigher::disjoint_l4_l3_implies_nonempty_l3_addr_unique_at;
        }
    }

    /// The L1 page `l1_p` that the L2 entry `(l4i, l3i, l2i)` of `table` hides under a resolving L3 path is named by no usable
    /// paging-structure cache once neither the window nor the table lists a CPU stale: a cached entry naming it is that L2
    /// entry of `table`, which no longer resolves and which no stale record covers.
    pub proof fn hidden_l1_page_without_window_stale_record_implies_unreferenced_by_structure_caches(k: KernelK, table: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index,
        l2i: L2Index, l1_p: PageMapPtr)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).kernel_l4_end() <= l4i,
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_resolve_mapping_l3(l4i, l3i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.l2_entry_hides_l1(whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.l2_entry(whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i).addr == l1_p,
            !whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.window_stale_cpus.dom().contains((whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i)),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ensures table_page_unreferenced_by_structure_caches(k.cpu_tlb, k.cpu_arr, k.pcid_needflush, l1_p),
    { broadcast use hidden_l1_page_without_window_stale_record_implies_unreferenced_by_structure_cache_at; }

    /// Point form of `hidden_l1_page_without_window_stale_record_implies_unreferenced_by_structure_caches` at one
    /// `(cpu_id, pcid)`.
    broadcast proof fn hidden_l1_page_without_window_stale_record_implies_unreferenced_by_structure_cache_at(k: KernelK, table: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index,
        l2i: L2Index, cpu_id: CpuId, pcid: Pcid)
        requires
            k.inv(),
            k.pt_mp.dom().contains(table),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).kernel_l4_end() <= l4i,
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).spec_resolve_mapping_l3(l4i, l3i) is Some,
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.l2_entry_hides_l1(whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i),
            !whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.window_stale_cpus.dom().contains((whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i)),
            whole_pagetable(k.pt_mp, k.pt_lower.view(), table).higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ensures
            #![trigger k.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.l2_entry(whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i)]
            index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            && (!k.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) ==> {
                let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
                let l1_p = whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.l2_entry(whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i).addr;
                &&& forall|i: L4Index| #![trigger cache.l4_entries.dom().contains(i)] cache.l4_entries.dom().contains(i) ==> cache.l4_entries.spec_index(i) != l1_p
                &&& forall|key: (L4Index, L3Index)| #![trigger cache.l3_entries.dom().contains(key)] cache.l3_entries.dom().contains(key) ==> cache.l3_entries.spec_index(key) != l1_p
                &&& forall|key: (L4Index, L3Index, L2Index)| #![trigger cache.l2_entries.dom().contains(key)] cache.l2_entries.dom().contains(key) ==> cache.l2_entries.spec_index(key) != l1_p
            },
    {
        let cache = k.cpu_tlb.structure_cache((cpu_id, pcid));
        let dirty_ptr = k.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid).unwrap().pt_ptr;
        let dirty_table = whole_pagetable(k.pt_mp, k.pt_lower.view(), dirty_ptr);
        let l1_p = whole_pagetable(k.pt_mp, k.pt_lower.view(), table).lower.l2_entry(whole_pagetable(k.pt_mp, k.pt_lower.view(), table).window_l2_page(l4i, l3i), l2i).addr;
        cpu_structure_cache_wf_at(k.cpu_tlb, k.pt_mp, k.pt_lower.view(), k.cpu_arr, k.pcid_needflush, cpu_id, pcid); cpu_dirty_map_wf_nonempty_cache_at(k.prc_mp, k.pt_mp, k.cpu_arr, k.pcid_needflush, k.cpu_tlb, cpu_id, pcid);
        pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), table);
        reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2);
        if !cache.is_empty() && k.pt_mp.dom().contains(dirty_ptr) {
            pagetable_lower_wf_at(k.pt_mp, k.pt_lower.view(), dirty_ptr);
            assert(dirty_table.page_closure().contains(l1_p) ==> dirty_ptr == table) by {
                if dirty_table.page_closure().contains(l1_p) {
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, dirty_ptr, l1_p);
                    pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, table, l1_p);
                }
            };
            reveal(WholePageTable::table_pages_wf); reveal(WholePageTable::disjoint_l2);
        }
    }
}
