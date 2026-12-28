use vstd::prelude::*;
use vstd::simple_pptr::*;

verus! {
use crate::*;

impl PageTable {
    /// Boot only: the kernel's default page table, whose only page is the root the glue hands over.
    pub fn new(pcid: Option<Pcid>, kernel_entries_ghost: Ghost<Seq<PageEntry>>, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<PageMap>>, mem_end_l4_index: usize, proc_ptr: RwLockProcessPtr) -> (ret: Self)
        requires
            pei_valid(mem_end_l4_index),
            page_ptr_valid(page_map_ptr),
            page_map_perm.addr() == page_map_ptr,
            page_map_perm.is_init(),
            page_map_perm.value().wf(),
            kernel_entries_ghost.view().len() == mem_end_l4_index,
            forall|i: usize| #![trigger page_map_perm.value().spec_index(i).is_empty()] #![trigger page_map_perm.value().spec_index(i)] mem_end_l4_index <= i && pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
            forall|i: usize|
                #![trigger kernel_entries_ghost.view().spec_index(i as int)]
                #![trigger page_map_perm.value().spec_index(i)]
                0 <= i < mem_end_l4_index ==> kernel_entries_ghost.view().spec_index(i as int) == page_map_perm.value().spec_index(i),
            pcid is Some,
        ensures
            ret.wf(),
            ret.cr3 == page_map_ptr,
            ret.pcid == pcid,
            ret.kernel_l4_end == mem_end_l4_index,
            ret.kernel_entries =~= kernel_entries_ghost,
            ret.is_empty(),
            ret.page_closure() =~= set![page_map_ptr],
            ret.prc_ptr == proc_ptr,
    {
        let mut ret = Self {
            cr3: page_map_ptr,
            pcid,
            kernel_l4_end: mem_end_l4_index,
            l4_table: Tracked(Map::<PageMapPtr, PointsTo<PageMap>>::tracked_empty()),
            l3_rev_mp: Ghost(Map::<PageMapPtr, (L4Index)>::empty()),
            l3_tables: Tracked(Map::<PageMapPtr, PointsTo<PageMap>>::tracked_empty()),
            l2_rev_mp: Ghost(Map::<PageMapPtr, (L4Index, L3Index)>::empty()),
            l2_tables: Tracked(Map::<PageMapPtr, PointsTo<PageMap>>::tracked_empty()),
            l1_rev_mp: Ghost(Map::<PageMapPtr, (L4Index, L3Index, L2Index)>::empty()),
            l1_tables: Tracked(Map::<PageMapPtr, PointsTo<PageMap>>::tracked_empty()),
            mapping_4k: Ghost(Map::<VAddr, MapEntry>::empty()),
            mapping_2m: Ghost(Map::<VAddr, MapEntry>::empty()),
            mapping_1g: Ghost(Map::<VAddr, MapEntry>::empty()),
            kernel_entries: kernel_entries_ghost,
            prc_ptr: proc_ptr,
        };
        proof {
            ret.l4_table.borrow_mut().tracked_insert(page_map_ptr, page_map_perm);
            Self::new_eof(ret);
        }
        ret
    }

    /// EOF closure of `new`: a table whose only page is the root closes every structural leaf of `wf`.
    proof fn new_eof(ret: Self)
        requires
            pei_valid(ret.kernel_l4_end),
            page_ptr_valid(ret.cr3),
            ret.l4_table.view().dom() == set![ret.cr3],
            ret.l4_table.view().spec_index(ret.cr3).addr() == ret.cr3,
            ret.l4_table.view().spec_index(ret.cr3).is_init(),
            ret.l4_table.view().spec_index(ret.cr3).value().wf(),
            ret.kernel_entries.view().len() == ret.kernel_l4_end,
            forall|i: usize|
                #![trigger ret.l4_entry(i).is_empty()]
                #![trigger ret.l4_entry(i)]
                ret.kernel_l4_end <= i && pei_valid(i) ==> ret.l4_entry(i).is_empty(),
            forall|i: usize|
                #![trigger ret.kernel_entries.view().spec_index(i as int)]
                #![trigger ret.l4_entry(i)]
                0 <= i < ret.kernel_l4_end ==> ret.kernel_entries.view().spec_index(i as int) == ret.l4_entry(i),
            ret.l3_tables.view() == Map::<PageMapPtr, PointsTo<PageMap>>::empty(),
            ret.l2_tables.view() == Map::<PageMapPtr, PointsTo<PageMap>>::empty(),
            ret.l1_tables.view() == Map::<PageMapPtr, PointsTo<PageMap>>::empty(),
            ret.mapping_4k.view() == Map::<VAddr, MapEntry>::empty(),
            ret.mapping_2m.view() == Map::<VAddr, MapEntry>::empty(),
            ret.mapping_1g.view() == Map::<VAddr, MapEntry>::empty(),
        ensures
            ret.wf_l4(),
            ret.wf_l3(),
            ret.wf_l2(),
            ret.wf_l1(),
            ret.disjoint_l4(),
            ret.disjoint_l3(),
            ret.disjoint_l2(),
            ret.wf_mapping_4k(),
            ret.wf_mapping_2m(),
            ret.wf_mapping_1g(),
            ret.user_only(),
            ret.rwx_upper_level_entries(),
            ret.table_pages_wf(),
            ret.tables_reachable_wf(),
            ret.kernel_entries_wf(),
    {
        assert(ret.wf_l4()) by { reveal(PageTable::wf_l4); };
        assert(ret.wf_l3()) by { reveal(PageTable::wf_l3); };
        assert(ret.wf_l2()) by { reveal(PageTable::wf_l2); };
        assert(ret.wf_l1()) by { reveal(PageTable::wf_l1); };
        assert(ret.disjoint_l4()) by { reveal(PageTable::disjoint_l4); };
        assert(ret.disjoint_l3()) by { reveal(PageTable::disjoint_l3); };
        assert(ret.disjoint_l2()) by { reveal(PageTable::disjoint_l2); };
        assert(ret.wf_mapping_4k()) by { reveal(PageTable::wf_mapping_4k); };
        assert(ret.wf_mapping_2m()) by { reveal(PageTable::wf_mapping_2m); };
        assert(ret.wf_mapping_1g()) by { reveal(PageTable::wf_mapping_1g); };
        assert(ret.user_only()) by { reveal(PageTable::user_only); };
        assert(ret.rwx_upper_level_entries()) by { reveal(PageTable::rwx_upper_level_entries); };
        assert(ret.table_pages_wf()) by { reveal(PageTable::table_pages_wf); };
        assert(ret.tables_reachable_wf()) by { reveal(PageTable::tables_reachable_wf); };
        assert(ret.kernel_entries_wf()) by { reveal(PageTable::kernel_entries_wf); };
    }
}
}
