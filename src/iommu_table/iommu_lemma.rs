use vstd::prelude::*;
verus! {
use crate::*;
use super::entry::*;
use super::page_map::*;

impl IommuTable {
    pub broadcast proof fn disjoint_l4_l3_implies_resolve_l3_addr_unique_at(&self, l4i: L4Index, l3i: L3Index, l4j: L4Index, l3j: L3Index)
        requires
            self.wf_l4(),
            self.disjoint_l4(),
            self.disjoint_l3(),
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l4j),
            pei_valid(l3j),
        ensures
            #![trigger self.spec_resolve_mapping_l3(l4i, l3i), self.spec_resolve_mapping_l3(l4j, l3j)]
            (l4i, l3i) != (l4j, l3j) && self.spec_resolve_mapping_l3(l4i, l3i) is Some && self.spec_resolve_mapping_l3(l4j, l3j) is Some ==> self.spec_resolve_mapping_l3(l4i, l3i)->0.addr != self.spec_resolve_mapping_l3(l4j, l3j)->0.addr,
    {
        reveal(IommuTable::wf_l4);
        reveal(IommuTable::disjoint_l4);
        reveal(IommuTable::disjoint_l3);
    }

    pub broadcast proof fn disjoint_l2_implies_resolve_l2_addr_unique_at(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index, l4j: L4Index, l3j: L3Index, l2j: L2Index)
        requires
            self.wf_l4(),
            self.wf_l3(),
            self.disjoint_l4(),
            self.disjoint_l3(),
            self.disjoint_l2(),
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            pei_valid(l4j),
            pei_valid(l3j),
            pei_valid(l2j),
        ensures
            #![trigger self.spec_resolve_mapping_l2(l4i, l3i, l2i), self.spec_resolve_mapping_l2(l4j, l3j, l2j)]
            (l4i, l3i, l2i) != (l4j, l3j, l2j) && self.spec_resolve_mapping_l2(l4i, l3i, l2i) is Some && self.spec_resolve_mapping_l2(l4j, l3j, l2j) is Some
                ==> self.spec_resolve_mapping_l2(l4i, l3i, l2i)->0.addr != self.spec_resolve_mapping_l2(l4j, l3j, l2j)->0.addr,
    {
        reveal(IommuTable::wf_l4);
        reveal(IommuTable::wf_l3);
        reveal(IommuTable::disjoint_l4);
        reveal(IommuTable::disjoint_l3);
        reveal(IommuTable::disjoint_l2);
    }

    pub broadcast proof fn disjoint_l2_implies_l2_entry_addr_unique_at(&self, pi: PageMapPtr, l2i: L2Index, pj: PageMapPtr, l2j: L2Index)
        requires
            self.disjoint_l2(),
            self.l2_tables.view().dom().contains(pi),
            self.l2_tables.view().dom().contains(pj),
            pei_valid(l2i),
            pei_valid(l2j),
        ensures
            #![trigger self.disjoint_l2(), self.l2_tables.view().spec_index(pi).value().spec_index(l2i).addr, self.l2_tables.view().spec_index(pj).value().spec_index(l2j).addr]
            (pi, l2i) != (pj, l2j) && self.l2_tables.view().spec_index(pi).value().spec_index(l2i).perm.present
                && self.l2_tables.view().spec_index(pj).value().spec_index(l2j).perm.present && !self.l2_tables.view().spec_index(pi).value().spec_index(l2i).perm.ps && !self.l2_tables.view().spec_index(pj).value().spec_index(l2j).perm.ps
                    ==> self.l2_tables.view().spec_index(pi).value().spec_index(l2i).addr != self.l2_tables.view().spec_index(pj).value().spec_index(l2j).addr,
    {
        reveal(IommuTable::disjoint_l2);
    }

    pub broadcast proof fn wf_l2_implies_resolve_l2_target_in_l1_rev_map_at(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index)
        requires
            self.wf_l4(),
            self.wf_l3(),
            self.wf_l2(),
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
        ensures
            #![trigger self.spec_resolve_mapping_l2(l4i, l3i, l2i)]
            self.spec_resolve_mapping_l2(l4i, l3i, l2i) is Some ==> self.l1_tables.view().dom().contains(self.spec_resolve_mapping_l2(l4i, l3i, l2i)->0.addr),
    {
        reveal(IommuTable::wf_l4);
        reveal(IommuTable::wf_l3);
        reveal(IommuTable::wf_l2);
    }

    pub proof fn resolve_l2_unchanged(&self, other: &Self)
        requires
            self.cr3 == other.cr3,
            self.l4_table.view() == other.l4_table.view(),
            self.l3_tables.view() == other.l3_tables.view(),
            self.l2_tables.view() == other.l2_tables.view(),
        ensures
            forall|l4i: L4Index|
                #![trigger pei_valid(l4i)]
                pei_valid(l4i) ==> forall|l3i: L3Index|
                    #![trigger pei_valid(l3i)]
                    pei_valid(l3i) ==> forall|l2i: L2Index| #![trigger self.spec_resolve_mapping_l2(l4i, l3i, l2i)] pei_valid(l2i) ==> self.spec_resolve_mapping_l2(l4i, l3i, l2i) == other.spec_resolve_mapping_l2(l4i, l3i, l2i),
    {
    }

    /// `disjoint_l4` reads only the root pointer and the L4 map.
    pub proof fn cr3_and_l4_table_unchanged_implies_disjoint_l4_preserved(pre: Self, post: Self)
        requires
            pre.disjoint_l4(),
            post.cr3 == pre.cr3,
            post.l4_table == pre.l4_table,
        ensures post.disjoint_l4(),
    { reveal(IommuTable::disjoint_l4); }

    /// `disjoint_l2` reads only the L2 maps.
    pub proof fn l2_tables_unchanged_implies_disjoint_l2_preserved(pre: Self, post: Self)
        requires
            pre.disjoint_l2(),
            post.l2_tables == pre.l2_tables,
        ensures post.disjoint_l2(),
    { reveal(IommuTable::disjoint_l2); }

    /// `wf_l4` reads only the root pointer, the L4 map, and the L3 maps.
    pub proof fn cr3_l4_and_l3_tables_unchanged_implies_wf_l4_preserved(pre: Self, post: Self)
        requires
            pre.wf_l4(),
            post.cr3 == pre.cr3,
            post.l4_table == pre.l4_table,
            post.l3_tables == pre.l3_tables,
        ensures post.wf_l4(),
    { reveal(IommuTable::wf_l4); }

    /// `disjoint_l3` reads only the L3 maps.
    pub proof fn l3_tables_unchanged_implies_disjoint_l3_preserved(pre: Self, post: Self)
        requires
            pre.disjoint_l3(),
            post.l3_tables == pre.l3_tables,
        ensures post.disjoint_l3(),
    { reveal(IommuTable::disjoint_l3); }

    /// `wf_l3` reads only the L3 and L2 maps.
    pub proof fn l3_and_l2_tables_unchanged_implies_wf_l3_preserved(pre: Self, post: Self)
        requires
            pre.wf_l3(),
            post.l3_tables == pre.l3_tables,
            post.l2_tables == pre.l2_tables,
        ensures post.wf_l3(),
    { reveal(IommuTable::wf_l3); }

    /// `wf_l1` reads only the L1 maps.
    pub proof fn l1_tables_unchanged_implies_wf_l1_preserved(pre: Self, post: Self)
        requires
            pre.wf_l1(),
            post.l1_tables == pre.l1_tables,
        ensures post.wf_l1(),
    { reveal(IommuTable::wf_l1); }

    /// `rwx_upper_level_entries` reads only the root pointer and the L4, L3, and L2 maps.
    pub proof fn upper_tables_unchanged_implies_rwx_upper_level_entries_preserved(pre: Self, post: Self)
        requires
            pre.rwx_upper_level_entries(),
            post.cr3 == pre.cr3,
            post.l4_table == pre.l4_table,
            post.l3_tables == pre.l3_tables,
            post.l2_tables == pre.l2_tables,
        ensures post.rwx_upper_level_entries(),
    { reveal(IommuTable::rwx_upper_level_entries); }

    /// `wf_l2` reads only the L2 and L1 maps.
    pub proof fn l2_and_l1_tables_unchanged_implies_wf_l2_preserved(pre: Self, post: Self)
        requires
            pre.wf_l2(),
            post.l2_tables == pre.l2_tables,
            post.l1_tables == pre.l1_tables,
        ensures post.wf_l2(),
    { reveal(IommuTable::wf_l2); }
}
} // verus!
