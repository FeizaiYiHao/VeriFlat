// Module group: `iommu_structure_scan_eof`, `iommu_read_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::entry::*;
use super::page_map::*;

// ---- iommu_structure_scan_eof.rs ----
verus! {

impl IommuTable {
    /// EOF closure of `next_structure_page` when no user L4 entry is present.
    pub(super) proof fn next_structure_page_eof_empty(&self)
        requires
            self.wf(),
            forall|l4i: L4Index| #![trigger self.spec_resolve_mapping_l4(l4i)] pei_valid(l4i) ==> self.spec_resolve_mapping_l4(l4i) is None,
        ensures self.structure_scan_wf(StructureScan::Empty),
    {
        assert(self.page_closure() =~= set![self.cr3]) by { reveal(IommuTable::wf_l4); reveal(IommuTable::tables_reachable_wf); };
        assert(self.mapping_4k().dom() =~= Set::<VAddr>::empty()) by {
            broadcast use spec_va_4k_valid_index_roundtrip, iova_4k_valid_index_roundtrip;
            reveal(IommuTable::wf_mapping_4k);
        };
    }
}
} // verus!

// ---- iommu_read_eof.rs ----
verus! {
impl IommuTable {
    pub(super) proof fn get_entry_l4_eof_implies_result_contract(&self, target_l4i: L4Index, ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
            ret =~= self.spec_resolve_mapping_l4(target_l4i),
        ensures
            self.spec_resolve_mapping_l4(target_l4i) == ret,
            forall|l3i: L3Index, l2i: L2Index, l1i: L1Index|
                #![trigger spec_index2va((target_l4i, l3i, l2i, l1i))]
                #![trigger self.spec_resolve_mapping_4k_l1(target_l4i, l3i, l2i, l1i)]
                pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && ret is None
                    ==> self.spec_resolve_mapping_4k_l1(target_l4i, l3i, l2i, l1i) is None && self.mapping_4k().dom().contains(spec_index2va((target_l4i, l3i, l2i, l1i))) == false,
    {
        reveal(IommuTable::wf_mapping_4k);
    }

    pub(super) proof fn get_entry_l3_eof_implies_result_contract(&self, target_l4i: L4Index, target_l3i: L3Index, l4_entry: &PageEntry, ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            self.spec_resolve_mapping_l4(target_l4i) =~= Some(*l4_entry),
            ret =~= self.spec_resolve_mapping_l3(target_l4i, target_l3i),
        ensures
            self.spec_resolve_mapping_l3(target_l4i, target_l3i) =~= ret,
            forall|l2i: L2Index, l1i: L1Index|
                #![trigger spec_index2va((target_l4i, target_l3i, l2i, l1i))]
                #![trigger self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, l2i, l1i)]
                pei_valid(l2i) && pei_valid(l1i) && ret is None ==> self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, l2i, l1i) is None && self.mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, l2i, l1i))) == false,
    {
        reveal(IommuTable::wf_mapping_4k);
    }

    pub(super) proof fn get_entry_l2_eof_implies_result_contract(&self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, l3_entry: &PageEntry, ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            self.spec_resolve_mapping_l3(target_l4i, target_l3i) =~= Some(*l3_entry),
            ret =~= self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i),
        ensures
            self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) =~= ret,
            forall|l1i: L1Index|
                #![trigger spec_index2va((target_l4i, target_l3i, target_l2i, l1i))]
                #![trigger self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, l1i)]
                pei_valid(l1i) && ret is None ==> self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, l1i) is None && self.mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, l1i))) == false,
    {
        reveal(IommuTable::wf_mapping_4k);
    }
}
} // verus!
