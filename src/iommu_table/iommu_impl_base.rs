// Module group: `iommu_impl_base`, `iommu_impl_remove_base`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::entry::*;
use super::page_map::*;
use vstd::simple_pptr::*;

// ---- iommu_impl_base.rs ----
verus! {

// exec
impl IommuTable {
    pub fn get_entry_l4(&self, target_l4i: L4Index) -> (ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
        ensures
            self.spec_resolve_mapping_l4(target_l4i) == ret,
            forall|l3i: L3Index, l2i: L2Index, l1i: L1Index|
                #![trigger spec_index2va((target_l4i, l3i, l2i, l1i))]
                #![trigger self.spec_resolve_mapping_4k_l1(target_l4i, l3i, l2i, l1i)]
                pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && ret is None
                    ==> self.spec_resolve_mapping_4k_l1(target_l4i, l3i, l2i, l1i) is None && self.mapping_4k().dom().contains(spec_index2va((target_l4i, l3i, l2i, l1i))) == false,
    {
        proof {
            self.wf_l4_at(target_l4i);
        }
        let tracked l4_perm = self.l4_table.borrow().tracked_borrow(self.cr3);
        let l4_tbl: &IommuPageMap = PPtr::<IommuPageMap>::from_usize(self.cr3).borrow(Tracked(l4_perm));
        let l4_entry = l4_tbl.get(target_l4i);
        let ret = if l4_entry.perm.present {
            Some(l4_entry)
        } else {
            None
        };
        proof { self.get_entry_l4_eof_implies_result_contract(target_l4i, ret); }
        ret
    }

    pub fn get_entry_l3(&self, target_l4i: L4Index, target_l3i: L3Index, l4_entry: &PageEntry) -> (ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            self.spec_resolve_mapping_l4(target_l4i) =~= Some(*l4_entry),
        ensures
            self.spec_resolve_mapping_l3(target_l4i, target_l3i) =~= ret,
            forall|l2i: L2Index, l1i: L1Index|
                #![trigger spec_index2va((target_l4i, target_l3i, l2i, l1i))]
                #![trigger self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, l2i, l1i)]
                pei_valid(l2i) && pei_valid(l1i) && ret is None ==> self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, l2i, l1i) is None && self.mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, l2i, l1i))) == false,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
        }
        let tracked l3_perm = self.l3_tables.borrow().tracked_borrow(l4_entry.addr);
        let l3_tbl: &IommuPageMap = PPtr::<IommuPageMap>::from_usize(l4_entry.addr).borrow(Tracked(l3_perm));
        let l3_entry = l3_tbl.get(target_l3i);
        let ret = if l3_entry.perm.present && !l3_entry.perm.ps {
            Some(l3_entry)
        } else {
            None
        };
        proof { self.get_entry_l3_eof_implies_result_contract(target_l4i, target_l3i, l4_entry, ret); }
        ret
    }

    pub fn get_entry_l2(&self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, l3_entry: &PageEntry) -> (ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            self.spec_resolve_mapping_l3(target_l4i, target_l3i) =~= Some(*l3_entry),
        ensures
            self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) =~= ret,
            forall|l1i: L1Index|
                #![trigger spec_index2va((target_l4i, target_l3i, target_l2i, l1i))]
                #![trigger self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, l1i)]
                pei_valid(l1i) && ret is None ==> self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, l1i) is None && self.mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, l1i))) == false,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
        }
        let tracked l2_perm = self.l2_tables.borrow().tracked_borrow(l3_entry.addr);
        let l2_tbl: &IommuPageMap = PPtr::<IommuPageMap>::from_usize(l3_entry.addr).borrow(Tracked(l2_perm));
        let l2_entry = l2_tbl.get(target_l2i);
        let ret = if l2_entry.perm.present && !l2_entry.perm.ps {
            Some(l2_entry)
        } else {
            None
        };
        proof { self.get_entry_l2_eof_implies_result_contract(target_l4i, target_l3i, target_l2i, l3_entry, ret); }
        ret
    }

    pub fn get_entry_l1(&self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, l2_entry: &PageEntry) -> (ret: Option<PageEntry>)
        requires
            self.wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) =~= Some(*l2_entry),
        ensures
            self.spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) =~= ret,
            self.mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))) =~= ret is Some,
            ret is Some ==> ret->0.addr == self.mapping_4k()[spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))].addr,
            ret is Some ==> ret->0.perm.present == self.mapping_4k()[spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))].present,
            ret is Some ==> ret->0.perm.execute_disable == self.mapping_4k()[spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))].execute_disable,
            ret is Some ==> ret->0.perm.is_io == self.mapping_4k()[spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))].is_io,
            ret is Some && ret->0.perm.present
                ==> self.mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)))
                && self.mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))) == page_entry_to_map_entry(&ret.unwrap(), Ghost(self.mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).owning_ctn.view())),
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
            self.wf_l1_at(self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr, target_l1i);
        }
        proof { self.wf_mapping_4k_at(target_l4i, target_l3i, target_l2i, target_l1i); }

        let tracked l1_perm = self.l1_tables.borrow().tracked_borrow(l2_entry.addr);
        let l1_tbl: &IommuPageMap = PPtr::<IommuPageMap>::from_usize(l2_entry.addr).borrow(Tracked(l1_perm));
        let l1_entry = l1_tbl.get(target_l1i);
        if l1_entry.perm.kernel_present {
            Some(l1_entry)
        } else {
            None
        }
    }

    pub fn create_entry_l4(&mut self, target_l4i: L4Index, target_l3i: L3Index, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            old(self).spec_resolve_mapping_l4(target_l4i) is None,
            page_ptr_valid(page_map_ptr),
            old(self).page_closure().contains(page_map_ptr) == false,
            page_map_perm.addr() == page_map_ptr,
            page_map_perm.is_init(),
            page_map_perm.value().iommu_wf(),
            forall|i: usize| #![trigger page_map_perm.value().spec_index(i)] pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            forall|i: L4Index| #![trigger final(self).spec_resolve_mapping_l4(i)] pei_valid(i) && old(self).spec_resolve_mapping_l4(i) is Some ==> final(self).spec_resolve_mapping_l4(i) == old(self).spec_resolve_mapping_l4(i),
            forall|i: L4Index, j: L3Index| #![trigger final(self).spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old(self).spec_resolve_mapping_l3(i, j) is Some
                ==> final(self).spec_resolve_mapping_l3(i, j) == old(self).spec_resolve_mapping_l3(i, j),
            forall|i: L4Index, j: L3Index, k: L2Index| #![trigger final(self).spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
                && old(self).spec_resolve_mapping_l2(i, j, k) is Some ==> final(self).spec_resolve_mapping_l2(i, j, k) == old(self).spec_resolve_mapping_l2(i, j, k),
            final(self).did == old(self).did,
            final(self).cr3 == old(self).cr3,
            final(self).prc_ptr == old(self).prc_ptr,
            final(self).page_closure() =~= old(self).page_closure().insert(page_map_ptr),
            final(self).mapping_4k() =~= old(self).mapping_4k(),
            final(self).spec_resolve_mapping_l4(target_l4i) is Some,
            final(self).spec_resolve_mapping_l4(target_l4i)->0.addr == page_map_ptr,
            final(self).spec_resolve_mapping_l3(target_l4i, target_l3i) is None,
    {
        proof {
            self.wf_l4_at(target_l4i);
        }
        assert(mem_valid(page_map_ptr)) by { page_ptr_valid_implies_mem_valid(page_map_ptr); };
        iommu_page_map_set_published_in_map(self.cr3, Tracked(self.l4_table.borrow_mut()), target_l4i,
            PageEntry { addr: page_map_ptr, perm: PageEntryPerm { is_io: false, present: true, ps: false, write: true, execute_disable: false, user: false, kernel_present: false } },
            Tracked(&mut *lctx));
        proof { self.l3_tables.borrow_mut().tracked_insert(page_map_ptr, page_map_perm); self.l3_rev_mp = Ghost(self.l3_rev_mp.view().insert(page_map_ptr, target_l4i)); }
        proof {
            assert(Self::create_entry_l4_eof_transition_framing(*old(self), *self, target_l4i, page_map_ptr)) by { reveal(IommuTable::create_entry_l4_eof_transition_framing); };
            Self::create_entry_l4_eof(*old(self), *self, target_l4i, page_map_ptr);
        }
    }

    pub fn create_entry_l3(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l3_p: PageMapPtr, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            old(self).spec_resolve_mapping_l4(target_l4i) is Some,
            old(self).spec_resolve_mapping_l4(target_l4i)->0.addr == target_l3_p,
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i) is None,
            page_ptr_valid(page_map_ptr),
            old(self).page_closure().contains(page_map_ptr) == false,
            page_map_perm.addr() == page_map_ptr,
            page_map_perm.is_init(),
            page_map_perm.value().iommu_wf(),
            forall|i: usize|
                #![trigger page_map_perm.value().spec_index(i).is_empty()]
                #![trigger page_map_perm.value().spec_index(i).perm.present]
                #![trigger page_map_perm.value().spec_index(i).perm.ps]
                #![trigger page_map_perm.value().spec_index(i).perm.kernel_present]
                pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            forall|i: L4Index| #![trigger final(self).spec_resolve_mapping_l4(i)] pei_valid(i) && old(self).spec_resolve_mapping_l4(i) is Some ==> final(self).spec_resolve_mapping_l4(i) == old(self).spec_resolve_mapping_l4(i),
            forall|i: L4Index, j: L3Index| #![trigger final(self).spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old(self).spec_resolve_mapping_l3(i, j) is Some
                ==> final(self).spec_resolve_mapping_l3(i, j) == old(self).spec_resolve_mapping_l3(i, j),
            forall|i: L4Index, j: L3Index, k: L2Index| #![trigger final(self).spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
                && old(self).spec_resolve_mapping_l2(i, j, k) is Some ==> final(self).spec_resolve_mapping_l2(i, j, k) == old(self).spec_resolve_mapping_l2(i, j, k),
            final(self).did == old(self).did,
            final(self).cr3 == old(self).cr3,
            final(self).prc_ptr == old(self).prc_ptr,
            final(self).page_closure() =~= old(self).page_closure().insert(page_map_ptr),
            final(self).mapping_4k() =~= old(self).mapping_4k(),
            final(self).spec_resolve_mapping_l4(target_l4i) == old(self).spec_resolve_mapping_l4(target_l4i),
            final(self).spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
            final(self).spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr == page_map_ptr,
            final(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is None,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
        }

        assert(mem_valid(page_map_ptr)) by { page_ptr_valid_implies_mem_valid(page_map_ptr); };
        iommu_page_map_set_published_in_map(target_l3_p, Tracked(self.l3_tables.borrow_mut()), target_l3i,
            PageEntry { addr: page_map_ptr, perm: PageEntryPerm { is_io: false, present: true, ps: false, write: true, execute_disable: false, user: false, kernel_present: true } },
            Tracked(&mut *lctx));
        proof { self.l2_tables.borrow_mut().tracked_insert(page_map_ptr, page_map_perm); self.l2_rev_mp = Ghost(self.l2_rev_mp.view().insert(page_map_ptr, (target_l4i, target_l3i))); }
        proof {
            assert(Self::create_entry_l3_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l3_p, page_map_ptr)) by { reveal(IommuTable::create_entry_l3_eof_transition_framing); };
            Self::create_entry_l3_eof(*old(self), *self, target_l4i, target_l3i, target_l3_p, page_map_ptr);
        }
    }

    pub fn create_entry_l2(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l2_p: PageMapPtr, page_map_ptr: PageMapPtr, Tracked(page_map_perm): Tracked<PointsTo<IommuPageMap>>, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr == target_l2_p,
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is None,
            page_ptr_valid(page_map_ptr),
            old(self).page_closure().contains(page_map_ptr) == false,
            page_map_perm.addr() == page_map_ptr,
            page_map_perm.is_init(),
            page_map_perm.value().iommu_wf(),
            forall|i: usize|
                #![trigger page_map_perm.value().spec_index(i).is_empty()]
                #![trigger page_map_perm.value().spec_index(i).perm.present]
                #![trigger page_map_perm.value().spec_index(i).perm.ps]
                #![trigger page_map_perm.value().spec_index(i).perm.kernel_present]
                pei_valid(i) ==> page_map_perm.value().spec_index(i).is_empty(),
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            forall|i: L4Index| #![trigger final(self).spec_resolve_mapping_l4(i)] pei_valid(i) && old(self).spec_resolve_mapping_l4(i) is Some ==> final(self).spec_resolve_mapping_l4(i) == old(self).spec_resolve_mapping_l4(i),
            forall|i: L4Index, j: L3Index| #![trigger final(self).spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old(self).spec_resolve_mapping_l3(i, j) is Some
                ==> final(self).spec_resolve_mapping_l3(i, j) == old(self).spec_resolve_mapping_l3(i, j),
            forall|i: L4Index, j: L3Index, k: L2Index| #![trigger final(self).spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
                && old(self).spec_resolve_mapping_l2(i, j, k) is Some ==> final(self).spec_resolve_mapping_l2(i, j, k) == old(self).spec_resolve_mapping_l2(i, j, k),
            final(self).did == old(self).did,
            final(self).cr3 == old(self).cr3,
            final(self).prc_ptr == old(self).prc_ptr,
            final(self).page_closure() =~= old(self).page_closure().insert(page_map_ptr),
            final(self).mapping_4k() =~= old(self).mapping_4k(),
            final(self).spec_resolve_mapping_l4(target_l4i) == old(self).spec_resolve_mapping_l4(target_l4i),
            final(self).spec_resolve_mapping_l3(target_l4i, target_l3i) == old(self).spec_resolve_mapping_l3(target_l4i, target_l3i),
            final(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            final(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == page_map_ptr,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
        }

        assert(mem_valid(page_map_ptr)) by { page_ptr_valid_implies_mem_valid(page_map_ptr); };
        iommu_page_map_set_published_in_map(target_l2_p, Tracked(self.l2_tables.borrow_mut()), target_l2i,
            PageEntry { addr: page_map_ptr, perm: PageEntryPerm { is_io: false, present: true, ps: false, write: true, execute_disable: false, user: false, kernel_present: true } },
            Tracked(&mut *lctx));
        proof { self.l1_tables.borrow_mut().tracked_insert(page_map_ptr, page_map_perm); self.l1_rev_mp = Ghost(self.l1_rev_mp.view().insert(page_map_ptr, (target_l4i, target_l3i, target_l2i))); }
        proof {
            assert(Self::create_entry_l2_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l2_p, page_map_ptr)) by { reveal(IommuTable::create_entry_l2_eof_transition_framing); };
            Self::create_entry_l2_eof(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l2_p, page_map_ptr);
        }
    }

    pub fn map_4k_page(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, target_l1_p: PageMapPtr, target_entry: &MapEntry, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            iova_4k_valid(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i,))),
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
            old(self).spec_resolve_mapping_4k_l1(target_l4i,target_l3i,target_l2i,target_l1i) is None
                || old(self).mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))) == false,
            page_ptr_valid(target_entry.addr),
            !target_entry.is_io,
            target_entry.present,
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            forall|i: L4Index| #![trigger final(self).spec_resolve_mapping_l4(i)] pei_valid(i) && old(self).spec_resolve_mapping_l4(i) is Some ==> final(self).spec_resolve_mapping_l4(i) == old(self).spec_resolve_mapping_l4(i),
            forall|i: L4Index, j: L3Index| #![trigger final(self).spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old(self).spec_resolve_mapping_l3(i, j) is Some
                ==> final(self).spec_resolve_mapping_l3(i, j) == old(self).spec_resolve_mapping_l3(i, j),
            forall|i: L4Index, j: L3Index, k: L2Index| #![trigger final(self).spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
                && old(self).spec_resolve_mapping_l2(i, j, k) is Some ==> final(self).spec_resolve_mapping_l2(i, j, k) == old(self).spec_resolve_mapping_l2(i, j, k),
            final(self).page_closure() == old(self).page_closure(),
            final(self).mapping_4k.view() == old(self).mapping_4k.view().insert(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)), *target_entry),
            final(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) == Some(PageEntry { addr: target_entry.addr,
                perm: PageEntryPerm { is_io: target_entry.is_io, present: true, ps: false, write: target_entry.write, execute_disable: target_entry.execute_disable, user: false, kernel_present: true } }),
            final(self).spec_resolve_mapping_l4(target_l4i) == old(self).spec_resolve_mapping_l4(target_l4i),
            final(self).spec_resolve_mapping_l3(target_l4i, target_l3i) == old(self).spec_resolve_mapping_l3(target_l4i, target_l3i),
            forall|l4i: L4Index|
                #![trigger pei_valid(l4i)]
                pei_valid(l4i) ==> forall|l3i: L3Index|
                    #![trigger pei_valid(l3i)]
                    pei_valid(l3i) ==> forall|l2i: L2Index|
                        #![trigger final(self).spec_resolve_mapping_l2(l4i, l3i, l2i)]
                        pei_valid(l2i) ==> final(self).spec_resolve_mapping_l2(l4i, l3i, l2i) == old(self).spec_resolve_mapping_l2(l4i, l3i, l2i),
            final(self).did == old(self).did,
            final(self).cr3 =~= old(self).cr3,
            final(self).prc_ptr =~= old(self).prc_ptr,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
            self.wf_l1_at(self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr, target_l1i);
        }
        assert(mem_valid(target_entry.addr)) by { page_ptr_valid_implies_mem_valid(target_entry.addr); };
        iommu_page_map_set_published_in_map(target_l1_p, Tracked(self.l1_tables.borrow_mut()), target_l1i,
            PageEntry { addr: target_entry.addr, perm: PageEntryPerm { is_io: target_entry.is_io, present: true, ps: false, write: target_entry.write, execute_disable: target_entry.execute_disable, user: false, kernel_present: true } },
            Tracked(&mut *lctx));
        proof { self.mapping_4k = Ghost(self.mapping_4k.view().insert(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)),*target_entry)); }
        proof {
            assert(Self::map_4k_page_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, *target_entry)) by { reveal(IommuTable::map_4k_page_eof_transition_framing); };
            Self::map_4k_page_eof(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p, *target_entry);
        }
    }
}
} // verus!

// ---- iommu_impl_remove_base.rs ----
verus! {

impl IommuTable {
    /// First half of 4K unmap: make future page walks miss while retaining the kernel mapping record that backs any stale TLB entry. A caller must flush those entries before invoking `unmap_4k_page_kernel`.
    pub fn unmap_4k_page_user_view(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, target_l1_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
            old(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) is Some || old(self).mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))) == true,
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            forall|i: L4Index| #![trigger final(self).spec_resolve_mapping_l4(i)] pei_valid(i) && old(self).spec_resolve_mapping_l4(i) is Some ==> final(self).spec_resolve_mapping_l4(i) == old(self).spec_resolve_mapping_l4(i),
            forall|i: L4Index, j: L3Index| #![trigger final(self).spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old(self).spec_resolve_mapping_l3(i, j) is Some
                ==> final(self).spec_resolve_mapping_l3(i, j) == old(self).spec_resolve_mapping_l3(i, j),
            forall|i: L4Index, j: L3Index, k: L2Index| #![trigger final(self).spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
                && old(self).spec_resolve_mapping_l2(i, j, k) is Some ==> final(self).spec_resolve_mapping_l2(i, j, k) == old(self).spec_resolve_mapping_l2(i, j, k),
            final(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) is Some,
            !final(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i)->0.perm.present,
            !final(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i)->0.perm.write,
            final(self).cr3 == old(self).cr3,
            final(self).prc_ptr == old(self).prc_ptr,
            final(self).did == old(self).did,
            final(self).page_closure() =~= old(self).page_closure(),
            final(self).mapping_4k() == old(self).mapping_4k().insert(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)),
                MapEntry { is_io: old(self).mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).is_io,
                    addr: old(self).mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).addr,
                    write: old(self).mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).write,
                    execute_disable: old(self).mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).execute_disable, present: false,
                    owning_ctn: old(self).mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).owning_ctn }),
    {
        let va = Ghost(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)));
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
            self.wf_l1_at(self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr, target_l1i);
        }
        proof { self.wf_mapping_4k_at(target_l4i, target_l3i, target_l2i, target_l1i); }
        let tracked l1_perm = self.l1_tables.borrow().tracked_borrow(target_l1_p);
        let l1_tbl: &IommuPageMap = PPtr::<IommuPageMap>::from_usize(target_l1_p).borrow(Tracked(l1_perm));
        let mut l1_entry = l1_tbl.get(target_l1i);
        proof {
            let raw = l1_tbl.ar.view().spec_index(target_l1i as int);
            assert(!l1_entry.perm.is_io) by {
                l1_tbl.wf_at(target_l1i);
                assert(raw & PAGE_ENTRY_IO_MASK as usize == 0) by (bit_vector) requires raw & !IOMMU_WORD_MASK == 0;
            };
        }
        l1_entry.perm.present = false;
        l1_entry.perm.write = false;
        iommu_page_map_set_published_in_map(target_l1_p, Tracked(self.l1_tables.borrow_mut()), target_l1i, l1_entry, Tracked(&mut *lctx));
        proof {
            self.mapping_4k = Ghost(self.mapping_4k.view().insert(va.view(), MapEntry { is_io: old(self).mapping_4k.view().spec_index(va.view()).is_io,
                addr: old(self).mapping_4k.view().spec_index(va.view()).addr, write: old(self).mapping_4k.view().spec_index(va.view()).write,
                execute_disable: old(self).mapping_4k.view().spec_index(va.view()).execute_disable, present: false,
                owning_ctn: old(self).mapping_4k.view().spec_index(va.view()).owning_ctn }));
        }

        proof {
            assert(Self::unmap_4k_page_user_view_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p)) by { reveal(IommuTable::unmap_4k_page_user_view_eof_transition_framing); };
            Self::unmap_4k_page_user_view_eof(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p);
        }
    }

    /// Final half of 4K unmap: remove the kernel mapping only after its user present bit is clear, or from a table no device domain references (`did is None`), which no IOTLB can cache. Kernel-level callers must also show no stale IOTLB entry remains; restoring `iommu_tlb_wf` enforces it.
    pub fn unmap_4k_page_kernel(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l1i: L2Index, target_l1_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            pei_valid(target_l1i),
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr == target_l1_p,
            old(self).mapping_4k().dom().contains(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))),
            old(self).mapping_4k().spec_index(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))).present == false || old(self).did is None,
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            forall|i: L4Index| #![trigger final(self).spec_resolve_mapping_l4(i)] pei_valid(i) && old(self).spec_resolve_mapping_l4(i) is Some ==> final(self).spec_resolve_mapping_l4(i) == old(self).spec_resolve_mapping_l4(i),
            forall|i: L4Index, j: L3Index| #![trigger final(self).spec_resolve_mapping_l3(i, j)] pei_valid(i) && pei_valid(j) && old(self).spec_resolve_mapping_l3(i, j) is Some
                ==> final(self).spec_resolve_mapping_l3(i, j) == old(self).spec_resolve_mapping_l3(i, j),
            forall|i: L4Index, j: L3Index, k: L2Index| #![trigger final(self).spec_resolve_mapping_l2(i, j, k)] pei_valid(i) && pei_valid(j) && pei_valid(k)
                && old(self).spec_resolve_mapping_l2(i, j, k) is Some ==> final(self).spec_resolve_mapping_l2(i, j, k) == old(self).spec_resolve_mapping_l2(i, j, k),
            final(self).cr3 == old(self).cr3,
            final(self).prc_ptr == old(self).prc_ptr,
            final(self).did == old(self).did,
            final(self).page_closure() =~= old(self).page_closure(),
            final(self).mapping_4k.view() == old(self).mapping_4k.view().remove(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i))),
            final(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, target_l1i) is None,
    {
        let va = Ghost(spec_index2va((target_l4i, target_l3i, target_l2i, target_l1i)));
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
            self.wf_l1_at(self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr, target_l1i);
        }
        let empty_entry = PageEntry::empty();
        assert(mem_valid(empty_entry.addr)) by { mem_valid_zero(); };
        iommu_page_map_set_published_in_map(target_l1_p, Tracked(self.l1_tables.borrow_mut()), target_l1i, empty_entry, Tracked(&mut *lctx));
        proof { self.mapping_4k = Ghost(self.mapping_4k.view().remove(va.view())); }

        proof {
            assert(Self::unmap_4k_page_kernel_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p)) by { reveal(IommuTable::unmap_4k_page_kernel_eof_transition_framing); };
            Self::unmap_4k_page_kernel_eof(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l1i, target_l1_p);
        }
    }

    pub fn remove_l2_entry(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l2i: L2Index, target_l2_p: PageMapPtr, target_l1_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: (PageMapPtr, Tracked<PointsTo<IommuPageMap>>))
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            pei_valid(target_l2i),
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr == target_l2_p,
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i) is Some,
            old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i).unwrap().addr == target_l1_p,
            forall|i: L1Index| #![auto] pei_valid(i) ==> old(self).spec_resolve_mapping_4k_l1(target_l4i, target_l3i, target_l2i, i) is None,
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            final(self).page_closure() =~= old(self).page_closure().remove(target_l1_p),
            final(self).mapping_4k() =~= old(self).mapping_4k(),
            final(self).cr3 == old(self).cr3,
            final(self).did == old(self).did,
            final(self).prc_ptr == old(self).prc_ptr,
            ret.0 == target_l1_p,
            ret.1.view().is_init(),
            ret.1.view().addr() == target_l1_p,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, target_l2i);
            self.wf_l1_at(self.spec_resolve_mapping_l2(target_l4i, target_l3i, target_l2i)->0.addr, 0);
        }

        let tracked mut l2_perm = self.l2_tables.borrow_mut().tracked_remove(target_l2_p);
        assert(mem_valid(0)) by { mem_valid_zero(); };
        iommu_page_map_set_published(target_l2_p, Tracked(&mut l2_perm), target_l2i,
            PageEntry { addr: 0, perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: false } },
            Tracked(&mut *lctx));
        proof { self.l2_tables.borrow_mut().tracked_insert(target_l2_p, l2_perm); self.l1_rev_mp = Ghost(self.l1_rev_mp.view().remove(target_l1_p)); }
        let tracked mut l1_perm = self.l1_tables.borrow_mut().tracked_remove(target_l1_p);
        let ret = (target_l1_p, Tracked(l1_perm));
        proof {
            assert(Self::remove_l2_entry_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l2_p, target_l1_p, ret.1.view())) by { reveal(IommuTable::remove_l2_entry_eof_transition_framing); };
            Self::remove_l2_entry_eof_implies_wf(*old(self), *self, target_l4i, target_l3i, target_l2i, target_l2_p, target_l1_p, ret.1.view());
        }
        return ret;
    }

    pub fn remove_l3_entry(&mut self, target_l4i: L4Index, target_l3i: L3Index, target_l3_p: PageMapPtr, target_l2_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: (PageMapPtr, Tracked<PointsTo<IommuPageMap>>))
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            pei_valid(target_l3i),
            old(self).spec_resolve_mapping_l4(target_l4i) is Some,
            old(self).spec_resolve_mapping_l4(target_l4i)->0.addr == target_l3_p,
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i) is Some,
            old(self).spec_resolve_mapping_l3(target_l4i, target_l3i).unwrap().addr == target_l2_p,
            forall|i: L2Index| #![auto] pei_valid(i) ==> old(self).spec_resolve_mapping_l2(target_l4i, target_l3i, i) is None,
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            final(self).page_closure() =~= old(self).page_closure().remove(target_l2_p),
            final(self).mapping_4k() =~= old(self).mapping_4k(),
            final(self).cr3 == old(self).cr3,
            final(self).did == old(self).did,
            final(self).prc_ptr == old(self).prc_ptr,
            ret.0 == target_l2_p,
            ret.1.view().is_init(),
            ret.1.view().addr() == target_l2_p,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, target_l3i);
            self.wf_l2_at(self.spec_resolve_mapping_l3(target_l4i, target_l3i)->0.addr, 0);
        }

        let tracked mut l3_perm = self.l3_tables.borrow_mut().tracked_remove(target_l3_p);
        assert(mem_valid(0)) by { mem_valid_zero(); };
        iommu_page_map_set_published(target_l3_p, Tracked(&mut l3_perm), target_l3i,
            PageEntry { addr: 0, perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: false } },
            Tracked(&mut *lctx));
        proof { self.l3_tables.borrow_mut().tracked_insert(target_l3_p, l3_perm); self.l2_rev_mp = Ghost(self.l2_rev_mp.view().remove(target_l2_p)); }
        let tracked mut l2_perm = self.l2_tables.borrow_mut().tracked_remove(target_l2_p);
        let ret = (target_l2_p, Tracked(l2_perm));
        proof {
            assert(Self::remove_l3_entry_eof_transition_framing(*old(self), *self, target_l4i, target_l3i, target_l3_p, target_l2_p, ret.1.view())) by { reveal(IommuTable::remove_l3_entry_eof_transition_framing); };
            Self::remove_l3_entry_eof_implies_wf(*old(self), *self, target_l4i, target_l3i, target_l3_p, target_l2_p, ret.1.view());
        }
        return ret;
    }

    pub fn remove_l4_entry(&mut self, target_l4i: L4Index, target_l3_p: PageMapPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: (PageMapPtr, Tracked<PointsTo<IommuPageMap>>))
        requires
            old(self).wf(),
            pei_valid(target_l4i),
            old(self).spec_resolve_mapping_l4(target_l4i) is Some,
            old(self).spec_resolve_mapping_l4(target_l4i)->0.addr == target_l3_p,
            forall|i: L3Index| #![auto] pei_valid(i) ==> old(self).spec_resolve_mapping_l3(target_l4i, i) is None,
            old(lctx).lock_phase() is Acquire,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            final(self).wf(),
            final(self).page_closure() =~= old(self).page_closure().remove(target_l3_p),
            final(self).mapping_4k() =~= old(self).mapping_4k(),
            final(self).cr3 == old(self).cr3,
            final(self).did == old(self).did,
            final(self).prc_ptr == old(self).prc_ptr,
            ret.0 == target_l3_p,
            ret.1.view().is_init(),
            ret.1.view().addr() == target_l3_p,
    {
        proof {
            self.wf_l4_at(target_l4i);
            self.wf_l3_at(self.spec_resolve_mapping_l4(target_l4i)->0.addr, 0);
        }

        let tracked mut l4_perm = self.l4_table.borrow_mut().tracked_remove(self.cr3);
        let zero_entry = PageEntry { addr: 0, perm: PageEntryPerm { is_io: false, present: false, ps: false, write: false, execute_disable: false, user: false, kernel_present: false } };
        assert(mem_valid(zero_entry.addr)) by { mem_valid_zero(); };
        iommu_page_map_set_published(self.cr3, Tracked(&mut l4_perm), target_l4i, zero_entry, Tracked(&mut *lctx));
        proof { self.l4_table.borrow_mut().tracked_insert(self.cr3, l4_perm); self.l3_rev_mp = Ghost(self.l3_rev_mp.view().remove(target_l3_p)); }
        let tracked mut l3_perm = self.l3_tables.borrow_mut().tracked_remove(target_l3_p);
        let ret = (target_l3_p, Tracked(l3_perm));
        proof {
            assert(Self::remove_l4_entry_eof_transition_framing(*old(self), *self, target_l4i, target_l3_p)) by { reveal(IommuTable::remove_l4_entry_eof_transition_framing); };
            Self::remove_l4_entry_eof(*old(self), *self, target_l4i, target_l3_p);
        }
        return ret;
    }
}
} // verus!
