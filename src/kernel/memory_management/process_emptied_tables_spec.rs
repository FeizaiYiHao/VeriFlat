use vstd::prelude::*;
use crate::*;

verus! {
// Proof dependency (confirmed): process_pagetable_wf where a table page is installed (install_staged_4k_page_table_page_eof_process_tables),
// a PCI entry is updated (update_pci_entry_eof_page_tables) or a process is retired (kill_retire_eof_table_matches).
/// The page table of a process whose tables were emptied or that is a zombie is in the page-table map.
/// The IOMMU table, if any, of a process whose tables were emptied or that is a zombie maps no 4K leaf; no user L4 entry of its
/// page table resolves, its page table holds no user leaf of any size, RAM or IO, and its page table's PCI function array is empty.
/// Its page table's `mapping_4k` is then empty too (`process_emptied_tables_wf_no_4k_leaf_at`), and no mapped page lists its page
/// table (a listed mapping names a user leaf there: `mapped_4k_page_pagetable_wf` and its 2M / 1G twins). `mapping_4k` of an IOMMU
/// table holds hidden leaves too, so the first clause covers them; an IOMMU table maps 4K leaves only.
#[verifier::opaque]
pub open spec fn process_emptied_tables_wf(
    prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, it_mp: IommuTableLockedMap, pg_arr: PageLockedArray,
) -> bool {
    forall|p: RwLockProcessPtr|
        #![trigger prc_mp.spec_index(p)]
        prc_mp.dom().contains(p)
            && (prc_mp.spec_index(p).view().state.view() is TablesEmptied || prc_mp.spec_index(p).view().state.view() is Zombie)
            ==> {
                let process = prc_mp.spec_index(p).view();
                // Its page table is in the page-table map (process_pagetable_wf states it too).
                &&& pt_mp.dom().contains(process.pt_ptr)
                // Its IOMMU table has no 4K leaf.
                &&& process.it_ptr is Some ==> it_mp.spec_index(process.it_ptr->Some_0).view().mapping_4k().dom() =~= Set::<VAddr>::empty()
                // Its page table's PCI function array is empty.
                &&& pt_mp.spec_index(process.pt_ptr).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty()
                // No user L4 entry resolves.
                &&& whole_pagetable(pt_mp, pt_lower, process.pt_ptr).no_user_l4_entry_resolves()
                // Its page table holds no user leaf of any size.
                &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
                    #![trigger whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
                    whole_pagetable(pt_mp, pt_lower, process.pt_ptr).kernel_l4_end() <= l4i
                        && pei_valid(l4i)
                        && pei_valid(l3i)
                        && pei_valid(l2i)
                        && pei_valid(l1i)
                        ==>
                        whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None
                &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index|
                    #![trigger whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_2m_l2(l4i, l3i, l2i)]
                    whole_pagetable(pt_mp, pt_lower, process.pt_ptr).kernel_l4_end() <= l4i
                        && pei_valid(l4i)
                        && pei_valid(l3i)
                        && pei_valid(l2i)
                        ==>
                        whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_2m_l2(l4i, l3i, l2i) is None
                &&& forall|l4i: L4Index, l3i: L3Index|
                    #![trigger whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_1g_l3(l4i, l3i)]
                    whole_pagetable(pt_mp, pt_lower, process.pt_ptr).kernel_l4_end() <= l4i
                        && pei_valid(l4i)
                        && pei_valid(l3i)
                        ==>
                        whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_1g_l3(l4i, l3i) is None
            }
}

pub proof fn process_emptied_tables_wf_at(
    prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, it_mp: IommuTableLockedMap, pg_arr: PageLockedArray,
    prc_ptr: RwLockProcessPtr,
)
    requires
        process_emptied_tables_wf(prc_mp, pt_mp, pt_lower, it_mp, pg_arr),
    ensures
        prc_mp.dom().contains(prc_ptr)
            && (prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied || prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)
            ==> ({
                let process = prc_mp.spec_index(prc_ptr).view();
                &&& process.it_ptr is Some ==> it_mp.spec_index(process.it_ptr.unwrap()).view().mapping_4k().dom() =~= Set::<VAddr>::empty()
                &&& pt_mp.spec_index(process.pt_ptr).view().higher.pci.view().dom() =~= Set::<PciBdf>::empty()
                &&& whole_pagetable(pt_mp, pt_lower, process.pt_ptr).no_user_l4_entry_resolves()
                &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
                    #![trigger whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
                    whole_pagetable(pt_mp, pt_lower, process.pt_ptr).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i)
                        ==> whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None
                &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_2m_l2(l4i, l3i, l2i)]
                    whole_pagetable(pt_mp, pt_lower, process.pt_ptr).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
                        ==> whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_2m_l2(l4i, l3i, l2i) is None
                &&& forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_1g_l3(l4i, l3i)]
                    whole_pagetable(pt_mp, pt_lower, process.pt_ptr).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i)
                        ==> whole_pagetable(pt_mp, pt_lower, process.pt_ptr).spec_nonempty_1g_l3(l4i, l3i) is None
            }),
{ reveal(process_emptied_tables_wf); }

/// The page table of a process whose tables were emptied or that is a zombie has no 4K leaf at `va`: no user L4 entry resolves.
pub broadcast proof fn process_emptied_tables_wf_no_4k_leaf_at(
    prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, it_mp: IommuTableLockedMap, pg_arr: PageLockedArray,
    prc_ptr: RwLockProcessPtr, va: VAddr,
)
    requires
        process_emptied_tables_wf(prc_mp, pt_mp, pt_lower, it_mp, pg_arr),
        pagetable_lower_wf(pt_mp, pt_lower),
        prc_mp.dom().contains(prc_ptr) ==> pt_mp.dom().contains(prc_mp.spec_index(prc_ptr).view().pt_ptr),
        prc_mp.dom().contains(prc_ptr) ==> pt_mp.spec_index(prc_mp.spec_index(prc_ptr).view().pt_ptr).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
    ensures
        #![trigger whole_pagetable(pt_mp, pt_lower, prc_mp.spec_index(prc_ptr).view().pt_ptr).mapping_4k().dom().contains(va), process_emptied_tables_wf(prc_mp, pt_mp, pt_lower, it_mp, pg_arr)]
        prc_mp.dom().contains(prc_ptr)
            && (prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied || prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)
            ==> !whole_pagetable(pt_mp, pt_lower, prc_mp.spec_index(prc_ptr).view().pt_ptr).mapping_4k().dom().contains(va),
{
    let pt = prc_mp.spec_index(prc_ptr).view().pt_ptr;
    if prc_mp.dom().contains(prc_ptr)
        && (prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied || prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)
        && whole_pagetable(pt_mp, pt_lower, pt).mapping_4k().dom().contains(va) {
        let (l4i, l3i, l2i, l1i) = spec_va2index(va);
        process_emptied_tables_wf_at(prc_mp, pt_mp, pt_lower, it_mp, pg_arr, prc_ptr); pagetable_lower_wf_at(pt_mp, pt_lower, pt); spec_va_4k_valid_index_roundtrip(va);
        whole_pagetable(pt_mp, pt_lower, pt).wf_mapping_4k_at(l4i, l3i, l2i, l1i);
    }
}

/// A process whose tables were emptied or that is a zombie has no mapped page that lists its page table in its mappings: a
/// listed mapping names a user leaf of the table (`mapped_4k_page_pagetable_wf` and its 2M / 1G twins), and the table holds no
/// user leaf.
pub proof fn process_emptied_tables_wf_implies_no_page_lists_table(
    prc_mp: ProcessLockedMap, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, it_mp: IommuTableLockedMap, pg_arr: PageLockedArray,
    prc_ptr: RwLockProcessPtr,
)
    requires
        process_emptied_tables_wf(prc_mp, pt_mp, pt_lower, it_mp, pg_arr),
        page_mappings_pagetable_wf(pt_mp, pt_lower, pg_arr),
        pagetable_objects_wf(pt_mp),
        prc_mp.dom().contains(prc_ptr),
        prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied || prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
    ensures
        forall|p_i: PageIndex, va: VAddr|
            #![trigger pg_arr.spec_index(p_i).view().view().mappings().contains((prc_mp.spec_index(prc_ptr).view().pt_ptr, va))]
            index_valid(NUM_PAGES, p_i)
                && pg_arr.spec_index(p_i).view().view().is_mapped()
                ==>
                !pg_arr.spec_index(p_i).view().view().mappings().contains((prc_mp.spec_index(prc_ptr).view().pt_ptr, va)),
{
    process_emptied_tables_wf_at(prc_mp, pt_mp, pt_lower, it_mp, pg_arr, prc_ptr);
    reveal(pagetable_objects_wf); reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf);
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
}

}
