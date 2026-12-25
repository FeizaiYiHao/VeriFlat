use vstd::prelude::*;
use crate::*;
verus! {
/// The BAR table fits its storage, every entry is well formed, BARs whose covering 4K pages share a page belong to the same
/// PCI function, and any two distinct entries are byte-disjoint.
#[verifier::opaque]
pub open spec fn pci_bar_table_wf(pci_bars: Seq<PciBarEntry>) -> bool {
    &&& pci_bars.len() <= PCI_BAR_TABLE_CAPACITY
    &&& forall|i: int|
        #![trigger pci_bars.spec_index(i)]
        0 <= i < pci_bars.len() ==> pci_bars.spec_index(i).wf()
    &&& forall|i: int, j: int, addr: PAddr|
        #![trigger pci_bars.spec_index(i).covering_4k_pages_contain(addr), pci_bars.spec_index(j).covering_4k_pages_contain(addr)]
        0 <= i < pci_bars.len()
            && 0 <= j < pci_bars.len()
            && pci_bars.spec_index(i).covering_4k_pages_contain(addr)
            && pci_bars.spec_index(j).covering_4k_pages_contain(addr)
            ==>
            pci_bars.spec_index(i).bdf == pci_bars.spec_index(j).bdf
    &&& forall|i: int, j: int|
        #![trigger pci_bars.spec_index(i), pci_bars.spec_index(j)]
        0 <= i < pci_bars.len()
            && 0 <= j < pci_bars.len()
            && i != j
            ==>
            pci_bars.spec_index(i).base as int + pci_bars.spec_index(i).size as int <= pci_bars.spec_index(j).base as int
                || pci_bars.spec_index(j).base as int + pci_bars.spec_index(j).size as int <= pci_bars.spec_index(i).base as int
}

/// The index of an entry of `pci_bars` whose covering 4K pages contain the 4K page base `addr`, if any.
pub open spec fn pci_bar_entry_of_page(pci_bars: Seq<PciBarEntry>, addr: PAddr) -> Option<int> {
    let i = choose|i: int| 0 <= i < pci_bars.len() && #[trigger] pci_bars.spec_index(i).covering_4k_pages_contain(addr);
    if 0 <= i < pci_bars.len() && pci_bars.spec_index(i).covering_4k_pages_contain(addr) { Some(i) } else { None }
}

/// The 4K page base `addr` is one of the covering 4K pages of some BAR.
pub open spec fn pci_bar_page(pci_bars: Seq<PciBarEntry>, addr: PAddr) -> bool { pci_bar_entry_of_page(pci_bars, addr) is Some }

/// The PCI function with a BAR whose covering 4K pages contain the 4K page base `addr`, if any.
pub open spec fn pci_bar_function_of_page(pci_bars: Seq<PciBarEntry>, addr: PAddr) -> Option<PciBdf> {
    match pci_bar_entry_of_page(pci_bars, addr) { Some(i) => Some(pci_bars.spec_index(i).bdf), None => None }
}

/// BAR pages are never kernel-managed: a page-array page among the covering 4K pages of some BAR is `Unavailable` (so,
/// by `Page::inv`, it has no mapping references).
#[verifier::opaque]
pub open spec fn pci_bar_pages_unavailable_wf(pci_bars: Seq<PciBarEntry>, pg_arr: PageLockedArray) -> bool {
    forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        #![trigger pci_bar_page(pci_bars, page_index2page_ptr(p_i))]
        index_valid(NUM_PAGES, p_i)
            && pci_bar_page(pci_bars, page_index2page_ptr(p_i))
            ==>
            pg_arr.spec_index(p_i).view().view().state is Unavailable
}

/// The 2M page at `addr` lies in one BAR: it is 2M-aligned and lies wholly in the entry chosen for its first 4K page (BARs are
/// byte-disjoint, so that entry is the BAR that holds the whole 2M page).
pub open spec fn pci_bar_2m_page(pci_bars: Seq<PciBarEntry>, addr: PAddr) -> bool {
    let bar_idx = pci_bar_entry_of_page(pci_bars, addr);
    &&& addr % PAGE_SZ_2M == 0
    &&& bar_idx is Some
    &&& addr as int + PAGE_SZ_2M as int <= pci_bars.spec_index(bar_idx->0).base as int + pci_bars.spec_index(bar_idx->0).size as int
}

/// The 2M page at `addr` lies in one BAR of function `bdf`.
pub open spec fn pci_bar_2m_page_of(pci_bars: Seq<PciBarEntry>, addr: PAddr, bdf: PciBdf) -> bool {
    &&& pci_bar_2m_page(pci_bars, addr)
    &&& pci_bars.spec_index(pci_bar_entry_of_page(pci_bars, addr)->0).bdf == bdf
}

/// Each page table's PCI function array records its present IO leaves. A recorded BAR mapping `(va, size)` of function `bdf` is a
/// 4K or 2M user key of the table whose non-empty leaf, hidden or not, is an IO leaf mapping a page of a BAR of `bdf` (4K) or a 2M page
/// of one BAR of `bdf` (2M); every present IO 4K or 2M user leaf is recorded under the function of its target; every non-empty IO 4K
/// or 2M user leaf, hidden ones included, maps a BAR page or a 2M page of one BAR; and the array holds the function of every
/// non-empty IO 4K or 2M user leaf, hidden ones included, unless the leaf's L3 path no longer resolves and the table lists no cpu
/// stale (a killed or exiting process's table after its flush). The last two give a present leaf's function and its array entry.
// Proof dependency: `pagetable_lower_wf` (L3/L2 links and the mapping maps of the released table, in the `update_pci_entry` closure).
#[verifier::opaque]
pub open spec fn pagetable_pci_mappings_wf(pci_bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap) -> bool {
    &&& forall|pt: RwLockPageTableRoot, bdf: PciBdf, m: PciBarMapping|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().spec_index(bdf).contains(m)]
        pt_mp.dom().contains(pt)
            && whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().dom().contains(bdf)
            && whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().spec_index(bdf).contains(m)
            ==> {
                let table = whole_pagetable(pt_mp, pt_lower, pt);
                &&& !(m.1 is SZ1g)
                &&& m.1 is SZ4k ==> va_4k_valid(m.0) && table.kernel_l4_end() <= spec_v2l4index(m.0)
                    && table.spec_nonempty_4k_l1(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0), spec_v2l1index(m.0)) is Some
                    && table.spec_nonempty_4k_l1(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0), spec_v2l1index(m.0))->0.perm.is_io
                    && pci_bar_function_of_page(pci_bars, table.spec_nonempty_4k_l1(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0), spec_v2l1index(m.0))->0.addr) == Some(bdf)
                &&& m.1 is SZ2m ==> va_2m_valid(m.0) && table.kernel_l4_end() <= spec_v2l4index(m.0)
                    && table.spec_nonempty_2m_l2(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0)) is Some
                    && table.spec_nonempty_2m_l2(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0))->0.perm.is_io
                    && pci_bar_2m_page_of(pci_bars, table.spec_nonempty_2m_l2(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0))->0.addr, bdf)
            }
    &&& forall|pt: RwLockPageTableRoot, va: VAddr|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).mapping_4k().dom().contains(va)]
        {
            let table = whole_pagetable(pt_mp, pt_lower, pt);
            pt_mp.dom().contains(pt)
                && table.mapping_4k().dom().contains(va)
                && table.mapping_4k().spec_index(va).is_io
                ==>
                table.higher.pci.view().spec_index(pci_bar_function_of_page(pci_bars, table.mapping_4k().spec_index(va).addr)->0).contains((va, PageSize::SZ4k))
        }
    &&& forall|pt: RwLockPageTableRoot, va: VAddr|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).mapping_2m().dom().contains(va)]
        {
            let table = whole_pagetable(pt_mp, pt_lower, pt);
            pt_mp.dom().contains(pt)
                && table.mapping_2m().dom().contains(va)
                && table.mapping_2m().spec_index(va).is_io
                ==>
                table.higher.pci.view().spec_index(pci_bar_function_of_page(pci_bars, table.mapping_2m().spec_index(va).addr)->0).contains((va, PageSize::SZ2m))
        }
    &&& forall|pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
        {
            let table = whole_pagetable(pt_mp, pt_lower, pt);
            pt_mp.dom().contains(pt)
                && table.kernel_l4_end() <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                && pei_valid(l2i)
                && pei_valid(l1i)
                && table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some
                && table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
                ==>
                pci_bar_page(pci_bars, table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr)
        }
    &&& forall|pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i)]
        {
            let table = whole_pagetable(pt_mp, pt_lower, pt);
            pt_mp.dom().contains(pt)
                && table.kernel_l4_end() <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                && pei_valid(l2i)
                && table.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some
                && table.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io
                ==>
                pci_bar_2m_page(pci_bars, table.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr)
        }
    &&& forall|pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
        {
            let table = whole_pagetable(pt_mp, pt_lower, pt);
            pt_mp.dom().contains(pt)
                && table.kernel_l4_end() <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                && pei_valid(l2i)
                && pei_valid(l1i)
                && table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some
                && table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
                && (table.spec_resolve_mapping_l3(l4i, l3i) is Some || table.higher.table_stale_cpus.view() != Set::<CpuId>::empty())
                ==>
                table.higher.pci.view().dom().contains(pci_bar_function_of_page(pci_bars, table.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr)->0)
        }
    &&& forall|pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index|
        #![trigger whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i)]
        {
            let table = whole_pagetable(pt_mp, pt_lower, pt);
            pt_mp.dom().contains(pt)
                && table.kernel_l4_end() <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                && pei_valid(l2i)
                && table.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some
                && table.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io
                && (table.spec_resolve_mapping_l3(l4i, l3i) is Some || table.higher.table_stale_cpus.view() != Set::<CpuId>::empty())
                ==>
                table.higher.pci.view().dom().contains(pci_bar_function_of_page(pci_bars, table.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr)->0)
        }
}

/// Entry `i` of the BAR table is well formed.
pub proof fn pci_bar_table_wf_at(bars: Seq<PciBarEntry>, i: int)
    requires pci_bar_table_wf(bars),
    ensures 0 <= i < bars.len() ==> bars[i].wf(),
{ reveal(pci_bar_table_wf); }

/// Entries `i` and `j` of the BAR table and the page `p`: `i` and `j` belong to the same PCI function when the covering 4K pages
/// of both contain `p`, and are byte-disjoint when distinct.
pub proof fn pci_bar_table_wf_pair_at(bars: Seq<PciBarEntry>, i: int, j: int, p: PAddr)
    requires pci_bar_table_wf(bars),
    ensures
        0 <= i < bars.len() && 0 <= j < bars.len() && bars[i].covering_4k_pages_contain(p) && bars[j].covering_4k_pages_contain(p) ==> bars[i].bdf == bars[j].bdf,
        0 <= i < bars.len() && 0 <= j < bars.len() && i != j
            ==> bars[i].base as int + bars[i].size as int <= bars[j].base as int || bars[j].base as int + bars[j].size as int <= bars[i].base as int,
{ reveal(pci_bar_table_wf); }

/// Page `i` among the covering 4K pages of some BAR is `Unavailable`.
pub proof fn pci_bar_pages_unavailable_wf_at(bars: Seq<PciBarEntry>, pg_arr: PageLockedArray, i: PageIndex)
    requires
        pci_bar_pages_unavailable_wf(bars, pg_arr),
        index_valid(NUM_PAGES, i),
    ensures pci_bar_page(bars, page_index2page_ptr(i)) ==> pg_arr.spec_index(i).view().view().state is Unavailable,
{ reveal(pci_bar_pages_unavailable_wf); }

/// The recorded BAR mapping `m` of function `f` in page table `pt` is a non-empty IO leaf of `pt` at `m`'s key mapping a page (4K) or
/// a 2M page (2M) of a BAR of `f`.
pub proof fn pagetable_pci_mappings_wf_mapping_at(bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, f: PciBdf, m: PciBarMapping)
    requires pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().dom().contains(f) && whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view()[f].contains(m) ==> {
            let c = whole_pagetable(pt_mp, pt_lower, pt);
            &&& !(m.1 is SZ1g)
            &&& m.1 is SZ4k ==> va_4k_valid(m.0) && c.kernel_l4_end() <= spec_v2l4index(m.0)
                && c.spec_nonempty_4k_l1(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0), spec_v2l1index(m.0)) is Some
                && c.spec_nonempty_4k_l1(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0), spec_v2l1index(m.0))->0.perm.is_io
                && pci_bar_function_of_page(bars, c.spec_nonempty_4k_l1(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0), spec_v2l1index(m.0))->0.addr) == Some(f)
            &&& m.1 is SZ2m ==> va_2m_valid(m.0) && c.kernel_l4_end() <= spec_v2l4index(m.0)
                && c.spec_nonempty_2m_l2(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0)) is Some
                && c.spec_nonempty_2m_l2(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0))->0.perm.is_io
                && pci_bar_2m_page_of(bars, c.spec_nonempty_2m_l2(spec_v2l4index(m.0), spec_v2l3index(m.0), spec_v2l2index(m.0))->0.addr, f)
        },
{ reveal(pagetable_pci_mappings_wf); }

/// The present IO 4K leaf `va` of page table `pt` maps a BAR page and is recorded under that page's function, which the array holds.
// Joins `pagetable_lower_wf` at `pt`: the function and its array entry come from the non-empty-leaf clauses through the leaf's walk.
pub proof fn pagetable_pci_mappings_wf_present_4k_at(bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, va: VAddr)
    requires
        pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
        pagetable_lower_wf(pt_mp, pt_lower),
        pt_mp.dom().contains(pt) ==> pt_mp.spec_index(pt).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).mapping_4k().dom().contains(va) && whole_pagetable(pt_mp, pt_lower, pt).mapping_4k()[va].is_io ==> {
            let f = pci_bar_function_of_page(bars, whole_pagetable(pt_mp, pt_lower, pt).mapping_4k()[va].addr);
            &&& f is Some
            &&& whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().dom().contains(f->0)
            &&& whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view()[f->0].contains((va, PageSize::SZ4k))
        },
{
    reveal(pagetable_pci_mappings_wf);
    if pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).mapping_4k().dom().contains(va) {
        let c = whole_pagetable(pt_mp, pt_lower, pt);
        let (l4i, l3i, l2i, l1i) = spec_va2index(va);
        pagetable_lower_wf_at(pt_mp, pt_lower, pt); spec_va_4k_valid_index_roundtrip(va); c.wf_mapping_4k_at(l4i, l3i, l2i, l1i);
        c.spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq(l4i, l3i, l2i, l1i);
    }
}

/// The present IO 2M leaf `va` of page table `pt` maps a 2M BAR page and is recorded under that page's function, which the array
/// holds.
// Joins `pagetable_lower_wf` at `pt`: the function and its array entry come from the non-empty-leaf clauses through the leaf's walk.
pub proof fn pagetable_pci_mappings_wf_present_2m_at(bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, va: VAddr)
    requires
        pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
        pagetable_lower_wf(pt_mp, pt_lower),
        pt_mp.dom().contains(pt) ==> pt_mp.spec_index(pt).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).mapping_2m().dom().contains(va) && whole_pagetable(pt_mp, pt_lower, pt).mapping_2m()[va].is_io ==> {
            let f = pci_bar_function_of_page(bars, whole_pagetable(pt_mp, pt_lower, pt).mapping_2m()[va].addr);
            &&& f is Some
            &&& whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().dom().contains(f->0)
            &&& whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view()[f->0].contains((va, PageSize::SZ2m))
        },
{
    reveal(pagetable_pci_mappings_wf);
    if pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).mapping_2m().dom().contains(va) {
        let c = whole_pagetable(pt_mp, pt_lower, pt);
        pagetable_lower_wf_at(pt_mp, pt_lower, pt); spec_va_2m_valid_index_roundtrip(va); c.wf_mapping_2m_at(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
        c.spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
    }
}

/// The non-empty IO 4K leaf `(l4i, l3i, l2i, l1i)` of page table `pt`, hidden or not, maps a BAR page.
pub proof fn pagetable_pci_mappings_wf_nonempty_4k_at(
    bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index,
)
    requires pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i)
            && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
            ==> pci_bar_page(bars, whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr),
{ reveal(pagetable_pci_mappings_wf); }

/// The non-empty IO 2M leaf `(l4i, l3i, l2i)` of page table `pt`, hidden or not, maps a 2M page of one BAR.
pub proof fn pagetable_pci_mappings_wf_nonempty_2m_at(
    bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index,
)
    requires pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
            && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i) is Some && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io
            ==> pci_bar_2m_page(bars, whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr),
{ reveal(pagetable_pci_mappings_wf); }

/// The non-empty IO 4K leaf `(l4i, l3i, l2i, l1i)` of page table `pt`, hidden or not, whose L3 path resolves or whose table lists a
/// cpu stale, maps a page of a function that the table's PCI function array holds.
pub proof fn pagetable_pci_mappings_wf_nonempty_4k_function_at(
    bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index,
)
    requires pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i)
            && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
            && (whole_pagetable(pt_mp, pt_lower, pt).spec_resolve_mapping_l3(l4i, l3i) is Some || whole_pagetable(pt_mp, pt_lower, pt).higher.table_stale_cpus.view() != Set::<CpuId>::empty())
            ==> whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().dom().contains(pci_bar_function_of_page(bars, whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr)->0),
{ reveal(pagetable_pci_mappings_wf); }

/// The non-empty IO 2M leaf `(l4i, l3i, l2i)` of page table `pt`, hidden or not, whose L3 path resolves or whose table lists a cpu
/// stale, maps a page of a function that the table's PCI function array holds.
pub proof fn pagetable_pci_mappings_wf_nonempty_2m_function_at(
    bars: Seq<PciBarEntry>, pt_mp: PageTableLockedMap, pt_lower: PageTableLowerMap, pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index,
)
    requires pagetable_pci_mappings_wf(bars, pt_mp, pt_lower),
    ensures
        pt_mp.dom().contains(pt) && whole_pagetable(pt_mp, pt_lower, pt).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
            && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i) is Some && whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io
            && (whole_pagetable(pt_mp, pt_lower, pt).spec_resolve_mapping_l3(l4i, l3i) is Some || whole_pagetable(pt_mp, pt_lower, pt).higher.table_stale_cpus.view() != Set::<CpuId>::empty())
            ==> whole_pagetable(pt_mp, pt_lower, pt).higher.pci.view().dom().contains(pci_bar_function_of_page(bars, whole_pagetable(pt_mp, pt_lower, pt).spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr)->0),
{ reveal(pagetable_pci_mappings_wf); }
}
