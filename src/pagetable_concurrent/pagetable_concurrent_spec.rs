use vstd::prelude::*;
verus! {
use crate::*;
use vstd::simple_pptr::*;
use super::l2_page_map::*;

/// Big-lock payload of a split page table: L4/L3 directories, 1G leaves and bookkeeping.
///
/// `LockInvTrait::inv` is the L4/L3/1G half of the table invariant, so the holder of the big lock in either mode
/// gets it from the lock. The cross-half and lower-half clauses live in `WholePageTable::wf`.
///
/// `l3_rev_mp` gives, for each L3 page, the user L4 entry that holds it; `l2_rev_mp` gives, for each L2 page, the
/// path of the L3 entry that holds it; `kernel_entries` are the root's kernel L4 entries `[0, kernel_l4_end)`.
///
/// A directory entry with the kernel_present bit set and the present bit clear is hidden: page walks and every
/// `spec_resolve_mapping_*` stop there, while the table still holds the page below it (`spec_nonempty_*`).
/// `table_stale_cpus` lists the CPUs that may still cache paging-structure entries of the hidden user half; a
/// kernel-level invariant governs it.
pub struct PageTableHigher {
    pub cr3: PageTableRoot,
    pub pcid: Option<Pcid>,
    pub kernel_l4_end: usize,
    pub l4_table: Tracked<Map<PageMapPtr, PointsTo<PageMap>>>,
    pub l3_rev_mp: Ghost<Map<PageMapPtr, (L4Index)>>,
    pub l3_tables: Tracked<Map<PageMapPtr, PointsTo<PageMap>>>,
    pub l2_rev_mp: Ghost<Map<PageMapPtr, (L4Index, L3Index)>>,
    pub mapping_1g: Ghost<Map<VAddr, MapEntry>>,
    pub kernel_entries: Ghost<Seq<PageEntry>>,
    pub prc_ptr: RwLockProcessPtr,
    pub table_stale_cpus: Ghost<Set<CpuId>>,
    /// The PCI functions the process owns; serialized by this big lock.
    pub pci: PciFunctionArray,
}

/// The part of a page table the big lock protects: its upper half and the window-half snapshot.
pub struct PageTableBigLocked {
    pub higher: PageTableHigher,
    /// Snapshot of the window half maintained only while the big lock is write-held.
    pub lower_backup: Ghost<PageTableLower>,
}

/// Window half: L2 pages (each entry a 2M-window spin lock that also owns the L1 page it links), the L1 reverse
/// map, 4K and 2M leaves, the lock mode of every window of an existing L2 page, and for each 2M window
/// `(L2 page, L2 index)` that still hides cleared leaves from some TLB, the CPUs that have neither flushed nor
/// skipped it yet.
pub tracked struct PageTableLower {
    pub tracked l2_tables: Map<PageMapPtr, PointsTo<L2PageMap>>,
    pub ghost l1_rev_mp: Map<PageMapPtr, (L4Index, L3Index, L2Index)>,
    pub ghost mapping_4k: Map<VAddr, MapEntry>,
    pub ghost mapping_2m: Map<VAddr, MapEntry>,
    pub ghost pt_window_locks: Map<WindowVa, LockStateU>,
    pub ghost window_stale_cpus: Map<(PageMapPtr, L2Index), Set<CpuId>>,
}

/// One whole page table: the big-lock payload and its window half.
pub ghost struct WholePageTable {
    pub higher: PageTableHigher,
    pub lower: PageTableLower,
}

/// One 2M window as its holder sees it: its L2 page and entry, the entry's lock state (its holder), the L1 page that
/// entry links, and the CPUs that still owe the window a TLB flush.
pub ghost struct PageTableWindowView {
    pub l2_ptr: PageMapPtr,
    pub l2_entry: PageEntry,
    pub lock_state: RwLockState,
    pub l1_table: Option<PointsTo<PageMap>>,
    pub stale_cpus: Option<Set<CpuId>>,
}

/// Base address of one 2M window. Alignment is `wf`, not a type invariant: the window lock map and
/// `pt_window_locks` carry it in their invariants.
pub ghost struct WindowVa { pub va: VAddr }

impl WindowVa {
    /// A 2M-aligned user address.
    pub open spec fn wf(&self) -> bool { va_2m_valid(self.va) }
    pub open spec fn l4i(&self) -> L4Index { spec_v2l4index(self.va) }
    pub open spec fn l3i(&self) -> L3Index { spec_v2l3index(self.va) }
    pub open spec fn l2i(&self) -> L2Index { spec_v2l2index(self.va) }
}

/// The 2M window that contains `va`.
pub open spec fn window_of(va: VAddr) -> WindowVa { WindowVa { va: spec_index2va((spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), 0)) } }

/// Lock id of window `(l4i, l3i, l2i)` of the table rooted at `pt_ptr`; window locks sort after every page-table and
/// IOMMU-table lock.
pub open spec fn window_lock_id(pt_ptr: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> LockId {
    LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: PAGE_TABLE_WINDOW_LOCK_MAJOR, minor: seq![pt_ptr, l4i, l3i, l2i] }
}

pub open spec fn window_obj_id(pt_ptr: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> KernelObjId {
    KernelObjId::PageTableWindow(pt_ptr, WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) })
}

/// `window_lock_id` of window `w`.
pub open spec fn window_lock_id_of(pt_ptr: RwLockPageTableRoot, w: WindowVa) -> LockId { window_lock_id(pt_ptr, spec_v2l4index(w.va), spec_v2l3index(w.va), spec_v2l2index(w.va)) }

/// Bases of the 2M windows that cover `range`: the 2M-aligned user addresses in path order between the windows of its
/// first and last page.
pub open spec fn va_range_2m_windows(range: VaRange4k) -> ISet<WindowVa> {
    let first = spec_va2index(range.start);
    let last = spec_va2index(range.view().spec_index(range.len - 1));
    ISet::new(|w: WindowVa| va_2m_valid(w.va) && spec_l4_index_path_le((first.0, first.1, first.2, 0), spec_va2index(w.va)) && spec_l4_index_path_le(spec_va2index(w.va), (last.0, last.1, last.2, 0)))
}

impl PageTableHigher {
    /// A CPU table has a PCID.
    pub open spec fn pcid_wf(&self) -> bool { self.pcid is Some }

    pub open spec fn pcid_value(&self) -> Pcid
        recommends self.pcid is Some,
    {
        self.pcid->Some_0
    }

    #[verifier::inline]
    pub open spec fn l4_entry(&self, l4i: L4Index) -> PageEntry { self.l4_table.view().spec_index(self.cr3).value().spec_index(l4i) }

    #[verifier::inline]
    pub open spec fn l3_entry(&self, p: PageMapPtr, l3i: L3Index) -> PageEntry { self.l3_tables.view().spec_index(p).value().spec_index(l3i) }

    pub open spec fn spec_resolve_mapping_l4(&self, l4i: L4Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end <= l4i && pei_valid(l4i),
    {
        if self.l4_entry(l4i).perm.present || l4i < self.kernel_l4_end { Some(self.l4_entry(l4i)) }
        else { None }
    }

    pub open spec fn spec_resolve_mapping_1g_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end <= l4i && pei_valid(l4i),
            pei_valid(l3i),
    {
        if self.spec_resolve_mapping_l4(l4i) is Some
            && self.l3_entry(self.spec_resolve_mapping_l4(l4i)->0.addr, l3i).perm.ps
            && self.l3_entry(self.spec_resolve_mapping_l4(l4i)->0.addr, l3i).perm.kernel_present {
            Some(self.l3_entry(self.spec_resolve_mapping_l4(l4i)->0.addr, l3i))
        } else {
            None
        }
    }

    pub open spec fn spec_resolve_mapping_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end <= l4i && pei_valid(l4i),
            pei_valid(l3i),
    {
        if self.spec_resolve_mapping_l4(l4i) is Some
            && self.l3_entry(self.spec_resolve_mapping_l4(l4i)->0.addr, l3i).perm.present
            && !self.l3_entry(self.spec_resolve_mapping_l4(l4i)->0.addr, l3i).perm.ps {
            Some(self.l3_entry(self.spec_resolve_mapping_l4(l4i)->0.addr, l3i))
        } else {
            None
        }
    }

    /// User L4 entry `l4i` while it links an L3 page, present or hidden.
    pub open spec fn spec_nonempty_l4(&self, l4i: L4Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end <= l4i && pei_valid(l4i),
    {
        if self.l4_entry(l4i).perm.present || self.l4_entry(l4i).perm.kernel_present { Some(self.l4_entry(l4i)) } else { None }
    }

    /// Non-huge L3 entry `(l4i, l3i)` under a non-empty L4 entry while it links an L2 page, present or hidden.
    pub open spec fn spec_nonempty_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end <= l4i && pei_valid(l4i),
            pei_valid(l3i),
    {
        if self.spec_nonempty_l4(l4i) is Some
            && (self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i).perm.present || self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i).perm.kernel_present)
            && !self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i).perm.ps {
            Some(self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i))
        } else {
            None
        }
    }

    /// Every non-empty user L4 entry, and every non-empty L3 entry under one, resolves: none is hidden.
    pub open spec fn no_hidden_user_l4_l3_entries(&self) -> bool {
        &&& forall|l4i: L4Index| #![trigger self.spec_nonempty_l4(l4i)]
            self.kernel_l4_end <= l4i && pei_valid(l4i) && self.spec_nonempty_l4(l4i) is Some ==> self.spec_resolve_mapping_l4(l4i) is Some
        &&& forall|l4i: L4Index, l3i: L3Index| #![trigger self.spec_nonempty_l3(l4i, l3i)]
            self.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && self.spec_nonempty_l3(l4i, l3i) is Some ==> self.spec_resolve_mapping_l3(l4i, l3i) is Some
    }

    /// 1G leaf `(l4i, l3i)` under a non-empty L4 entry while its kernel_present bit is set, present or hidden.
    pub open spec fn spec_nonempty_1g_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end <= l4i && pei_valid(l4i),
            pei_valid(l3i),
    {
        if self.spec_nonempty_l4(l4i) is Some
            && self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i).perm.ps
            && self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i).perm.kernel_present {
            Some(self.l3_entry(self.spec_nonempty_l4(l4i)->0.addr, l3i))
        } else {
            None
        }
    }

    #[verifier::opaque]
    pub open spec fn wf_l4(&self) -> bool {
        &&& self.l4_table.view().dom() =~= Set::<PageMapPtr>::empty().insert(self.cr3)
        &&& self.cr3 == self.l4_table.view().spec_index(self.cr3).addr()
        &&& self.l4_table.view().spec_index(self.cr3).is_init()
        &&& self.l4_table.view().spec_index(self.cr3).value().wf()
        // A present or hidden user L4 entry is not huge and links an L3 page.
        &&& forall|l4i: L4Index|
            #![trigger self.l4_entry(l4i).perm.present]
            self.kernel_l4_end <= l4i
                && pei_valid(l4i)
                && (self.l4_entry(l4i).perm.present || self.l4_entry(l4i).perm.kernel_present)
                ==> {
                    &&& !self.l4_entry(l4i).perm.ps
                    &&& self.l3_tables.view().dom().contains(self.l4_entry(l4i).addr)
                }
    }

    /// Present or hidden user L4 entries link distinct L3 pages.
    #[verifier::opaque]
    pub open spec fn disjoint_l4(&self) -> bool {
        &&& forall|l4i: L4Index, l4j: L4Index|
            #![trigger self.l4_entry(l4i), self.l4_entry(l4j)]
            l4i != l4j
                && self.kernel_l4_end <= l4i
                && pei_valid(l4i)
                && self.kernel_l4_end <= l4j
                && pei_valid(l4j)
                && (self.l4_entry(l4i).perm.present || self.l4_entry(l4i).perm.kernel_present)
                && (self.l4_entry(l4j).perm.present || self.l4_entry(l4j).perm.kernel_present)
                ==>
                self.l4_entry(l4i).addr != self.l4_entry(l4j).addr
    }

    /// L3 pages and 1G leaves: the L3 half of `PageTable::wf_l3`; the L3→L2 link half is `WholePageTable::l3_links_l2_wf`.
    #[verifier::opaque]
    pub open spec fn wf_l3(&self) -> bool {
        &&& forall|p: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(p)]
            self.l3_tables.view().dom().contains(p) ==> {
                &&& self.l3_tables.view().spec_index(p).addr() == p
                &&& self.l3_tables.view().spec_index(p).is_init()
                &&& self.l3_tables.view().spec_index(p).value().wf()
            }
        // A present 1G leaf has its kernel_present bit set.
        &&& forall|p: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(p)]
            self.l3_tables.view().dom().contains(p) ==> forall|l3i: L3Index|
                #![trigger self.l3_entry(p, l3i)]
                pei_valid(l3i)
                    && self.l3_entry(p, l3i).perm.ps
                    && self.l3_entry(p, l3i).perm.present
                    ==>
                    self.l3_entry(p, l3i).perm.kernel_present
    }

    /// Present or hidden non-huge L3 entries link distinct L2 pages, in one L3 page and across L3 pages.
    #[verifier::opaque]
    pub open spec fn disjoint_l3(&self) -> bool {
        &&& forall|pi: PageMapPtr, pj: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(pi), self.l3_tables.view().dom().contains(pj)]
            self.l3_tables.view().dom().contains(pi)
                && self.l3_tables.view().dom().contains(pj)
                ==>
                forall|l3i: L3Index, l3j: L3Index|
                    #![trigger self.l3_entry(pi, l3i), self.l3_entry(pj, l3j)]
                    (pi, l3i) != (pj, l3j)
                        && pei_valid(l3i)
                        && pei_valid(l3j)
                        && (self.l3_entry(pi, l3i).perm.present || self.l3_entry(pi, l3i).perm.kernel_present)
                        && !self.l3_entry(pi, l3i).perm.ps
                        && (self.l3_entry(pj, l3j).perm.present || self.l3_entry(pj, l3j).perm.kernel_present)
                        && !self.l3_entry(pj, l3j).perm.ps
                        ==>
                        self.l3_entry(pi, l3i).addr != self.l3_entry(pj, l3j).addr
    }

    /// L4/L3 half of `PageTable::user_only`: every present user L4 or L3 entry has the user bit.
    #[verifier::opaque]
    pub open spec fn user_only(&self) -> bool {
        &&& forall|l4i: L4Index|
            #![trigger self.l4_entry(l4i)]
            self.kernel_l4_end <= l4i
                && pei_valid(l4i)
                && self.l4_entry(l4i).perm.present
                ==>
                self.l4_entry(l4i).perm.user
        &&& forall|p: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(p)]
            self.l3_tables.view().dom().contains(p) ==> forall|l3i: L3Index|
                #![trigger self.l3_entry(p, l3i)]
                pei_valid(l3i)
                    && self.l3_entry(p, l3i).perm.present
                    ==>
                    self.l3_entry(p, l3i).perm.user
    }

    /// L4/L3 half of `PageTable::rwx_upper_level_entries`: present non-leaf L4 and L3 entries have the write bit set and
    /// the execute_disable bit clear.
    #[verifier::opaque]
    pub open spec fn rwx_upper_level_entries(&self) -> bool {
        &&& forall|l4i: L4Index|
            #![trigger self.l4_entry(l4i)]
            self.kernel_l4_end <= l4i
                && pei_valid(l4i)
                && self.l4_entry(l4i).perm.present
                ==>
                self.l4_entry(l4i).perm.write
                && !self.l4_entry(l4i).perm.execute_disable
        &&& forall|p: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(p)]
            self.l3_tables.view().dom().contains(p) ==> forall|l3i: L3Index|
                #![trigger self.l3_entry(p, l3i)]
                pei_valid(l3i)
                    && self.l3_entry(p, l3i).perm.present
                    && !self.l3_entry(p, l3i).perm.ps
                    ==>
                    self.l3_entry(p, l3i).perm.write
                    && !self.l3_entry(p, l3i).perm.execute_disable
    }

    /// The root and the L3 pages are valid page pointers, and the root is not an L3 page.
    #[verifier::opaque]
    pub open spec fn table_pages_wf(&self) -> bool {
        &&& page_ptr_valid(self.cr3)
        &&& forall|p: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(p), page_ptr_valid(p)]
            self.l3_tables.view().dom().contains(p) ==> page_ptr_valid(p)
        &&& self.l4_table.view().dom().disjoint(self.l3_tables.view().dom())
    }

    /// Every L3 page is held by the user L4 entry its reverse map records.
    #[verifier::opaque]
    pub open spec fn tables_reachable_wf(&self) -> bool {
        forall|p: PageMapPtr|
            #![trigger self.l3_tables.view().dom().contains(p)]
            self.l3_tables.view().dom().contains(p) ==> {
                let l4i = self.l3_rev_mp.view().spec_index(p);
                &&& self.kernel_l4_end <= l4i && pei_valid(l4i)
                &&& self.spec_nonempty_l4(l4i) is Some && self.spec_nonempty_l4(l4i)->0.addr == p
            }
    }

    /// 1G keys and frames are valid, and no 1G leaf maps IO; the 4K/2M half is `WholePageTable::va_addr_valid`.
    pub open spec fn va_addr_valid(&self) -> bool {
        forall|va: VAddr|
            #![trigger va_1g_valid(va), self.mapping_1g.view().dom().contains(va)]
            #![trigger self.mapping_1g.view().dom().contains(va), page_ptr_1g_valid(self.mapping_1g.view().spec_index(va).addr)]
            #![trigger self.mapping_1g.view().dom().contains(va)]
            self.mapping_1g.view().dom().contains(va)
                ==> va_1g_valid(va) && page_ptr_1g_valid(self.mapping_1g.view().spec_index(va).addr) && !self.mapping_1g.view().spec_index(va).is_io
    }

    /// `mapping_1g` holds exactly the 1G leaves whose kernel_present bit is set, with their frame and their write,
    /// execute_disable, is_io and present bits.
    #[verifier::opaque]
    pub open spec fn wf_mapping_1g(&self) -> bool {
        &&& forall|l4i: L4Index, l3i: L3Index|
            #![trigger self.mapping_1g.view().spec_index(spec_index2va((l4i, l3i, 0, 0)))]
            #![trigger self.spec_resolve_mapping_1g_l3(l4i, l3i)]
            self.kernel_l4_end <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                ==> {
                    &&& self.mapping_1g.view().dom().contains(spec_index2va((l4i, l3i, 0, 0))) == self.spec_resolve_mapping_1g_l3(l4i, l3i) is Some
                    &&& self.spec_resolve_mapping_1g_l3(l4i, l3i) is Some
                        ==> self.mapping_1g.view().spec_index(spec_index2va((l4i, l3i, 0, 0))).addr == self.spec_resolve_mapping_1g_l3(l4i, l3i)->0.addr
                        && self.mapping_1g.view().spec_index(spec_index2va((l4i, l3i, 0, 0))).write == self.spec_resolve_mapping_1g_l3(l4i, l3i)->0.perm.write
                        && self.mapping_1g.view().spec_index(spec_index2va((l4i, l3i, 0, 0))).execute_disable == self.spec_resolve_mapping_1g_l3(l4i, l3i)->0.perm.execute_disable
                        && self.mapping_1g.view().spec_index(spec_index2va((l4i, l3i, 0, 0))).is_io == self.spec_resolve_mapping_1g_l3(l4i, l3i)->0.perm.is_io
                        && self.mapping_1g.view().spec_index(spec_index2va((l4i, l3i, 0, 0))).present == self.spec_resolve_mapping_1g_l3(l4i, l3i)->0.perm.present
                }
    }

    /// `kernel_entries` equals the root's kernel L4 entries `[0, kernel_l4_end)`.
    #[verifier::opaque]
    pub open spec fn kernel_entries_wf(&self) -> bool {
        &&& self.kernel_entries.view().len() =~= self.kernel_l4_end as nat
        &&& forall|l4i: L4Index|
            #![trigger self.kernel_entries.view().spec_index(l4i as int)]
            0 <= l4i < self.kernel_l4_end
                && pei_valid(l4i)
                ==>
                self.kernel_entries.view().spec_index(l4i as int) == self.l4_entry(l4i)
    }
}

impl LockInvTrait for PageTableHigher {
    /// The L4/L3/1G half of the page-table invariant; `WholePageTable::wf` adds the cross-half and lower-half clauses.
    open spec fn inv(&self) -> bool {
        &&& self.va_addr_valid()
        &&& self.wf_l4()
        &&& self.wf_l3()
        &&& self.disjoint_l4()
        &&& self.disjoint_l3()
        &&& self.wf_mapping_1g()
        &&& self.user_only()
        &&& self.rwx_upper_level_entries()
        &&& self.table_pages_wf()
        &&& self.tables_reachable_wf()
        &&& self.kernel_entries_wf()
        &&& self.kernel_l4_end == KERNEL_MEM_END_L4INDEX
        &&& self.pcid_wf()
        &&& self.pci.wf()
    }
}

impl LockInvTrait for PageTableBigLocked {
    open spec fn inv(&self) -> bool { self.higher.inv() }
}

impl LockMajorTrait for PageTableBigLocked {
    open spec fn lock_major_1(&self) -> LockMajorId { 0x233 }
    open spec fn lock_major_2(&self) -> LockMajorId { 0x233 }
    open spec fn lock_major_3(&self) -> LockMajorId { 0x233 }

    open spec fn lock_major_default(&self) -> LockMajorId { PAGE_TABLE_LOCK_MAJOR }

    open spec fn lock_major_1_predicate(&self) -> bool { false }
    open spec fn lock_major_2_predicate(&self) -> bool { false }
    open spec fn lock_major_3_predicate(&self) -> bool { false }
    open spec fn lock_major_default_predicate(&self) -> bool { true }
}

impl LockOwnerIdTrait for PageTableBigLocked {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::none() }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::none() }
}

impl PageTableLower {
    #[verifier::inline]
    pub open spec fn l2_page_map(&self, p: PageMapPtr) -> L2PageMap { self.l2_tables.spec_index(p).value() }

    #[verifier::inline]
    pub open spec fn l2_entry(&self, p: PageMapPtr, l2i: L2Index) -> PageEntry { self.l2_page_map(p).entry_lock(l2i).view() }

    #[verifier::inline]
    pub open spec fn l2_locking_thread(&self, p: PageMapPtr, l2i: L2Index) -> RwLockState { self.l2_page_map(p).entry_lock(l2i).locking_thread() }

    #[verifier::inline]
    pub open spec fn l1_table(&self, p: PageMapPtr, l2i: L2Index) -> PointsTo<PageMap> { self.l2_page_map(p).entry_lock(l2i).l1_table()->Some_0 }

    #[verifier::inline]
    pub open spec fn l1_page_map(&self, p: PageMapPtr, l2i: L2Index) -> PageMap { self.l1_table(p, l2i).value() }

    /// Entry `l2i` of L2 page `p` still owns its L1 page while the present bit is clear: the page is hidden and stays owned
    /// under the write-locked window until `unlink_hidden_l1_page`.
    #[verifier::inline]
    pub open spec fn l2_entry_hides_l1(&self, p: PageMapPtr, l2i: L2Index) -> bool { self.l2_page_map(p).entry_lock(l2i).l1_table() is Some && !self.l2_entry(p, l2i).perm.present }

    /// Every L2 entry that hides its L1 page is write-locked: `hide_l1_page` hides the page under the window lock and
    /// `unlink_hidden_l1_page` takes it out before the window is released.
    pub open spec fn hidden_l1_tables_in_locked_windows(&self) -> bool {
        forall|p: PageMapPtr, l2i: L2Index|
            #![trigger self.l2_page_map(p).entry_lock(l2i).l1_table()]
            self.l2_tables.dom().contains(p) && pei_valid(l2i) && self.l2_entry_hides_l1(p, l2i) ==> self.l2_locking_thread(p, l2i) is Write
    }
}

impl WholePageTable {
    pub open spec fn cr3(&self) -> PageTableRoot { self.higher.cr3 }
    pub open spec fn kernel_l4_end(&self) -> usize { self.higher.kernel_l4_end }
    pub open spec fn mapping_4k(&self) -> Map<VAddr, MapEntry> { self.lower.mapping_4k }
    pub open spec fn mapping_2m(&self) -> Map<VAddr, MapEntry> { self.lower.mapping_2m }
    pub open spec fn mapping_1g(&self) -> Map<VAddr, MapEntry> { self.higher.mapping_1g.view() }

    /// The owner of the outer LockCell supplies `lock_state`, holders included; the payload has no lock state.
    pub open spec fn to_u(&self, lock_state: LockStateU) -> PageTableU {
        PageTableU {
            lock_state,
            did: None,
            mapping_4k: self.mapping_4k().filter_keys(|va: VAddr| self.mapping_4k().spec_index(va).present),
            mapping_2m: self.mapping_2m().filter_keys(|va: VAddr| self.mapping_2m().spec_index(va).present),
            mapping_1g: self.mapping_1g().filter_keys(|va: VAddr| self.mapping_1g().spec_index(va).present),
            pt_window_locks: self.lower.pt_window_locks,
            pci_functions: self.higher.pci.mapping_counts(),
        }
    }

    /// Every 4K, 2M, and 1G leaf has its present bit set, so `to_u` shows the whole mapping.
    pub open spec fn leaves_present(&self) -> bool {
        &&& forall|va: VAddr| #![trigger self.mapping_4k().dom().contains(va)] self.mapping_4k().dom().contains(va) ==> self.mapping_4k().spec_index(va).present
        &&& forall|va: VAddr| #![trigger self.mapping_2m().dom().contains(va)] self.mapping_2m().dom().contains(va) ==> self.mapping_2m().spec_index(va).present
        &&& forall|va: VAddr| #![trigger self.mapping_1g().dom().contains(va)] self.mapping_1g().dom().contains(va) ==> self.mapping_1g().spec_index(va).present
    }

    pub open spec fn is_empty(&self) -> bool {
        &&& forall|l4i: L4Index|
            #![trigger self.higher.l4_table.view().spec_index(self.higher.cr3).value().spec_index(l4i).perm.present]
            self.kernel_l4_end() <= l4i && pei_valid(l4i) ==> self.higher.l4_table.view().spec_index(self.higher.cr3).value().spec_index(l4i).is_empty()
        &&& self.higher.l3_tables.view().dom() == Set::<PageMapPtr>::empty()
        &&& self.lower.l2_tables.dom() == Set::<PageMapPtr>::empty()
        &&& self.lower.l1_rev_mp.dom() == Set::<PageMapPtr>::empty()
        &&& self.mapping_4k() == Map::<VAddr, MapEntry>::empty()
        &&& self.mapping_2m() == Map::<VAddr, MapEntry>::empty()
        &&& self.mapping_1g() == Map::<VAddr, MapEntry>::empty()
        &&& self.lower.pt_window_locks == Map::<WindowVa, LockStateU>::empty()
        &&& self.lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty()
    }

    pub open spec fn page_closure(&self) -> Set<PagePtr> {
        self.higher.l3_tables.view().dom() + self.lower.l2_tables.dom() + self.lower.l1_rev_mp.dom() + self.higher.l4_table.view().dom()
    }

    // The L4/L3 walk belongs to the big-lock payload; inline so both levels share one trigger term.
    #[verifier::inline]
    pub open spec fn spec_resolve_mapping_l4(&self, l4i: L4Index) -> Option<PageEntry> { self.higher.spec_resolve_mapping_l4(l4i) }
    #[verifier::inline]
    pub open spec fn spec_resolve_mapping_1g_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry> { self.higher.spec_resolve_mapping_1g_l3(l4i, l3i) }
    #[verifier::inline]
    pub open spec fn spec_resolve_mapping_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry> { self.higher.spec_resolve_mapping_l3(l4i, l3i) }
    #[verifier::inline]
    pub open spec fn spec_nonempty_l4(&self, l4i: L4Index) -> Option<PageEntry> { self.higher.spec_nonempty_l4(l4i) }
    #[verifier::inline]
    pub open spec fn spec_nonempty_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry> { self.higher.spec_nonempty_l3(l4i, l3i) }
    #[verifier::inline]
    pub open spec fn spec_nonempty_1g_l3(&self, l4i: L4Index, l3i: L3Index) -> Option<PageEntry> { self.higher.spec_nonempty_1g_l3(l4i, l3i) }

    /// L2 entry `(l4i, l3i, l2i)` under a non-empty L3 entry while it owns an L1 page, linked or hidden.
    pub open spec fn spec_nonempty_l2(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
    {
        if self.spec_nonempty_l3(l4i, l3i) is Some && self.lower.l2_page_map(self.spec_nonempty_l3(l4i, l3i)->0.addr).entry_lock(l2i).l1_table() is Some {
            Some(self.lower.l2_entry(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i))
        } else {
            None
        }
    }

    /// Kernel-present 4K leaf `(l4i, l3i, l2i, l1i)` of an L1 page held by a non-empty L2 entry.
    pub open spec fn spec_nonempty_4k_l1(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            pei_valid(l1i),
    {
        if self.spec_nonempty_l2(l4i, l3i, l2i) is Some && self.lower.l1_page_map(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i).spec_index(l1i).perm.kernel_present {
            Some(self.lower.l1_page_map(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i).spec_index(l1i))
        } else {
            None
        }
    }

    /// Kernel-present 2M leaf `(l4i, l3i, l2i)` of an L2 page held by a non-empty L3 entry.
    pub open spec fn spec_nonempty_2m_l2(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
    {
        if self.spec_nonempty_l3(l4i, l3i) is Some && self.lower.l2_entry(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i).perm.kernel_present
            && self.lower.l2_entry(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i).perm.ps {
            Some(self.lower.l2_entry(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i))
        } else {
            None
        }
    }

    pub open spec fn spec_resolve_mapping_2m_l2(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
    {
        if self.spec_resolve_mapping_l3(l4i, l3i) is Some
            && self.lower.l2_entry(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i).perm.kernel_present
            && self.lower.l2_entry(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i).perm.ps {
            Some(self.lower.l2_entry(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i))
        } else {
            None
        }
    }

    pub open spec fn spec_resolve_mapping_l2(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
    {
        if self.spec_resolve_mapping_l3(l4i, l3i) is Some
            && self.lower.l2_entry(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i).perm.present
            && !self.lower.l2_entry(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i).perm.ps {
            Some(self.lower.l2_entry(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i))
        } else {
            None
        }
    }

    pub open spec fn spec_resolve_mapping_4k_l1(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index) -> Option<PageEntry>
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            pei_valid(l1i),
    {
        if self.spec_resolve_mapping_l2(l4i, l3i, l2i) is Some && self.lower.l1_page_map(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i).spec_index(l1i).perm.kernel_present {
            Some(self.lower.l1_page_map(self.spec_resolve_mapping_l3(l4i, l3i)->0.addr, l2i).spec_index(l1i))
        } else {
            None
        }
    }

    /// The 512 windows under L3 entry `(l4i, l3i)` exist exactly when that entry links an L2 page.
    pub open spec fn window_exists(&self, l4i: L4Index, l3i: L3Index) -> bool
        recommends
            self.kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
    {
        self.spec_resolve_mapping_l3(l4i, l3i) is Some
    }

    pub open spec fn window_l2_page(&self, l4i: L4Index, l3i: L3Index) -> PageMapPtr
        recommends
            self.window_exists(l4i, l3i),
    {
        self.spec_resolve_mapping_l3(l4i, l3i)->0.addr
    }

    pub open spec fn window_locked_by_thread(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId) -> bool {
        &&& self.window_exists(l4i, l3i)
        &&& self.lower.l2_locking_thread(self.window_l2_page(l4i, l3i), l2i) is Write
        &&& self.lower.l2_locking_thread(self.window_l2_page(l4i, l3i), l2i)->Write_thrd_id == thread_id
    }

    /// Window `(l4i, l3i, l2i)` exists and its lock is write-held.
    pub open spec fn window_locked(&self, l4i: L4Index, l3i: L3Index, l2i: L2Index) -> bool {
        self.window_locked_by_thread(l4i, l3i, l2i, self.lower.l2_locking_thread(self.window_l2_page(l4i, l3i), l2i)->Write_thrd_id)
    }

    /// Every 4K or 2M leaf the user cannot see lies in a locked 2M window; every 1G leaf is present.
    pub open spec fn hidden_leaves_in_locked_windows(&self) -> bool {
        &&& forall|va: VAddr|
            #![trigger self.mapping_4k().spec_index(va)]
            self.mapping_4k().dom().contains(va) && !self.mapping_4k().spec_index(va).present
                ==> self.window_locked(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va))
        &&& forall|va: VAddr|
            #![trigger self.mapping_2m().spec_index(va)]
            self.mapping_2m().dom().contains(va) && !self.mapping_2m().spec_index(va).present
                ==> self.window_locked(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va))
        &&& forall|va: VAddr|
            #![trigger self.mapping_1g().dom().contains(va)]
            self.mapping_1g().dom().contains(va) ==> self.mapping_1g().spec_index(va).present
    }

    /// The 4K leaves of window `w` and its 2M leaf are present.
    pub open spec fn window_leaves_present(&self, w: WindowVa) -> bool {
        &&& forall|va: VAddr|
            #![trigger self.mapping_4k().spec_index(va)]
            self.mapping_4k().dom().contains(va) && spec_v2l4index(va) == spec_v2l4index(w.va) && spec_v2l3index(va) == spec_v2l3index(w.va)
                && spec_v2l2index(va) == spec_v2l2index(w.va) ==> self.mapping_4k().spec_index(va).present
        &&& self.mapping_2m().dom().contains(w.va) ==> self.mapping_2m().spec_index(w.va).present
    }

    /// Window `w`: its L2 page and entry, the entry's lock state (its holder), the L1 page the entry links, and its
    /// stale-CPU set.
    pub open spec fn window_view(&self, w: WindowVa) -> PageTableWindowView {
        let l2_ptr = self.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va));
        let l2i = spec_v2l2index(w.va);
        let l2_entry = self.lower.l2_entry(l2_ptr, l2i);
        PageTableWindowView {
            l2_ptr,
            l2_entry,
            lock_state: self.lower.l2_locking_thread(l2_ptr, l2i),
            l1_table: self.lower.l2_page_map(l2_ptr).entry_lock(l2i).l1_table(),
            stale_cpus: if self.lower.window_stale_cpus.dom().contains((l2_ptr, l2i)) { Some(self.lower.window_stale_cpus.spec_index((l2_ptr, l2i))) } else { None },
        }
    }

    /// Every present or hidden non-huge L3 entry links an L2 page of the window half: the L3→L2 link half of
    /// `PageTable::wf_l3`; the other half is `PageTableHigher::wf_l3`.
    #[verifier::opaque]
    pub open spec fn l3_links_l2_wf(&self) -> bool {
        forall|p: PageMapPtr|
            #![trigger self.higher.l3_tables.view().dom().contains(p)]
            self.higher.l3_tables.view().dom().contains(p) ==> forall|l3i: L3Index|
                #![trigger self.higher.l3_entry(p, l3i)]
                pei_valid(l3i)
                    && (self.higher.l3_entry(p, l3i).perm.present || self.higher.l3_entry(p, l3i).perm.kernel_present)
                    && !self.higher.l3_entry(p, l3i).perm.ps
                    ==>
                    self.lower.l2_tables.dom().contains(self.higher.l3_entry(p, l3i).addr)
    }

    /// Every L2 page is well formed, and its entries own the L1 pages they link or hide.
    #[verifier::opaque]
    pub open spec fn wf_l2(&self) -> bool {
        // Every L2 page sits at its address and every entry satisfies its `inv`.
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> {
                &&& self.lower.l2_tables.spec_index(p).addr() == p
                &&& self.lower.l2_tables.spec_index(p).is_init()
                &&& self.lower.l2_page_map(p).addr() == p
                &&& self.lower.l2_page_map(p).wf()
            }
        // A present huge L2 entry (2M leaf) has the kernel_present bit set.
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|l2i: L2Index|
                #![trigger self.lower.l2_entry(p, l2i)]
                pei_valid(l2i)
                    && self.lower.l2_entry(p, l2i).perm.ps
                    && self.lower.l2_entry(p, l2i).perm.present
                    ==>
                    self.lower.l2_entry(p, l2i).perm.kernel_present
        // A present non-huge entry owns an L1 page and only a non-huge entry owns one; an entry that owns one but has the
        // present bit clear hides it and has the kernel_present bit set; an owned L1 page sits at its entry's address,
        // which the L1 reverse map records.
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|l2i: L2Index|
                #![trigger self.lower.l2_page_map(p).entry_lock(l2i).l1_table()]
                pei_valid(l2i) ==> {
                    &&& self.lower.l2_entry(p, l2i).perm.present
                        && !self.lower.l2_entry(p, l2i).perm.ps
                        ==>
                        self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some
                    &&& self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some ==> !self.lower.l2_entry(p, l2i).perm.ps
                    &&& self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some
                        && !self.lower.l2_entry(p, l2i).perm.present
                        ==>
                        self.lower.l2_entry(p, l2i).perm.kernel_present
                    // Conversely the hidden-L1 marker word (kernel_present, not present, not huge) always owns its L1 page.
                    &&& self.lower.l2_entry(p, l2i).perm.kernel_present
                        && !self.lower.l2_entry(p, l2i).perm.present
                        && !self.lower.l2_entry(p, l2i).perm.ps
                        ==>
                        self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some
                    &&& self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some
                        ==> self.lower.l1_table(p, l2i).addr() == self.lower.l2_entry(p, l2i).addr && self.lower.l1_rev_mp.dom().contains(self.lower.l2_entry(p, l2i).addr)
                }
    }

    /// L2 entries that own L1 pages, linked or hidden, name distinct pages.
    #[verifier::opaque]
    pub open spec fn disjoint_l2(&self) -> bool {
        forall|pi: PageMapPtr, pj: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(pi), self.lower.l2_tables.dom().contains(pj)]
            self.lower.l2_tables.dom().contains(pi)
                && self.lower.l2_tables.dom().contains(pj)
                ==>
                forall|l2i: L2Index, l2j: L2Index|
                    #![trigger pei_valid(l2i), pei_valid(l2j), self.lower.l2_entry(pi, l2i), self.lower.l2_entry(pj, l2j)]
                    (pi, l2i) != (pj, l2j)
                        && pei_valid(l2i)
                        && pei_valid(l2j)
                        && self.lower.l2_page_map(pi).entry_lock(l2i).l1_table() is Some
                        && self.lower.l2_page_map(pj).entry_lock(l2j).l1_table() is Some
                        ==>
                        self.lower.l2_entry(pi, l2i).addr != self.lower.l2_entry(pj, l2j).addr
    }

    /// Every L1 page that an L2 entry owns is initialized and well formed, its present entries are 4K leaves, and it has one
    /// only while that L2 entry is present: a hidden L1 page holds no present entry.
    #[verifier::opaque]
    pub open spec fn wf_l1(&self) -> bool {
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|i: L2Index|
                #![trigger self.lower.l1_table(p, i)]
                pei_valid(i)
                    && self.lower.l2_page_map(p).entry_lock(i).l1_table() is Some
                    ==>
                    self.lower.l1_table(p, i).is_init()
                    && self.lower.l1_page_map(p, i).wf()
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|l2i: L2Index, l1i: L1Index|
                #![trigger self.lower.l1_page_map(p, l2i).spec_index(l1i)]
                pei_valid(l2i)
                    && self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some
                    && pei_valid(l1i)
                    && self.lower.l1_page_map(p, l2i).spec_index(l1i).perm.present
                    ==>
                    !self.lower.l1_page_map(p, l2i).spec_index(l1i).perm.ps
                    && self.lower.l1_page_map(p, l2i).spec_index(l1i).perm.kernel_present
                    && self.lower.l2_entry(p, l2i).perm.present
    }

    /// L2/L1 half of `PageTable::user_only`: every present L2 entry and every present entry of an owned L1 page has the user
    /// bit.
    #[verifier::opaque]
    pub open spec fn user_only(&self) -> bool {
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|i: L2Index|
                #![trigger self.lower.l2_entry(p, i)]
                pei_valid(i)
                    && self.lower.l2_entry(p, i).perm.present
                    ==>
                    self.lower.l2_entry(p, i).perm.user
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|l2i: L2Index, l1i: L1Index|
                #![trigger self.lower.l1_page_map(p, l2i).spec_index(l1i)]
                pei_valid(l2i)
                    && self.lower.l2_page_map(p).entry_lock(l2i).l1_table() is Some
                    && pei_valid(l1i)
                    && self.lower.l1_page_map(p, l2i).spec_index(l1i).perm.present
                    ==>
                    self.lower.l1_page_map(p, l2i).spec_index(l1i).perm.user
    }

    /// L2 half of `PageTable::rwx_upper_level_entries`: present non-leaf L2 entries have the write bit set and the
    /// execute_disable bit clear.
    #[verifier::opaque]
    pub open spec fn rwx_upper_level_entries(&self) -> bool {
        forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> forall|l2i: L2Index|
                #![trigger self.lower.l2_entry(p, l2i)]
                pei_valid(l2i)
                    && self.lower.l2_entry(p, l2i).perm.present
                    && !self.lower.l2_entry(p, l2i).perm.ps
                    ==>
                    self.lower.l2_entry(p, l2i).perm.write
                    && !self.lower.l2_entry(p, l2i).perm.execute_disable
    }

    /// L2/L1 half of `PageTable::table_pages_wf`: L2 and L1 pages are valid page pointers and each lies in exactly one level
    /// map.
    #[verifier::opaque]
    pub open spec fn table_pages_wf(&self) -> bool {
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p), page_ptr_valid(p)]
            self.lower.l2_tables.dom().contains(p) ==> page_ptr_valid(p)
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l1_rev_mp.dom().contains(p), page_ptr_valid(p)]
            self.lower.l1_rev_mp.dom().contains(p) ==> page_ptr_valid(p)
        &&& self.higher.l4_table.view().dom().disjoint(self.lower.l2_tables.dom())
        &&& self.higher.l4_table.view().dom().disjoint(self.lower.l1_rev_mp.dom())
        &&& self.higher.l3_tables.view().dom().disjoint(self.lower.l2_tables.dom())
        &&& self.higher.l3_tables.view().dom().disjoint(self.lower.l1_rev_mp.dom())
        &&& self.lower.l2_tables.dom().disjoint(self.lower.l1_rev_mp.dom())
    }

    /// Every L2 page is held by the user L3 entry at the path its reverse map records; every L1 page is owned, linked or
    /// hidden, by the L2 entry at the non-empty path its reverse map records.
    #[verifier::opaque]
    pub open spec fn tables_reachable_wf(&self) -> bool {
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l2_tables.dom().contains(p)]
            self.lower.l2_tables.dom().contains(p) ==> {
                let (l4i, l3i) = self.higher.l2_rev_mp.view().spec_index(p);
                &&& self.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i)
                &&& self.spec_nonempty_l3(l4i, l3i) is Some && self.spec_nonempty_l3(l4i, l3i)->0.addr == p
            }
        &&& forall|p: PageMapPtr|
            #![trigger self.lower.l1_rev_mp.dom().contains(p)]
            self.lower.l1_rev_mp.dom().contains(p) ==> {
                let (l4i, l3i, l2i) = self.lower.l1_rev_mp.spec_index(p);
                &&& self.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i)
                &&& self.spec_nonempty_l3(l4i, l3i) is Some
                &&& self.lower.l2_page_map(self.spec_nonempty_l3(l4i, l3i)->0.addr).entry_lock(l2i).l1_table() is Some
                &&& self.lower.l2_entry(self.spec_nonempty_l3(l4i, l3i)->0.addr, l2i).addr == p
            }
    }

    /// 4K and 2M keys and frames are valid; the 1G half is in `PageTableHigher::va_addr_valid`.
    pub open spec fn va_addr_valid(&self) -> bool {
        &&& forall|va: VAddr|
            #![trigger va_4k_valid(va), self.lower.mapping_4k.dom().contains(va)]
            #![trigger self.lower.mapping_4k.dom().contains(va), page_ptr_valid(self.lower.mapping_4k.spec_index(va).addr)]
            #![trigger self.lower.mapping_4k.dom().contains(va)]
            #![trigger page_ptr_valid(self.lower.mapping_4k.spec_index(va).addr)]
            self.lower.mapping_4k.dom().contains(va) ==> va_4k_valid(va) && mapping_4k_target_valid(self.lower.mapping_4k.spec_index(va).addr, self.lower.mapping_4k.spec_index(va).is_io)
        &&& forall|va: VAddr|
            #![trigger va_2m_valid(va), self.lower.mapping_2m.dom().contains(va)]
            #![trigger self.lower.mapping_2m.dom().contains(va), page_ptr_2m_valid(self.lower.mapping_2m.spec_index(va).addr)]
            #![trigger self.lower.mapping_2m.dom().contains(va)]
            self.lower.mapping_2m.dom().contains(va) ==> va_2m_valid(va) && mapping_2m_target_valid(self.lower.mapping_2m.spec_index(va).addr, self.lower.mapping_2m.spec_index(va).is_io)
    }

    /// `mapping_4k` holds exactly the 4K leaves whose kernel_present bit is set, with their frame and their write,
    /// execute_disable, is_io and present bits.
    #[verifier::opaque]
    pub open spec fn wf_mapping_4k(&self) -> bool {
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger self.lower.mapping_4k.spec_index(spec_index2va((l4i, l3i, l2i, l1i)))]
            #![trigger self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)]
            self.kernel_l4_end() <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                && pei_valid(l2i)
                && pei_valid(l1i)
                ==> {
                    &&& self.lower.mapping_4k.dom().contains(spec_index2va((l4i, l3i, l2i, l1i))) == self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) is Some
                    &&& self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) is Some
                        ==> self.lower.mapping_4k.spec_index(spec_index2va((l4i, l3i, l2i, l1i))).addr == self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)->0.addr
                        && self.lower.mapping_4k.spec_index(spec_index2va((l4i, l3i, l2i, l1i))).write == self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)->0.perm.write
                        && self.lower.mapping_4k.spec_index(spec_index2va((l4i, l3i, l2i, l1i))).execute_disable == self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)->0.perm.execute_disable
                        && self.lower.mapping_4k.spec_index(spec_index2va((l4i, l3i, l2i, l1i))).is_io == self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
                        && self.lower.mapping_4k.spec_index(spec_index2va((l4i, l3i, l2i, l1i))).present == self.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)->0.perm.present
                }
    }

    /// `mapping_2m` holds exactly the 2M leaves whose kernel_present bit is set, with their frame and their write,
    /// execute_disable, is_io and present bits.
    #[verifier::opaque]
    pub open spec fn wf_mapping_2m(&self) -> bool {
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index|
            #![trigger self.lower.mapping_2m.spec_index(spec_index2va((l4i, l3i, l2i, 0)))]
            #![trigger self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)]
            self.kernel_l4_end() <= l4i
                && pei_valid(l4i)
                && pei_valid(l3i)
                && pei_valid(l2i)
                ==> {
                    &&& self.lower.mapping_2m.dom().contains(spec_index2va((l4i, l3i, l2i, 0))) == self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i) is Some
                    &&& self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i) is Some
                        ==> self.lower.mapping_2m.spec_index(spec_index2va((l4i, l3i, l2i, 0))).addr == self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)->0.addr
                        && self.lower.mapping_2m.spec_index(spec_index2va((l4i, l3i, l2i, 0))).write == self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)->0.perm.write
                        && self.lower.mapping_2m.spec_index(spec_index2va((l4i, l3i, l2i, 0))).execute_disable == self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)->0.perm.execute_disable
                        && self.lower.mapping_2m.spec_index(spec_index2va((l4i, l3i, l2i, 0))).is_io == self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)->0.perm.is_io
                        && self.lower.mapping_2m.spec_index(spec_index2va((l4i, l3i, l2i, 0))).present == self.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)->0.perm.present
                }
    }

    /// `pt_window_locks` records, for every window it holds, an existing user window and the mode of that
    /// window's lock bit; it holds every window of every L2 page whose L3 entry resolves, and no entry of an L2 page whose
    /// L3 path does not resolve is locked.
    // Proof dependencies: PageTableHigher::wf_l4, PageTableHigher::disjoint_l4, PageTableHigher::disjoint_l3,
    // WholePageTable::l3_links_l2_wf, WholePageTable::tables_reachable_wf.
    #[verifier::opaque]
    pub open spec fn wf_window_locks(&self) -> bool {
        &&& forall|w: WindowVa|
            #![trigger self.lower.pt_window_locks.dom().contains(w)]
            self.lower.pt_window_locks.dom().contains(w) ==> {
                &&& va_2m_valid(w.va)
                &&& self.kernel_l4_end() <= spec_v2l4index(w.va)
                &&& self.window_exists(spec_v2l4index(w.va), spec_v2l3index(w.va))
                &&& self.lower.pt_window_locks.spec_index(w) == if self.lower.l2_locking_thread(self.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)) is Write {
                    LockStateU::WriteLocked { writer: self.lower.l2_locking_thread(self.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))->Write_thrd_id }
                } else {
                    LockStateU::Unlocked
                }
            }
        &&& forall|p: PageMapPtr, l2i: L2Index|
            #![trigger self.lower.l2_locking_thread(p, l2i)]
            #![trigger self.lower.pt_window_locks.dom().contains(WindowVa { va: spec_index2va((self.higher.l2_rev_mp.view().spec_index(p).0, self.higher.l2_rev_mp.view().spec_index(p).1, l2i, 0)) })]
            self.lower.l2_tables.dom().contains(p)
                && pei_valid(l2i)
                ==> {
                    let (l4i, l3i) = self.higher.l2_rev_mp.view().spec_index(p);
                    if self.spec_resolve_mapping_l3(l4i, l3i) is Some {
                        self.lower.pt_window_locks.dom().contains(WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) })
                    } else {
                        self.lower.l2_locking_thread(p, l2i) is None
                    }
                }
    }

    /// The whole page-table invariant: the big-lock half `PageTableHigher::inv` plus the cross-half and window-half
    /// clauses.
    pub open spec fn wf(&self) -> bool {
        &&& self.higher.inv()
        &&& self.va_addr_valid()
        &&& self.l3_links_l2_wf()
        &&& self.wf_l2()
        &&& self.wf_l1()
        &&& self.disjoint_l2()
        &&& self.wf_mapping_4k()
        &&& self.wf_mapping_2m()
        &&& self.user_only()
        &&& self.rwx_upper_level_entries()
        &&& self.table_pages_wf()
        &&& self.tables_reachable_wf()
        &&& self.wf_window_locks()
    }
}

/// An empty table (`is_empty`) has no non-empty 4K leaf at or above `kernel_l4_end`.
pub broadcast proof fn whole_pagetable_is_empty_implies_no_nonempty_4k(wpt: WholePageTable, l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index)
    requires
        wpt.is_empty(),
        wpt.kernel_l4_end() <= l4i,
        pei_valid(l4i),
    ensures
        #[trigger] wpt.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is None,
{}

/// An empty table (`is_empty`) has no non-empty 2M leaf at or above `kernel_l4_end`.
pub broadcast proof fn whole_pagetable_is_empty_implies_no_nonempty_2m(wpt: WholePageTable, l4i: L4Index, l3i: L3Index, l2i: L2Index)
    requires
        wpt.is_empty(),
        wpt.kernel_l4_end() <= l4i,
        pei_valid(l4i),
    ensures
        #[trigger] wpt.spec_nonempty_2m_l2(l4i, l3i, l2i) is None,
{
    assert(wpt.higher.spec_nonempty_l4(l4i) is None) by {
        // Keep this unused binding: after inlining, its RHS is `is_empty`'s L4 trigger term; deleting it caused 7/96 single-query shuffled-order failures.
        let present = wpt.higher.l4_entry(l4i).perm.present;
    };
}

/// An empty table (`is_empty`) has no non-empty 1G leaf at or above `kernel_l4_end`.
pub broadcast proof fn whole_pagetable_is_empty_implies_no_nonempty_1g(wpt: WholePageTable, l4i: L4Index, l3i: L3Index)
    requires
        wpt.is_empty(),
        wpt.kernel_l4_end() <= l4i,
        pei_valid(l4i),
    ensures
        #[trigger] wpt.spec_nonempty_1g_l3(l4i, l3i) is None,
{
    let entry = wpt.higher.l4_table.view().spec_index(wpt.higher.cr3).value().spec_index(l4i);
    assert(!entry.perm.present && !entry.perm.kernel_present) by {}
}
} // verus!
