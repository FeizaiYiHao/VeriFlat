use vstd::prelude::*;
use vstd::assert_seqs_equal;
use vstd::simple_pptr::*;

mod boot_eof_pages;
mod default_pagetable_cell_t;
mod default_pagetable_new;
mod init_eof;
use default_pagetable_cell_t::default_pagetable_cell_init;
use init_eof::*;

verus! {
use crate::*;

/// The pages the boot glue reserved for the kernel cell and the boot objects. `cpu_pt` and `it_ptr` are the lock-root
/// pages of dom0's page table and IOMMU table; `cpu_cr3` and `iommu_l4` are their L4 table pages.
#[derive(Clone, Copy)]
pub struct BootKernelLayout {
    pub kernel_ptr: usize,
    pub root_ctn: RwLockContainerPtr,
    pub pcid_allc_ptr: RwLockPcidAllocatorPtr,
    pub allc_4k: RwLockPageAllocatorPtr,
    pub allc_2m: RwLockPageAllocatorPtr,
    pub allc_1g: RwLockPageAllocatorPtr,
    pub sched_ptr: RwLockSchedulerPtr,
    pub cpu_set: RwLockCpuSetPtr,
    pub root_prc: RwLockProcessPtr,
    pub cpu_pt: RwLockPageTableRoot,
    pub root_thrd: RwLockThreadPtr,
    pub root_edp: RwLockEndpointPtr,
    pub it_ptr: RwLockPageTableRoot,
    pub iommu_l4: PageMapPtr,
    pub cpu_cr3: PageTableRoot,
}

impl BootKernelLayout {
    /// Every boot object pointer is a valid page pointer (2M-aligned for the root container and the PCID allocator), and
    /// the CPU page table and the IOMMU table are different pages.
    pub open spec fn pointers_wf(&self) -> bool {
        &&& page_ptr_2m_valid(self.root_ctn)
        &&& page_ptr_2m_valid(self.pcid_allc_ptr)
        &&& page_ptr_valid(self.allc_4k)
        &&& page_ptr_valid(self.allc_2m)
        &&& page_ptr_valid(self.allc_1g)
        &&& page_ptr_valid(self.sched_ptr)
        &&& page_ptr_valid(self.cpu_set)
        &&& page_ptr_valid(self.root_prc)
        &&& page_ptr_valid(self.cpu_pt)
        &&& page_ptr_valid(self.root_thrd)
        &&& page_ptr_valid(self.root_edp)
        &&& page_ptr_valid(self.it_ptr)
        &&& page_ptr_valid(self.iommu_l4)
        &&& page_ptr_valid(self.cpu_cr3)
        &&& self.cpu_pt != self.it_ptr
    }

    /// The pinned root table starts one 4K page after the root-table lock cell.
    pub open spec fn iommu_root_table_base(&self) -> PAddr
        recommends
            irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
    {
        (irt_cell_base_spec() as int + VTD_TABLE_SIZE as int) as usize
    }
}

/// Every boot page-table page permission is for a valid page, initialized, at its own address, and well-formed.
pub open spec fn boot_page_map_perms_wf(perms: Map<PageMapPtr, PointsTo<PageMap>>) -> bool {
    forall|p: PageMapPtr|
        #![trigger perms.dom().contains(p)]
        perms.dom().contains(p) ==> {
            &&& page_ptr_valid(p)
            &&& perms.spec_index(p).is_init()
            &&& perms.spec_index(p).addr() == p
            &&& perms.spec_index(p).value().wf()
        }
}

/// Every dom0 boot mapping maps a valid 4K virtual address to a present, valid RAM page owned by the root container; dom0 gets
/// no IO leaf at boot.
pub open spec fn boot_dom0_manifest_wf(manifest: Map<VAddr, MapEntry>, root_ctn_ptr: RwLockContainerPtr) -> bool {
    forall|va: VAddr|
        #![trigger manifest.dom().contains(va)]
        manifest.dom().contains(va) ==> {
            let entry = manifest.spec_index(va);
            &&& va_4k_valid(va)
            &&& !entry.is_io
            &&& page_ptr_valid(entry.addr)
            &&& entry.present
            &&& entry.owning_ctn.view() == root_ctn_ptr
        }
}

/// Reverse maps recording where the boot loader linked each L3, L2, and L1 table page of dom0's page table.
pub type BootRevMaps = (Map<PageMapPtr, L4Index>, Map<PageMapPtr, (L4Index, L3Index)>, Map<PageMapPtr, (L4Index, L3Index, L2Index)>);

pub open spec fn boot_dom0_pagetable_model(
    raw_cr3: PageTableRoot, prc_ptr: RwLockProcessPtr, kernel_l4_end: usize, kernel_entries: Seq<PageEntry>,
    manifest_4k: Map<VAddr, MapEntry>, l4_tables: Map<PageMapPtr, PointsTo<PageMap>>, l3_tables: Map<PageMapPtr, PointsTo<PageMap>>,
    l2_tables: Map<PageMapPtr, PointsTo<PageMap>>, l1_tables: Map<PageMapPtr, PointsTo<PageMap>>, rev_maps: BootRevMaps,
) -> PageTable {
    PageTable {
        cr3: raw_cr3, pcid: Some(1), kernel_l4_end, l4_table: Tracked(l4_tables), l3_rev_mp: Ghost(rev_maps.0), l3_tables: Tracked(l3_tables),
        l2_rev_mp: Ghost(rev_maps.1), l2_tables: Tracked(l2_tables), l1_rev_mp: Ghost(rev_maps.2), l1_tables: Tracked(l1_tables),
        mapping_4k: Ghost(manifest_4k), mapping_2m: Ghost(Map::empty()), mapping_1g: Ghost(Map::empty()), kernel_entries: Ghost(kernel_entries), prc_ptr,
    }
}

/// Boot 4K free list: every Free4k page is in it under its node address, and every page in it is a valid Free4k page of
/// the root container.
pub open spec fn boot_free_4k_pool_wf(pg_arr: PageLockedArray, layout: BootKernelLayout, pool: &LinkedList<PagePtr, 233>) -> bool {
    &&& pool.wf()
    &&& pool.view().no_duplicates()
    // The pool belongs to the root container (depth 0).
    &&& pool.ctn_depth.view() == Some(0)
    &&& pool.minor.view() == Some(layout.root_ctn)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        index_valid(NUM_PAGES, p_i)
            && pg_arr.spec_index(p_i).view().view().state is Free4k
            ==> {
                let page = pg_arr.spec_index(p_i).view().view();
                &&& page.state == PageState::Free4k { allc_ptr: Ghost(layout.allc_4k), state: FreePageAllocatorState::GlobalList }
                &&& pool.view().contains(page_index2page_ptr(p_i))
                &&& pool.map().dom().contains(page.free_list_node_storage.addr())
                &&& pool.map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(p_i)
            }
    &&& forall|pg_ptr: PagePtr|
        #![trigger pool.view().contains(pg_ptr)]
        pool.view().contains(pg_ptr) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_valid(pg_ptr)
            &&& page.state == PageState::Free4k { allc_ptr: Ghost(layout.allc_4k), state: FreePageAllocatorState::GlobalList }
            &&& page.owning_ctn == layout.root_ctn
        }
}

/// Boot 2M free list: every Free2m page is in it under its node address, and every page in it is a valid Free2m page of
/// the root container.
pub open spec fn boot_free_2m_pool_wf(pg_arr: PageLockedArray, layout: BootKernelLayout, pool: &LinkedList<PagePtr, 233>) -> bool {
    &&& pool.wf()
    &&& pool.view().no_duplicates()
    // The pool belongs to the root container (depth 0).
    &&& pool.ctn_depth.view() == Some(0)
    &&& pool.minor.view() == Some(layout.root_ctn)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        index_valid(NUM_PAGES, p_i)
            && pg_arr.spec_index(p_i).view().view().state is Free2m
            ==> {
                let page = pg_arr.spec_index(p_i).view().view();
                &&& page.state == PageState::Free2m { allc_ptr: Ghost(layout.allc_2m), state: FreePageAllocatorState::GlobalList }
                &&& pool.view().contains(page_index2page_ptr(p_i))
                &&& pool.map().dom().contains(page.free_list_node_storage.addr())
                &&& pool.map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(p_i)
            }
    &&& forall|pg_ptr: PagePtr|
        #![trigger pool.view().contains(pg_ptr)]
        pool.view().contains(pg_ptr) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_2m_valid(pg_ptr)
            &&& page.state == PageState::Free2m { allc_ptr: Ghost(layout.allc_2m), state: FreePageAllocatorState::GlobalList }
            &&& page.owning_ctn == layout.root_ctn
        }
}

/// Boot 1G free list: every Free1g page is in it under its node address, and every page in it is a valid Free1g page of
/// the root container.
pub open spec fn boot_free_1g_pool_wf(pg_arr: PageLockedArray, layout: BootKernelLayout, pool: &LinkedList<PagePtr, 233>) -> bool {
    &&& pool.wf()
    &&& pool.view().no_duplicates()
    // The pool belongs to the root container (depth 0).
    &&& pool.ctn_depth.view() == Some(0)
    &&& pool.minor.view() == Some(layout.root_ctn)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        index_valid(NUM_PAGES, p_i)
            && pg_arr.spec_index(p_i).view().view().state is Free1g
            ==> {
                let page = pg_arr.spec_index(p_i).view().view();
                &&& page.state == PageState::Free1g { allc_ptr: Ghost(layout.allc_1g), state: FreePageAllocatorState::GlobalList }
                &&& pool.view().contains(page_index2page_ptr(p_i))
                &&& pool.map().dom().contains(page.free_list_node_storage.addr())
                &&& pool.map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(p_i)
            }
    &&& forall|pg_ptr: PagePtr|
        #![trigger pool.view().contains(pg_ptr)]
        pool.view().contains(pg_ptr) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_1g_valid(pg_ptr)
            &&& page.state == PageState::Free1g { allc_ptr: Ghost(layout.allc_1g), state: FreePageAllocatorState::GlobalList }
            &&& page.owning_ctn == layout.root_ctn
        }
}

/// The page array the boot glue hands over: every page is unlocked and owned by the root container; each boot object of `layout`
/// has exactly its own page; the page-table pages of dom0's page table are exactly `cpu_page_closure` and the only page of its
/// IOMMU table is `layout.iommu_l4`; the only page mappings are those of the 4K leaves `manifest_4k` of dom0's page table, whose
/// pages are Mapped4k; no page is staged, mapped as 2M or 1G, or IOMMU-mapped; and the three free pools are well formed.
#[verifier::opaque]
pub open spec fn boot_page_array_ready(
    pg_arr: PageLockedArray, layout: BootKernelLayout, cpu_page_closure: Set<PagePtr>, manifest_4k: Map<VAddr, MapEntry>,
    free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>,
) -> bool {
    &&& page_array_wf(pg_arr)
    &&& hugepage_2m_wf(pg_arr)
    &&& hugepage_1g_wf(pg_arr)
    &&& boot_free_4k_pool_wf(pg_arr, layout, free_4k_pool)
    &&& boot_free_2m_pool_wf(pg_arr, layout, free_2m_pool)
    &&& boot_free_1g_pool_wf(pg_arr, layout, free_1g_pool)
    &&& cpu_page_closure.contains(layout.cpu_cr3)
    &&& !cpu_page_closure.contains(layout.cpu_pt)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        #![trigger pg_arr.spec_index(p_i).view().view().owning_ctn]
        index_valid(NUM_PAGES, p_i) ==> {
            let pg_ptr = page_index2page_ptr(p_i);
            let page = pg_arr.spec_index(p_i).view().view();
            let is_cpu_table_page = page.state is Allocated4k && page.state->Allocated4k_state is PageTable && page.state->Allocated4k_state->PageTable_table_type == PT_TYPE;
            let is_iommu_table_page = page.state is Allocated4k && page.state->Allocated4k_state is PageTable && page.state->Allocated4k_state->PageTable_table_type == IOMMU_TYPE;
            &&& !pg_arr.spec_index(p_i).view().locked()
            &&& page.owning_ctn == layout.root_ctn
            &&& (page.state matches PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) <==> pg_ptr == layout.root_ctn
            &&& (page.state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) <==> pg_ptr == layout.pcid_allc_ptr
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) <==> pg_ptr == layout.allc_4k
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) <==> pg_ptr == layout.allc_2m
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) <==> pg_ptr == layout.allc_1g
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) <==> pg_ptr == layout.sched_ptr
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) <==> pg_ptr == layout.cpu_set
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsProcess }) <==> pg_ptr == layout.root_prc
            &&& (page.state == PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: PT_TYPE } }) <==> pg_ptr == layout.cpu_pt
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsThread }) <==> pg_ptr == layout.root_thrd
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) <==> pg_ptr == layout.root_edp
            &&& (page.state == PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: IOMMU_TYPE } }) <==> pg_ptr == layout.it_ptr
            &&& is_cpu_table_page <==> cpu_page_closure.contains(pg_ptr)
            &&& is_cpu_table_page ==> page.state->Allocated4k_state->PageTable_pt_root == layout.cpu_pt
            &&& is_iommu_table_page <==> pg_ptr == layout.iommu_l4
            &&& is_iommu_table_page ==> page.state->Allocated4k_state->PageTable_pt_root == layout.it_ptr
            &&& !(page.state is Owned4k)
            &&& !(page.state is Owned2m)
            &&& !(page.state is Owned1g)
            &&& !(page.state is Mapped2m)
            &&& !(page.state is Mapped1g)
            &&& forall|pt: RwLockPageTableRoot, va: VAddr|
                #![trigger page.mappings().contains((pt, va))]
                page.mappings().contains((pt, va)) <==> {
                    &&& page.state is Mapped4k
                    &&& pt == layout.cpu_pt
                    &&& manifest_4k.dom().contains(va)
                    &&& manifest_4k.spec_index(va).addr == pg_ptr
                }
            &&& page.iommu_mappings() == Set::<(RwLockPageTableRoot, VAddr)>::empty()
        }
    &&& forall|va: VAddr|
        #![trigger manifest_4k.dom().contains(va)]
        manifest_4k.dom().contains(va) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(manifest_4k.spec_index(va).addr)).view().view();
            &&& page.state is Mapped4k
            &&& page.mappings().contains((layout.cpu_pt, va))
            &&& page.owning_ctn == manifest_4k.spec_index(va).owning_ctn.view()
        }
}

/// The only new startup trust boundary. It adopts the page-table pages already
/// populated by the bootloader and consumes exactly their concrete
/// `PointsTo<PageMap>` permissions. All process identity, PCID, kernel-prefix,
/// closure, and abstract mapping facts are fixed by the postcondition.
///
/// The L4 and L3 pages stay plain `PageMap`s in the big-lock half. Each L2 page
/// is reinterpreted in place as an `L2PageMap` (the same 512 words, accessed
/// atomically) whose entries own the L1 pages they link. This assumes that the
/// bootloader leaves bit 9 (the window lock bit) of every L2 word clear, so that
/// no window lock is held; the window half therefore starts with every window
/// unlocked and no stale CPU. Every L1 page of the boot model is linked by a
/// present L2 entry, so no L2 entry hides an L1 page, every user L4 entry
/// that links an L3 page is present, so no root is hidden and no CPU is listed
/// as stale for the whole table, and every L3 entry under a user L4 entry
/// that links an L2 page is present.
// TCB: adopts the dom0 page table that the boot glue built in the shape this contract states.
#[verifier::external_body]
pub fn adopt_boot_dom0_pagetable(
    raw_cr3: PageTableRoot, pagetable_ptr: RwLockPageTableRoot, prc_ptr: RwLockProcessPtr, kernel_l4_end: usize,
    kernel_entries: Ghost<Seq<PageEntry>>, manifest_4k: Ghost<Map<VAddr, MapEntry>>, root_container: RwLockContainerPtr, rev_maps: Ghost<BootRevMaps>,
    Tracked(l4_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>, Tracked(l3_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>,
    Tracked(l2_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>, Tracked(l1_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>,
) -> (ret: (PageTableHigher, Tracked<PageTableLower>))
    requires
        page_ptr_valid(pagetable_ptr),
        page_ptr_valid(prc_ptr),
        page_ptr_valid(raw_cr3),
        kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        kernel_entries.view().len() == kernel_l4_end,
        l4_tables.dom() =~= set![raw_cr3],
        boot_page_map_perms_wf(l4_tables),
        boot_page_map_perms_wf(l3_tables),
        boot_page_map_perms_wf(l2_tables),
        forall|p: PageMapPtr, i: usize| #![trigger l2_tables.spec_index(p).value().ar.view().spec_index(i as int)]
            l2_tables.dom().contains(p) && pei_valid(i) ==> (l2_tables.spec_index(p).value().ar.view().spec_index(i as int) & L2_ENTRY_LOCK_MASK) == 0,
        boot_page_map_perms_wf(l1_tables),
        l4_tables.dom().disjoint(l3_tables.dom()),
        l4_tables.dom().disjoint(l2_tables.dom()),
        l4_tables.dom().disjoint(l1_tables.dom()),
        l3_tables.dom().disjoint(l2_tables.dom()),
        l3_tables.dom().disjoint(l1_tables.dom()),
        l2_tables.dom().disjoint(l1_tables.dom()),
        boot_dom0_manifest_wf(manifest_4k.view(), root_container),
        boot_dom0_pagetable_model(raw_cr3, prc_ptr, kernel_l4_end, kernel_entries.view(), manifest_4k.view(), l4_tables, l3_tables, l2_tables, l1_tables, rev_maps.view()).wf(),
    ensures
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).wf(),
        forall|p: PageMapPtr, i: L2Index| #![trigger ret.1.view().l2_locking_thread(p, i)] ret.1.view().l2_locking_thread(p, i) is None,
        ret.1.view().window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        ret.1.view().hidden_l1_tables_in_locked_windows(),
        ret.0.table_stale_cpus.view() == Set::<CpuId>::empty(),
        forall|l4i: L4Index| #![trigger ret.0.spec_nonempty_l4(l4i)] kernel_l4_end <= l4i && pei_valid(l4i) && ret.0.spec_nonempty_l4(l4i) is Some ==> ret.0.spec_resolve_mapping_l4(l4i) is Some,
        forall|l4i: L4Index, l3i: L3Index| #![trigger ret.0.spec_nonempty_l3(l4i, l3i)]
            kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && ret.0.spec_nonempty_l3(l4i, l3i) is Some ==> ret.0.spec_resolve_mapping_l3(l4i, l3i) is Some,
        ret.0.cr3 == raw_cr3,
        ret.0.pcid == Some(1usize),
        ret.0.pcid_value() == 1,
        ret.0.prc_ptr == prc_ptr,
        ret.0.kernel_l4_end == kernel_l4_end,
        ret.0.kernel_entries == kernel_entries,
        ret.0.l4_table.view() == l4_tables,
        ret.0.l3_tables.view() == l3_tables,
        ret.1.view().l2_tables.dom() == l2_tables.dom(),
        ret.1.view().l1_rev_mp.dom() == l1_tables.dom(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).page_closure() =~= l4_tables.dom() + l3_tables.dom() + l2_tables.dom() + l1_tables.dom(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).mapping_4k() == manifest_4k.view(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).mapping_2m() == Map::<VAddr, MapEntry>::empty(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).mapping_1g() == Map::<VAddr, MapEntry>::empty(),
        ret.0.pci.wf(),
        ret.0.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
{
    let higher = PageTableHigher {
        cr3: raw_cr3, pcid: Some(1), kernel_l4_end, l4_table: Tracked(l4_tables), l3_rev_mp: Ghost(rev_maps.view().0), l3_tables: Tracked(l3_tables),
        l2_rev_mp: Ghost(rev_maps.view().1), mapping_1g: Ghost(Map::empty()), kernel_entries, prc_ptr, table_stale_cpus: Ghost(Set::empty()),
        pci: PciFunctionArray::new_empty(),
    };
    (higher, Tracked::assume_new())
}

pub open spec fn boot_default_pagetable_ready(default_pagetable: ReadOnlyNode<PageTable>, kernel_l4_end: usize) -> bool {
    &&& default_pagetable.view().wf()
    &&& default_pagetable.view().pcid_value() == KERNEL_DEFAULT_PCID
    &&& default_pagetable.view().is_empty()
    &&& default_pagetable.view().kernel_l4_end == kernel_l4_end
    &&& kernel_l4_end == KERNEL_MEM_END_L4INDEX
}

pub open spec fn boot_pcid_needflush_ready(pcid_needflush: PcidNeedFlushArray) -> bool {
    &&& pcid_needflush_wf(pcid_needflush)
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger pcid_needflush.spec_index(cpu_id, pcid)]
        index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) ==> {
            &&& !pcid_needflush.spec_index(cpu_id, pcid).locked()
            &&& pcid_needflush.spec_index(cpu_id, pcid).view_ghost() is None
            &&& !pcid_needflush.spec_index(cpu_id, pcid).view().needflush
        }
}

pub open spec fn boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_cr3: PageTableRoot) -> bool {
    forall|cpu_id: CpuId|
        #![trigger cpu_hw_cr3_pcid.spec_index(cpu_id as int).view()]
        #![trigger cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu()]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& cpu_hw_cr3_pcid.spec_index(cpu_id as int).inv()
            &&& cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == cpu_id
            &&& cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == (default_cr3, KERNEL_DEFAULT_PCID)
        }
}

proof fn boot_layout_implies_container_allocator_quota_sum_4k_wf(krnl: &KernelK, layout: BootKernelLayout)
    requires
        krnl.ctn_mp.dom() =~= set![layout.root_ctn],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_prcs.view() =~= set![layout.root_prc],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view() =~= set![layout.root_thrd],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_indirect_thrds.view() =~= Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().depth == 0,
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().allc_ptr_4k == layout.allc_4k,
        process_effective_quota_4k(krnl.prc_mp.spec_index(layout.root_prc)) == 0,
        thread_effective_quota_4k(krnl.thrd_mp.spec_index(layout.root_thrd)) == 0,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().direct_free_quota_pending_4k.view() == 0,
        krnl.allc_4k_mp.spec_index(layout.allc_4k).quota.view().view() == krnl.allc_4k_mp.spec_index(layout.allc_4k).total_free_pgs.view(),
    ensures
        container_allocator_quota_sum_4k_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.allc_4k_mp),
{
    let ghost owned_processes = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_prcs.view();
    let ghost owned_threads = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view();
    let ghost owned_indirect_threads = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_indirect_thrds.view();
    let process_value_4k = |prc_ptr: RwLockProcessPtr| process_effective_quota_4k(krnl.prc_mp.spec_index(prc_ptr));
    let thread_value_4k = |thrd_ptr: RwLockThreadPtr| thread_effective_quota_4k(krnl.thrd_mp.spec_index(thrd_ptr));
    let direct_pending_value_4k = |thrd_ptr: RwLockThreadPtr| krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view() as int;
    let indirect_pending_value_4k = |thrd_ptr: RwLockThreadPtr| krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(0) as int;
    let process_fold_4k = |sum: int, prc_ptr: RwLockProcessPtr| sum + process_value_4k(prc_ptr);
    let direct_process_fold_4k = |sum: int, prc_ptr: RwLockProcessPtr| sum + process_effective_quota_4k(krnl.prc_mp.spec_index(prc_ptr));
    let thread_fold_4k = |sum: int, thrd_ptr: RwLockThreadPtr| sum + thread_value_4k(thrd_ptr);
    let direct_thread_fold_4k = |sum: int, thrd_ptr: RwLockThreadPtr| sum + thread_effective_quota_4k(krnl.thrd_mp.spec_index(thrd_ptr));
    let direct_pending_fold_4k = |sum: int, thrd_ptr: RwLockThreadPtr| sum + direct_pending_value_4k(thrd_ptr);
    let direct_direct_pending_fold_4k = |sum: int, thrd_ptr: RwLockThreadPtr| sum + krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view();
    let indirect_pending_fold_4k = |sum: int, thrd_ptr: RwLockThreadPtr| sum + indirect_pending_value_4k(thrd_ptr);
    let direct_indirect_pending_fold_4k = |sum: int, thrd_ptr: RwLockThreadPtr| sum + krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(0);
    assert({
        &&& process_fold_4k =~= direct_process_fold_4k
        &&& thread_fold_4k =~= direct_thread_fold_4k
        &&& direct_pending_fold_4k =~= direct_direct_pending_fold_4k
        &&& indirect_pending_fold_4k =~= direct_indirect_pending_fold_4k
        &&& owned_processes.fold(0int, process_fold_4k) == 0
        &&& owned_threads.fold(0int, thread_fold_4k) == 0
        &&& owned_threads.fold(0int, direct_pending_fold_4k) == 0
        &&& owned_indirect_threads.fold(0int, indirect_pending_fold_4k) == 0
    }) by {
        singleton_set_implies_set_fold_int_sum_eq_member(owned_processes, layout.root_prc, process_value_4k);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thrd, thread_value_4k);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thrd, direct_pending_value_4k);
        empty_set_implies_set_fold_int_sum_zero(owned_indirect_threads, indirect_pending_value_4k);
    };
    reveal(container_allocator_quota_sum_4k_wf);
}

proof fn boot_layout_implies_container_allocator_quota_sum_2m_wf(krnl: &KernelK, layout: BootKernelLayout)
    requires
        krnl.ctn_mp.dom() =~= set![layout.root_ctn],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_prcs.view() =~= set![layout.root_prc],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view() =~= set![layout.root_thrd],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_indirect_thrds.view() =~= Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().depth == 0,
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().allc_ptr_2m == layout.allc_2m,
        process_effective_quota_2m(krnl.prc_mp.spec_index(layout.root_prc)) == 0,
        thread_effective_quota_2m(krnl.thrd_mp.spec_index(layout.root_thrd)) == 0,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().direct_free_quota_pending_2m.view() == 0,
        krnl.allc_2m_mp.spec_index(layout.allc_2m).quota.view().view() == krnl.allc_2m_mp.spec_index(layout.allc_2m).total_free_pgs.view(),
    ensures
        container_allocator_quota_sum_2m_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.allc_2m_mp),
{
    let ghost owned_processes = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_prcs.view();
    let ghost owned_threads = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view();
    let ghost owned_indirect_threads = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_indirect_thrds.view();
    let process_value_2m = |prc_ptr: RwLockProcessPtr| process_effective_quota_2m(krnl.prc_mp.spec_index(prc_ptr));
    let thread_value_2m = |thrd_ptr: RwLockThreadPtr| thread_effective_quota_2m(krnl.thrd_mp.spec_index(thrd_ptr));
    let direct_pending_value_2m = |thrd_ptr: RwLockThreadPtr| krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view() as int;
    let indirect_pending_value_2m = |thrd_ptr: RwLockThreadPtr| krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m.view().spec_index(0) as int;
    let process_fold_2m = |sum: int, prc_ptr: RwLockProcessPtr| sum + process_value_2m(prc_ptr);
    let direct_process_fold_2m = |sum: int, prc_ptr: RwLockProcessPtr| sum + process_effective_quota_2m(krnl.prc_mp.spec_index(prc_ptr));
    let thread_fold_2m = |sum: int, thrd_ptr: RwLockThreadPtr| sum + thread_value_2m(thrd_ptr);
    let direct_thread_fold_2m = |sum: int, thrd_ptr: RwLockThreadPtr| sum + thread_effective_quota_2m(krnl.thrd_mp.spec_index(thrd_ptr));
    let direct_pending_fold_2m = |sum: int, thrd_ptr: RwLockThreadPtr| sum + direct_pending_value_2m(thrd_ptr);
    let direct_direct_pending_fold_2m = |sum: int, thrd_ptr: RwLockThreadPtr| sum + krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view();
    let indirect_pending_fold_2m = |sum: int, thrd_ptr: RwLockThreadPtr| sum + indirect_pending_value_2m(thrd_ptr);
    let direct_indirect_pending_fold_2m = |sum: int, thrd_ptr: RwLockThreadPtr| sum + krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m.view().spec_index(0);
    assert({
        &&& process_fold_2m =~= direct_process_fold_2m
        &&& thread_fold_2m =~= direct_thread_fold_2m
        &&& direct_pending_fold_2m =~= direct_direct_pending_fold_2m
        &&& indirect_pending_fold_2m =~= direct_indirect_pending_fold_2m
        &&& owned_processes.fold(0int, process_fold_2m) == 0
        &&& owned_threads.fold(0int, thread_fold_2m) == 0
        &&& owned_threads.fold(0int, direct_pending_fold_2m) == 0
        &&& owned_indirect_threads.fold(0int, indirect_pending_fold_2m) == 0
    }) by {
        singleton_set_implies_set_fold_int_sum_eq_member(owned_processes, layout.root_prc, process_value_2m);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thrd, thread_value_2m);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thrd, direct_pending_value_2m);
        empty_set_implies_set_fold_int_sum_zero(owned_indirect_threads, indirect_pending_value_2m);
    };
    reveal(container_allocator_quota_sum_2m_wf);
}

proof fn boot_layout_implies_container_allocator_quota_sum_1g_wf(krnl: &KernelK, layout: BootKernelLayout)
    requires
        krnl.ctn_mp.dom() =~= set![layout.root_ctn],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_prcs.view() =~= set![layout.root_prc],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view() =~= set![layout.root_thrd],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_indirect_thrds.view() =~= Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().depth == 0,
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().allc_ptr_1g == layout.allc_1g,
        process_effective_quota_1g(krnl.prc_mp.spec_index(layout.root_prc)) == 0,
        thread_effective_quota_1g(krnl.thrd_mp.spec_index(layout.root_thrd)) == 0,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().direct_free_quota_pending_1g.view() == 0,
        krnl.allc_1g_mp.spec_index(layout.allc_1g).quota.view().view() == krnl.allc_1g_mp.spec_index(layout.allc_1g).total_free_pgs.view(),
    ensures
        container_allocator_quota_sum_1g_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.allc_1g_mp),
{
    let ghost owned_processes = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_prcs.view();
    let ghost owned_threads = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view();
    let ghost owned_indirect_threads = krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_indirect_thrds.view();
    let process_value_1g = |prc_ptr: RwLockProcessPtr| process_effective_quota_1g(krnl.prc_mp.spec_index(prc_ptr));
    let thread_value_1g = |thrd_ptr: RwLockThreadPtr| thread_effective_quota_1g(krnl.thrd_mp.spec_index(thrd_ptr));
    let direct_pending_value_1g = |thrd_ptr: RwLockThreadPtr| krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view() as int;
    let indirect_pending_value_1g = |thrd_ptr: RwLockThreadPtr| krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g.view().spec_index(0) as int;
    let process_fold_1g = |sum: int, prc_ptr: RwLockProcessPtr| sum + process_value_1g(prc_ptr);
    let direct_process_fold_1g = |sum: int, prc_ptr: RwLockProcessPtr| sum + process_effective_quota_1g(krnl.prc_mp.spec_index(prc_ptr));
    let thread_fold_1g = |sum: int, thrd_ptr: RwLockThreadPtr| sum + thread_value_1g(thrd_ptr);
    let direct_thread_fold_1g = |sum: int, thrd_ptr: RwLockThreadPtr| sum + thread_effective_quota_1g(krnl.thrd_mp.spec_index(thrd_ptr));
    let direct_pending_fold_1g = |sum: int, thrd_ptr: RwLockThreadPtr| sum + direct_pending_value_1g(thrd_ptr);
    let direct_direct_pending_fold_1g = |sum: int, thrd_ptr: RwLockThreadPtr| sum + krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view();
    let indirect_pending_fold_1g = |sum: int, thrd_ptr: RwLockThreadPtr| sum + indirect_pending_value_1g(thrd_ptr);
    let direct_indirect_pending_fold_1g = |sum: int, thrd_ptr: RwLockThreadPtr| sum + krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g.view().spec_index(0);
    assert({
        &&& process_fold_1g =~= direct_process_fold_1g
        &&& thread_fold_1g =~= direct_thread_fold_1g
        &&& direct_pending_fold_1g =~= direct_direct_pending_fold_1g
        &&& indirect_pending_fold_1g =~= direct_indirect_pending_fold_1g
        &&& owned_processes.fold(0int, process_fold_1g) == 0
        &&& owned_threads.fold(0int, thread_fold_1g) == 0
        &&& owned_threads.fold(0int, direct_pending_fold_1g) == 0
        &&& owned_indirect_threads.fold(0int, indirect_pending_fold_1g) == 0
    }) by {
        singleton_set_implies_set_fold_int_sum_eq_member(owned_processes, layout.root_prc, process_value_1g);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thrd, thread_value_1g);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thrd, direct_pending_value_1g);
        empty_set_implies_set_fold_int_sum_zero(owned_indirect_threads, indirect_pending_value_1g);
    };
    reveal(container_allocator_quota_sum_1g_wf);
}

proof fn boot_layout_implies_container_owned_pages_wf(
    krnl: &KernelK, layout: BootKernelLayout, page_array: PageLockedArray, cpu_page_closure: Set<PagePtr>, manifest_4k: Map<VAddr, MapEntry>,
    free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, all_valid_pages: Set<PagePtr>,
)
    requires
        krnl.pg_arr == page_array,
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        krnl.ctn_mp.dom() =~= set![layout.root_ctn],
        krnl.ctn_mp.spec_index(layout.root_ctn).view().owned_pgs.view() =~= all_valid_pages,
        forall|pg_ptr: PagePtr| #![trigger all_valid_pages.contains(pg_ptr)] all_valid_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
    ensures
        container_owned_pages_wf(krnl.ctn_mp, krnl.pg_arr),
{ reveal(container_owned_pages_wf); reveal(boot_page_array_ready); page_ptr_valid_implies_page_index_valid(); page_index_valid_implies_page_ptr_valid(); page_index_roundtrip(); }

/// Every boot object page is named by the root container, and the root container has no parent.
proof fn boot_layout_implies_page_object_owner_wf(
    krnl: &KernelK, layout: BootKernelLayout, page_array: PageLockedArray, cpu_page_closure: Set<PagePtr>, manifest_4k: Map<VAddr, MapEntry>,
    free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>, free_1g_pool: &LinkedList<PagePtr, 233>,
)
    requires
        krnl.pg_arr == page_array,
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view() == (ContainerRO {
            parent: None, depth: 0, sched_ptr: layout.sched_ptr, pcid_allc_ptr: layout.pcid_allc_ptr, cpu_set: layout.cpu_set,
            allc_ptr_4k: layout.allc_4k, allc_ptr_2m: layout.allc_2m, allc_ptr_1g: layout.allc_1g,
        }),
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_thrds.view() =~= set![layout.root_thrd],
        krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost().owned_edps.view() =~= set![layout.root_edp],
    ensures
        page_object_owner_wf(krnl.ctn_mp, krnl.thrd_mp, krnl.pg_arr),
{ reveal(page_object_owner_wf); reveal(boot_page_array_ready); }

/// Every boot page and the root process belong to the root container.
proof fn boot_layout_implies_process_object_pages_owner_wf(
    krnl: &KernelK, layout: BootKernelLayout, page_array: PageLockedArray, cpu_page_closure: Set<PagePtr>, manifest_4k: Map<VAddr, MapEntry>,
    free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>,
)
    requires
        krnl.pg_arr == page_array,
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        krnl.prc_mp.dom() =~= set![layout.root_prc],
        krnl.prc_mp.spec_index(layout.root_prc).view_rodata().view().owning_ctn == layout.root_ctn,
        pagetable_pages_wf(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr),
        iommu_table_pages_wf(krnl.it_mp, krnl.pg_arr),
        process_pagetable_wf(krnl.prc_mp, krnl.pt_mp),
        process_iommu_table_wf(krnl.prc_mp, krnl.it_mp),
    ensures
        process_object_pages_owner_wf(krnl.prc_mp, krnl.pt_mp, krnl.it_mp, krnl.pg_arr),
{ reveal(process_object_pages_owner_wf); reveal(boot_page_array_ready); reveal(pagetable_pages_wf); reveal(iommu_table_pages_wf); reveal(process_pagetable_wf); reveal(process_iommu_table_wf); }

proof fn boot_layout_implies_iommu_table_pages_wf(
    krnl: &KernelK, layout: BootKernelLayout, page_array: PageLockedArray, cpu_page_closure: Set<PagePtr>,
    manifest_4k: Map<VAddr, MapEntry>, free_4k_pool: &LinkedList<PagePtr, 233>,
    free_2m_pool: &LinkedList<PagePtr, 233>, free_1g_pool: &LinkedList<PagePtr, 233>,
)
    requires
        krnl.pg_arr == page_array,
        page_ptr_valid(layout.it_ptr),
        page_ptr_valid(layout.iommu_l4),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        krnl.it_mp.dom() =~= set![layout.it_ptr],
        krnl.it_mp.spec_index(layout.it_ptr).view().page_closure() =~= set![layout.iommu_l4],
    ensures
        iommu_table_pages_wf(krnl.it_mp, krnl.pg_arr),
{ reveal(iommu_table_pages_wf); reveal(boot_page_array_ready); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); }

proof fn boot_layout_implies_thread_scheduler_wf(krnl: &KernelK, layout: BootKernelLayout, scheduler_node_addr: usize)
    requires
        krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view().sched_ptr == layout.sched_ptr,
        krnl.ctn_mp.dom().contains(layout.root_ctn),
        krnl.thrd_mp.dom() =~= set![layout.root_thrd],
        krnl.thrd_mp.spec_index(layout.root_thrd).view().state == (ThreadState::SCHEDULED { cpu_id: 0 }),
        krnl.thrd_mp.spec_index(layout.root_thrd).view().owning_ctn == layout.root_ctn,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().sched_linkedlist_node.addr() == scheduler_node_addr,
        krnl.sched_mp.dom() =~= set![layout.sched_ptr],
        krnl.sched_mp.spec_index(layout.sched_ptr).owning_ctn == layout.root_ctn,
        forall|cpu_id: CpuId| #![trigger krnl.sched_mp.spec_index(layout.sched_ptr).shards.spec_index(cpu_id)] index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.sched_mp.spec_index(layout.sched_ptr).shard(cpu_id).queue.view() == if cpu_id == 0 { seq![layout.root_thrd] } else { Seq::<RwLockThreadPtr>::empty() }
            &&& krnl.sched_mp.spec_index(layout.sched_ptr).shard(cpu_id).queue.map() == if cpu_id == 0 {
                Map::<usize, RwLockThreadPtr>::empty().insert(scheduler_node_addr, layout.root_thrd)
            } else { Map::<usize, RwLockThreadPtr>::empty() }
        },
    ensures
        thread_scheduler_wf(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp),
{
    reveal(thread_scheduler_wf);
    let root_queue = krnl.sched_mp.spec_index(layout.sched_ptr).shard(0).queue;
    assert(root_queue.view().contains(layout.root_thrd)) by { root_queue.view().lemma_index_contains(0); };
}

proof fn boot_layout_implies_process_thread_wf(krnl: &KernelK, layout: BootKernelLayout, process_node_addr: usize)
    requires
        krnl.prc_mp.dom() =~= set![layout.root_prc],
        !krnl.prc_mp.spec_index(layout.root_prc).view().zombie,
        krnl.prc_mp.spec_index(layout.root_prc).view().owned_thrds.view() =~= seq![layout.root_thrd],
        krnl.prc_mp.spec_index(layout.root_prc).view().owned_thrds.map() =~= Map::<usize, RwLockThreadPtr>::empty().insert(process_node_addr, layout.root_thrd),
        krnl.prc_mp.spec_index(layout.root_prc).view_rodata().view().owning_ctn == layout.root_ctn,
        krnl.prc_mp.spec_index(layout.root_prc).view_rodata().view().ctn_depth == 0,
        krnl.prc_mp.spec_index(layout.root_prc).view_rodata().view().depth == 0,
        krnl.prc_mp.spec_index(layout.root_prc).view().pt_ptr == layout.cpu_pt,
        krnl.thrd_mp.dom() =~= set![layout.root_thrd],
        krnl.thrd_mp.spec_index(layout.root_thrd).view().owning_prc == layout.root_prc,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().owning_ctn == layout.root_ctn,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().ctn_depth == 0,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_depth == 0,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_pt_ptr == layout.cpu_pt,
        krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_linkedlist_node.addr() == process_node_addr,
        !krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_linkedlist_node.is_init(),
        !krnl.thrd_mp.spec_index(layout.root_thrd).being_killed(),
    ensures
        process_thread_wf(krnl.prc_mp, krnl.thrd_mp),
{ reveal(process_thread_wf); krnl.prc_mp.spec_index(layout.root_prc).view().owned_thrds.view().lemma_index_contains(0); }

/// Operation summary of `finish_init_from_boot`: every field of the kernel object it assembles.
pub open spec fn boot_kernel_state(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    pg_arr: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
) -> bool {
    &&& krnl.rt_ctn == layout.root_ctn
    &&& krnl.pg_arr == pg_arr
    &&& krnl.pcid_needflush == pcid_needflush
    &&& krnl.cpu_hw_cr3_pcid == cpu_hw_cr3_pcid
    &&& *krnl.dflt_pt == default_pagetable
    // CPUs.
    &&& krnl.cpu_op.view().view() == Seq::new(NUM_CPUS as nat, |i: int| if i == 0 { CpuOpState::Idle } else { CpuOpState::Off })
    &&& forall|cpu_id: CpuId| #![trigger krnl.cpu_op.view().store_buffer(cpu_id)] krnl.cpu_op.view().store_buffer(cpu_id) == Set::<PendingStore>::empty()
    &&& krnl.cpu_op.view().interrupts().len() == NUM_CPUS
    &&& krnl.cpu_op.view().halt_decided().len() == NUM_CPUS
    &&& forall|cpu_id: CpuId| #![trigger krnl.cpu_op.view().interrupts()[cpu_id as int]] index_valid(NUM_CPUS, cpu_id)
        ==> !krnl.cpu_op.view().interrupts()[cpu_id as int].interrupt_flag && !krnl.cpu_op.view().interrupts()[cpu_id as int].halted && !krnl.cpu_op.view().halt_decided()[cpu_id as int]
    &&& cpu_present(0)
    &&& krnl.cpu_regs.view().view().len() == NUM_CPUS
    &&& krnl.cpu_trap_frame.view().view() == Map::<CpuId, TrapFramePerm>::empty()
    &&& krnl.cpu_fp.view().view() == Seq::new(NUM_CPUS as nat, |i: int| fp_init_state())
    &&& krnl.cpu_arr.inv()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_arr.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.cpu_arr.spec_index(cpu_id).view().inv()
            &&& !krnl.cpu_arr.spec_index(cpu_id).view().locked()
            &&& !krnl.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view_ghost() is None
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id)
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == layout.root_ctn
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth == 0
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().state == if cpu_id == 0 { CpuState::Idle } else { CpuState::Off }
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == default_pagetable.view().cr3
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == KERNEL_DEFAULT_PCID
            &&& !krnl.cpu_arr.spec_index(cpu_id).view().view().view().fp_on
        }
    // TLBs.
    &&& krnl.cpu_tlb.inv()
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger krnl.cpu_tlb.spec_index((cpu_id, pcid))]
        index_valid(NUM_CPUS, cpu_id)
            && pcid_valid(pcid)
            ==>
            krnl.cpu_tlb.spec_index((cpu_id, pcid)).is_empty()
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger krnl.cpu_tlb.structure_cache((cpu_id, pcid))]
        index_valid(NUM_CPUS, cpu_id)
            && pcid_valid(pcid)
            ==>
            krnl.cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
    &&& krnl.iommu_tlb.inv()
    &&& forall|did: VtdDomainId|
        #![trigger krnl.iommu_tlb.spec_index(did)]
        vtd_domain_id_valid(did) ==> krnl.iommu_tlb.spec_index(did).is_empty()
    &&& forall|did: VtdDomainId| #![trigger krnl.iommu_tlb.structure_cache(did)] vtd_domain_id_valid(did) ==> krnl.iommu_tlb.structure_cache(did).is_empty()
    &&& krnl.iommu_tlb.context_cache() == Map::<PciBdf, (PageTableRoot, VtdDomainId)>::empty()
    &&& krnl.iommu_tlb.pending_dma() == Set::<PendingDma>::empty()
    // IOMMU root table.
    &&& krnl.irt.inv()
    &&& krnl.irt.locking_thread() is None
    &&& !krnl.irt.locked()
    &&& !krnl.irt.being_killed()
    &&& krnl.irt.view().wf()
    &&& krnl.irt.view().table_base() == layout.iommu_root_table_base()
    &&& forall|bus: usize, device: usize, function: usize|
        #![trigger krnl.irt.view().spec_index_iommu_root(bus, device, function)]
        pci_bdf_valid(bus, device, function) ==> krnl.irt.view().spec_index_iommu_root(bus, device, function) is None
    &&& forall|bus: usize, device: usize, function: usize|
        #![trigger krnl.irt.view().spec_index_owner(bus, device, function)]
        pci_bdf_valid(bus, device, function) ==> krnl.irt.view().spec_index_owner(bus, device, function) is None
    // CPU page table.
    &&& krnl.pt_mp.perms_wf()
    &&& krnl.pt_mp.dom() =~= set![layout.cpu_pt]
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).is_init()
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).inv()
    &&& !krnl.pt_mp.spec_index(layout.cpu_pt).being_killed()
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).locking_thread() is None
    &&& krnl.pt_lower.view().dom() =~= set![layout.cpu_pt]
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).wf()
    &&& forall|p: PageMapPtr, i: L2Index|
        #![trigger whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).lower.l2_locking_thread(p, i)]
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).lower.l2_locking_thread(p, i) is None
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty()
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).lower.hidden_l1_tables_in_locked_windows()
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.cr3 == layout.cpu_cr3
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty()
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.pcid == Some(1usize)
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.pcid_value() == 1
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.prc_ptr == layout.root_prc
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.kernel_l4_end == kernel_l4_end
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.kernel_entries.view() == kernel_entries
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).page_closure() =~= cpu_page_closure
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).mapping_4k() == manifest_4k
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).mapping_2m() == Map::<VAddr, MapEntry>::empty()
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pt).mapping_1g() == Map::<VAddr, MapEntry>::empty()
    &&& krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty()
    &&& forall|l4i: L4Index|
        #![trigger krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.spec_nonempty_l4(l4i)]
        kernel_l4_end <= l4i
            && pei_valid(l4i)
            && krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.spec_nonempty_l4(l4i) is Some
            ==>
            krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.spec_resolve_mapping_l4(l4i) is Some
    &&& forall|l4i: L4Index, l3i: L3Index|
        #![trigger krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.spec_nonempty_l3(l4i, l3i)]
        kernel_l4_end <= l4i
            && pei_valid(l4i)
            && pei_valid(l3i)
            && krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.spec_nonempty_l3(l4i, l3i) is Some
            ==>
            krnl.pt_mp.spec_index(layout.cpu_pt).view().higher.spec_resolve_mapping_l3(l4i, l3i) is Some
    // IOMMU table.
    &&& krnl.it_mp.perms_wf()
    &&& krnl.it_mp.dom() =~= set![layout.it_ptr]
    &&& krnl.it_mp.spec_index(layout.it_ptr).is_init()
    &&& krnl.it_mp.spec_index(layout.it_ptr).inv()
    &&& !krnl.it_mp.spec_index(layout.it_ptr).being_killed()
    &&& krnl.it_mp.spec_index(layout.it_ptr).locking_thread() is None
    &&& krnl.it_mp.spec_index(layout.it_ptr).view().wf()
    &&& krnl.it_mp.spec_index(layout.it_ptr).view().cr3 == layout.iommu_l4
    &&& krnl.it_mp.spec_index(layout.it_ptr).view().did is None
    &&& krnl.it_mp.spec_index(layout.it_ptr).view().is_empty()
    &&& krnl.it_mp.spec_index(layout.it_ptr).view().page_closure() =~= set![layout.iommu_l4]
    &&& krnl.it_mp.spec_index(layout.it_ptr).view().prc_ptr == layout.root_prc
    // Root container.
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().uppertree_seq.view() == Seq::<RwLockContainerPtr>::empty()
    &&& !krnl.ctn_mp.spec_index(layout.root_ctn).view().retire_ready.view()
    &&& !krnl.ctn_mp.spec_index(layout.root_ctn).view().root_prc_removed.view()
    &&& krnl.ctn_mp.perms_wf()
    &&& krnl.ctn_mp.dom() =~= set![layout.root_ctn]
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).is_init()
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).inv()
    &&& !krnl.ctn_mp.spec_index(layout.root_ctn).being_killed()
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).locking_thread() is None
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).control() == LockControl::Clear
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().inv()
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().parent_linkedlist_node.is_init()
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().parent_linkedlist_node.addr() == container_parent_node_addr(layout.root_ctn)
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().children.view() == Seq::<RwLockContainerPtr>::empty()
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().children.map() == Map::<usize, RwLockContainerPtr>::empty()
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().root_prc == layout.root_prc
    &&& !krnl.ctn_mp.spec_index(layout.root_ctn).view().zombie
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view().owned_pgs.view() == owned_pages
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view_rodata().view() == (ContainerRO {
        parent: None, depth: 0, sched_ptr: layout.sched_ptr, pcid_allc_ptr: layout.pcid_allc_ptr, cpu_set: layout.cpu_set,
        allc_ptr_4k: layout.allc_4k, allc_ptr_2m: layout.allc_2m, allc_ptr_1g: layout.allc_1g,
    })
    &&& krnl.ctn_mp.spec_index(layout.root_ctn).view_ghost() == (ContainerGhost { subtree_set: Ghost(Set::empty()), owned_prcs: Ghost(Set::empty().insert(layout.root_prc)),
        owned_thrds: Ghost(Set::empty().insert(layout.root_thrd)), owned_indirect_thrds: Ghost(Set::empty()), owned_edps: Ghost(Set::empty().insert(layout.root_edp)),
    })
    // Scheduler.
    &&& krnl.sched_mp.perms_wf()
    &&& krnl.sched_mp.dom() =~= set![layout.sched_ptr]
    &&& krnl.sched_mp.spec_index(layout.sched_ptr).inv()
    &&& krnl.sched_mp.spec_index(layout.sched_ptr).owning_ctn == layout.root_ctn
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.sched_mp.spec_index(layout.sched_ptr).shards.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& !krnl.sched_mp.spec_index(layout.sched_ptr).shards.spec_index(cpu_id).view().locked()
            &&& krnl.sched_mp.spec_index(layout.sched_ptr).shard(cpu_id).queue.view() == if cpu_id == 0 { seq![layout.root_thrd] } else { Seq::<RwLockThreadPtr>::empty() }
            &&& krnl.sched_mp.spec_index(layout.sched_ptr).shard(cpu_id).queue.map() == if cpu_id == 0 {
                Map::<usize, RwLockThreadPtr>::empty().insert(scheduler_node_addr, layout.root_thrd)
            } else { Map::<usize, RwLockThreadPtr>::empty() }
        }
    // PCID allocator.
    &&& krnl.pcid_allc_mp.perms_wf()
    &&& krnl.pcid_allc_mp.dom() =~= set![layout.pcid_allc_ptr]
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).is_init()
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).inv()
    &&& !krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).being_killed()
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).locking_thread() is None
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view().inv()
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view().owning_ctn.view() == layout.root_ctn
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view().ctn_depth.view() == 0
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view().free_stack.view() == pcid_initial_free_stack()
    &&& forall|pcid: Pcid| #![trigger krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view().free_stack.view().contains(pcid)]
        krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view().free_stack.view().contains(pcid) <==> 2 <= pcid < PCID_MAX
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allc_ptr).view_ghost() == pcid_allocator_ghost_initial()
    // PCID counter table.
    &&& krnl.pcid_counters_mp.dom() =~= set![pcid_counters_ptr(layout.pcid_allc_ptr)]
    &&& krnl.pcid_counters_mp.spec_index(pcid_counters_ptr(layout.pcid_allc_ptr)).addr() == pcid_counters_ptr(layout.pcid_allc_ptr)
    &&& krnl.pcid_counters_mp.spec_index(pcid_counters_ptr(layout.pcid_allc_ptr)).backing_allocator() == layout.pcid_allc_ptr
    &&& krnl.pcid_counters_mp.spec_index(pcid_counters_ptr(layout.pcid_allc_ptr)).inv()
    &&& krnl.pcid_counters_mp.spec_index(pcid_counters_ptr(layout.pcid_allc_ptr)).initially_unlocked_with_root(layout.root_prc)
    &&& krnl.pcid_counters_mp.spec_index(pcid_counters_ptr(layout.pcid_allc_ptr)).owning_ctn.view() == layout.root_ctn
    &&& krnl.pcid_counters_mp.spec_index(pcid_counters_ptr(layout.pcid_allc_ptr)).ctn_depth.view() == 0
    // CPU set.
    &&& krnl.cpu_set_mp.perms_wf()
    &&& krnl.cpu_set_mp.dom() =~= set![layout.cpu_set]
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).is_init()
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).inv()
    &&& !krnl.cpu_set_mp.spec_index(layout.cpu_set).being_killed()
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).locking_thread() is None
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).view().inv()
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owning_ctn.view() == layout.root_ctn
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.view().contains(cpu_id)]
        krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.view().contains(cpu_id) <==> index_valid(NUM_CPUS, cpu_id)
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.off_view().contains(cpu_id)]
        krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.off_view().contains(cpu_id) <==> index_valid(NUM_CPUS, cpu_id) && cpu_id != 0
    // Root process.
    &&& krnl.prc_mp.perms_wf()
    &&& krnl.prc_mp.dom() =~= set![layout.root_prc]
    &&& krnl.prc_mp.spec_index(layout.root_prc).is_init()
    &&& krnl.prc_mp.spec_index(layout.root_prc).inv()
    &&& !krnl.prc_mp.spec_index(layout.root_prc).being_killed()
    &&& krnl.prc_mp.spec_index(layout.root_prc).locking_thread() is None
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().inv()
    &&& !krnl.prc_mp.spec_index(layout.root_prc).view().zombie
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().uppertree_seq.view() == Seq::<RwLockProcessPtr>::empty()
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().state.view() is Running
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().pcid == 1
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().pt_ptr == layout.cpu_pt
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().it_ptr == Some(layout.it_ptr)
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().quota_4k == 0
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().quota_2m == 0
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().quota_1g == 0
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().parent_linkedlist_node.is_init()
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().parent_linkedlist_node.addr() == process_parent_node_addr(layout.root_prc)
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().children.view() == Seq::<RwLockProcessPtr>::empty()
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().owned_thrds.view() =~= seq![layout.root_thrd]
    &&& krnl.prc_mp.spec_index(layout.root_prc).view().owned_thrds.map() =~= Map::<usize, RwLockThreadPtr>::empty().insert(process_node_addr, layout.root_thrd)
    &&& krnl.prc_mp.spec_index(layout.root_prc).view_rodata().view() == (ProcessRO {
        owning_ctn: layout.root_ctn, ctn_depth: 0, parent: None, depth: 0, pt_ptr: layout.cpu_pt, cr3: layout.cpu_cr3,
        iommu_cr3: Some(layout.iommu_l4), it_ptr: Some(layout.it_ptr), pcid: 1,
    })
    &&& krnl.prc_mp.spec_index(layout.root_prc).view_ghost() == (ProcessGhost { subtree_set: Ghost(Set::empty()) })
    // Root thread.
    &&& krnl.thrd_mp.perms_wf()
    &&& krnl.thrd_mp.dom() =~= set![layout.root_thrd]
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).is_init()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).inv()
    &&& !krnl.thrd_mp.spec_index(layout.root_thrd).being_killed()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).locking_thread() is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().state == (ThreadState::SCHEDULED { cpu_id: 0 })
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().last_cpu == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().owning_ctn == layout.root_ctn
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().ctn_depth == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().owning_prc == layout.root_prc
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_depth == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_pt_ptr == layout.cpu_pt
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().upper_ctn_seq.view() == Seq::<RwLockContainerPtr>::empty()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().edp_descriptors.spec_index(0) == Some(layout.root_edp)
    &&& forall|edp_idx: EndpointIdx|
        #![trigger krnl.thrd_mp.spec_index(layout.root_thrd).view().edp_descriptors.spec_index(edp_idx)]
        edp_idx_valid(edp_idx)
            && edp_idx != 0
            ==>
            krnl.thrd_mp.spec_index(layout.root_thrd).view().edp_descriptors.spec_index(edp_idx) is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().ipc_payload is Empty
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().pending_ret is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().caller is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().callee is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().trap_frame.view() == Some(initial_regs)
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().blocking_edp_ptr is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().blocking_edp_idx is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().free_quota_pending_empty()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().syscall_progress.view() is None
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().reserved_pcid.view() is None
    &&& !krnl.thrd_mp.spec_index(layout.root_thrd).view().exited.view()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().temp_alloc_empty()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().quota_4k == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().quota_2m == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().quota_1g == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().edp_linkedlist_node.is_init()
    &&& !krnl.thrd_mp.spec_index(layout.root_thrd).view().sched_linkedlist_node.is_init()
    &&& !krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_linkedlist_node.is_init()
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().sched_linkedlist_node.addr() == scheduler_node_addr
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_linkedlist_node.addr() == process_node_addr
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().sched_linkedlist_node.addr() == thread_scheduler_node_addr(layout.root_thrd)
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().prc_linkedlist_node.addr() == thread_process_node_addr(layout.root_thrd)
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().edp_linkedlist_node.addr() == thread_endpoint_node_addr(layout.root_thrd)
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().trap_frame.addr() == thread_trap_frame_addr(layout.root_thrd)
    &&& krnl.thrd_mp.spec_index(layout.root_thrd).view().fp_area.addr() == thread_fp_area_addr(layout.root_thrd)
    // Root endpoint.
    &&& krnl.edp_mp.perms_wf()
    &&& krnl.edp_mp.dom() =~= set![layout.root_edp]
    &&& krnl.edp_mp.spec_index(layout.root_edp).is_init()
    &&& krnl.edp_mp.spec_index(layout.root_edp).inv()
    &&& !krnl.edp_mp.spec_index(layout.root_edp).being_killed()
    &&& krnl.edp_mp.spec_index(layout.root_edp).locking_thread() is None
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().inv()
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().queue.view() == Seq::<RwLockThreadPtr>::empty()
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().queue.map() == Map::<usize, RwLockThreadPtr>::empty()
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().queue.ctn_depth.view() == Some(0)
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().queue.lock_minor() == seq![layout.root_edp]
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().queue_state is RECEIVE
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().rf_counter == 1
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().owning_thrds.view() =~= set![(layout.root_thrd, 0usize)]
    &&& krnl.edp_mp.spec_index(layout.root_edp).view().owning_ctn == layout.root_ctn
    // Page allocators.
    &&& krnl.allc_4k_mp.perms_wf()
    &&& krnl.allc_4k_mp.dom() =~= set![layout.allc_4k]
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).inv()
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).owning_ctn == layout.root_ctn
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).total_free_pgs.view() == free_4k_pool.view().len()
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).quota.view().view() == free_4k_pool.view().len()
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).quota.view().lock_minor() == seq![layout.root_ctn]
    &&& !krnl.allc_4k_mp.spec_index(layout.allc_4k).quota.locked()
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).global_pool.view().view() == free_4k_pool.view()
    &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).global_pool.view().map() == free_4k_pool.map()
    &&& !krnl.allc_4k_mp.spec_index(layout.allc_4k).global_pool.locked()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.allc_4k_mp.spec_index(layout.allc_4k).cpu_caches.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.view() == Seq::<PagePtr>::empty()
            &&& krnl.allc_4k_mp.spec_index(layout.allc_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.map() == Map::<usize, PagePtr>::empty()
            &&& !krnl.allc_4k_mp.spec_index(layout.allc_4k).cpu_caches.spec_index(cpu_id).view().locked()
        }
    &&& krnl.allc_2m_mp.perms_wf()
    &&& krnl.allc_2m_mp.dom() =~= set![layout.allc_2m]
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).inv()
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).owning_ctn == layout.root_ctn
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).total_free_pgs.view() == free_2m_pool.view().len()
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).quota.view().view() == free_2m_pool.view().len()
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).quota.view().lock_minor() == seq![layout.root_ctn]
    &&& !krnl.allc_2m_mp.spec_index(layout.allc_2m).quota.locked()
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).global_pool.view().view() == free_2m_pool.view()
    &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).global_pool.view().map() == free_2m_pool.map()
    &&& !krnl.allc_2m_mp.spec_index(layout.allc_2m).global_pool.locked()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.allc_2m_mp.spec_index(layout.allc_2m).cpu_caches.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.view() == Seq::<PagePtr>::empty()
            &&& krnl.allc_2m_mp.spec_index(layout.allc_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.map() == Map::<usize, PagePtr>::empty()
            &&& !krnl.allc_2m_mp.spec_index(layout.allc_2m).cpu_caches.spec_index(cpu_id).view().locked()
        }
    &&& krnl.allc_1g_mp.perms_wf()
    &&& krnl.allc_1g_mp.dom() =~= set![layout.allc_1g]
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).inv()
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).owning_ctn == layout.root_ctn
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).total_free_pgs.view() == free_1g_pool.view().len()
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).quota.view().view() == free_1g_pool.view().len()
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).quota.view().lock_minor() == seq![layout.root_ctn]
    &&& !krnl.allc_1g_mp.spec_index(layout.allc_1g).quota.locked()
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).global_pool.view().view() == free_1g_pool.view()
    &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).global_pool.view().map() == free_1g_pool.map()
    &&& !krnl.allc_1g_mp.spec_index(layout.allc_1g).global_pool.locked()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.allc_1g_mp.spec_index(layout.allc_1g).cpu_caches.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).cpu_caches.spec_index(cpu_id).view().view().linked_list.view() == Seq::<PagePtr>::empty()
            &&& krnl.allc_1g_mp.spec_index(layout.allc_1g).cpu_caches.spec_index(cpu_id).view().view().linked_list.map() == Map::<usize, PagePtr>::empty()
            &&& !krnl.allc_1g_mp.spec_index(layout.allc_1g).cpu_caches.spec_index(cpu_id).view().locked()
        }
    // CPU offline flags.
    &&& krnl.cpu_offline_mp.perms_wf()
    &&& krnl.cpu_offline_mp.dom() =~= set![cpu_offline_flags_ptr(layout.root_ctn)]
    &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).inv()
    &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).owning_ctn.view() == layout.root_ctn
    &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).ctn_depth.view() == 0
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).flags.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& !krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).flags.spec_index(cpu_id).view().locked()
            &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).flags.spec_index(cpu_id).view().view().index() == (cpu_offline_flags_ptr(layout.root_ctn), cpu_id)
            &&& !krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_ctn)).flags.spec_index(cpu_id).view().view().requested
        }
}

/// Builds the kernel state from what the boot glue prepared and initializes the cell at `layout.kernel_ptr` with it: the result
/// satisfies the kernel invariant and holds exactly the root container, root process, root thread, root endpoint, dom0's page table
/// and its IOMMU table.
pub fn finish_init_from_boot(
    layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: &Registers, pg_arr: PageLockedArray, pcid_needflush: PcidNeedFlushArray,
    cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>, cpu_arr: CpuLockedArray, cpu_tlb: CpuTLB, iommu_tlb: IommuTLB,
    Tracked(cpu_op): Tracked<CpuOpArray>, Tracked(cpu_regs): Tracked<CpuRegsArray>, Tracked(cpu_fp): Tracked<CpuFpArray>, free_4k_pool: LinkedList<PagePtr, 233>,
    free_2m_pool: LinkedList<PagePtr, 233>, free_1g_pool: LinkedList<PagePtr, 233>,
    kernel_entries: Ghost<Seq<PageEntry>>, manifest_4k: Ghost<Map<VAddr, MapEntry>>, pci_bars: &'static PciBarTable, owned_pages: Ghost<Set<PagePtr>>,
    cpu_rev_maps: Ghost<BootRevMaps>, Tracked(cpu_l4_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>,
    Tracked(cpu_l3_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>, Tracked(cpu_l2_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>,
    Tracked(cpu_l1_tables): Tracked<Map<PageMapPtr, PointsTo<PageMap>>>, Tracked(container_page_perm): Tracked<PagePerm2m>,
    Tracked(pcid_allocator_page_perm): Tracked<PagePerm2m>, Tracked(allocator_4k_page_perm): Tracked<PagePerm4k>,
    Tracked(allocator_2m_page_perm): Tracked<PagePerm4k>, Tracked(allocator_1g_page_perm): Tracked<PagePerm4k>,
    Tracked(scheduler_page_perm): Tracked<PagePerm4k>, Tracked(cpu_set_page_perm): Tracked<PagePerm4k>, Tracked(process_page_perm): Tracked<PagePerm4k>,
    Tracked(cpu_pagetable_page_perm): Tracked<PagePerm4k>, Tracked(thread_page_perm): Tracked<PagePerm4k>, Tracked(endpoint_page_perm): Tracked<PagePerm4k>,
    Tracked(iommu_table_page_perm): Tracked<PagePerm4k>, Tracked(iommu_l4_page_perm): Tracked<PagePerm4k>, Tracked(kernel_perm): Tracked<PointsTo<KernelK>>,
) -> (ret: Tracked<PointsTo<KernelK>>)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        kernel_perm.addr() == layout.kernel_ptr,
        !kernel_perm.is_init(),
        pei_valid(kernel_l4_end),
        kernel_entries.view().len() == kernel_l4_end,
        cpu_l4_tables.dom() =~= set![layout.cpu_cr3],
        boot_page_map_perms_wf(cpu_l4_tables),
        boot_page_map_perms_wf(cpu_l3_tables),
        boot_page_map_perms_wf(cpu_l2_tables),
        forall|p: PageMapPtr, i: usize| #![trigger cpu_l2_tables.spec_index(p).value().ar.view().spec_index(i as int)]
            cpu_l2_tables.dom().contains(p) && pei_valid(i) ==> (cpu_l2_tables.spec_index(p).value().ar.view().spec_index(i as int) & L2_ENTRY_LOCK_MASK) == 0,
        boot_page_map_perms_wf(cpu_l1_tables),
        cpu_l4_tables.dom().disjoint(cpu_l3_tables.dom()),
        cpu_l4_tables.dom().disjoint(cpu_l2_tables.dom()),
        cpu_l4_tables.dom().disjoint(cpu_l1_tables.dom()),
        cpu_l3_tables.dom().disjoint(cpu_l2_tables.dom()),
        cpu_l3_tables.dom().disjoint(cpu_l1_tables.dom()),
        cpu_l2_tables.dom().disjoint(cpu_l1_tables.dom()),
        boot_dom0_manifest_wf(manifest_4k.view(), layout.root_ctn),
        boot_dom0_pagetable_model(layout.cpu_cr3, layout.root_prc, kernel_l4_end, kernel_entries.view(), manifest_4k.view(), cpu_l4_tables, cpu_l3_tables, cpu_l2_tables, cpu_l1_tables, cpu_rev_maps.view()).wf(),
        boot_page_array_ready(pg_arr, layout, cpu_l4_tables.dom() + cpu_l3_tables.dom() + cpu_l2_tables.dom() + cpu_l1_tables.dom(), manifest_4k.view(), &free_4k_pool, &free_2m_pool, &free_1g_pool),
        pci_bar_table_wf(pci_bars.view()),
        pci_bar_pages_unavailable_wf(pci_bars.view(), pg_arr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        cpu_arr.inv(),
        forall|cpu_id: CpuId|
            #![trigger cpu_arr.spec_index(cpu_id)]
            index_valid(NUM_CPUS, cpu_id) ==> {
                &&& cpu_arr.spec_index(cpu_id).view().inv()
                &&& !cpu_arr.spec_index(cpu_id).view().locked()
                &&& !cpu_arr.spec_index(cpu_id).view().being_killed()
                &&& cpu_arr.spec_index(cpu_id).view().view_ghost() is None
                &&& cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id)
                &&& cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == layout.root_ctn
                &&& cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth == 0
                &&& cpu_arr.spec_index(cpu_id).view().view().view().state == if cpu_id == 0 { CpuState::Idle } else { CpuState::Off }
                &&& cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == default_pagetable.view().cr3
                &&& cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == KERNEL_DEFAULT_PCID
                &&& !cpu_arr.spec_index(cpu_id).view().view().view().fp_on
            },
        cpu_tlb.inv(),
        forall|cpu_id: CpuId, pcid: Pcid| #![trigger cpu_tlb.spec_index((cpu_id, pcid))] index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) ==> cpu_tlb.spec_index((cpu_id, pcid)).is_empty(),
        forall|cpu_id: CpuId, pcid: Pcid| #![trigger cpu_tlb.structure_cache((cpu_id, pcid))] index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) ==> cpu_tlb.structure_cache((cpu_id, pcid)).is_empty(),
        iommu_tlb.inv(),
        forall|did: VtdDomainId| #![trigger iommu_tlb.spec_index(did)] vtd_domain_id_valid(did) ==> iommu_tlb.spec_index(did).is_empty(),
        forall|did: VtdDomainId| #![trigger iommu_tlb.structure_cache(did)] vtd_domain_id_valid(did) ==> iommu_tlb.structure_cache(did).is_empty(),
        iommu_tlb.context_cache() == Map::<PciBdf, (PageTableRoot, VtdDomainId)>::empty(),
        iommu_tlb.pending_dma() == Set::<PendingDma>::empty(),
        cpu_op.view() == Seq::new(NUM_CPUS as nat, |i: int| if i == 0 { CpuOpState::Idle } else { CpuOpState::Off }),
        forall|cpu_id: CpuId| #![trigger cpu_op.store_buffer(cpu_id)] cpu_op.store_buffer(cpu_id) == Set::<PendingStore>::empty(),
        cpu_op.interrupts().len() == NUM_CPUS,
        cpu_op.halt_decided().len() == NUM_CPUS,
        // Every cpu is handed over with its interrupt flag clear, not halted and with no halt decided: each executes `sti`
        // before its first kernel step (`kernel_k_interrupts_enabled`). Nothing is assumed about pending vectors.
        forall|cpu_id: CpuId| #![trigger cpu_op.interrupts()[cpu_id as int]] index_valid(NUM_CPUS, cpu_id)
            ==> !cpu_op.interrupts()[cpu_id as int].interrupt_flag && !cpu_op.interrupts()[cpu_id as int].halted && !cpu_op.halt_decided()[cpu_id as int],
        // The boot cpu exists.
        cpu_present(0),
        cpu_regs.view() == Seq::new(NUM_CPUS as nat, |i: int| *initial_regs),
        cpu_fp.view() == Seq::new(NUM_CPUS as nat, |i: int| fp_init_state()),
        fp_components() == set![0nat, 1, 2] || fp_components() == set![0nat, 1, 2, 5, 6, 7],
        forall|pg_ptr: PagePtr| #![trigger owned_pages.view().contains(pg_ptr)] owned_pages.view().contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        container_page_perm.is_init(),
        container_page_perm.addr() == layout.root_ctn,
        pcid_allocator_page_perm.is_init(),
        pcid_allocator_page_perm.addr() == layout.pcid_allc_ptr,
        allocator_4k_page_perm.is_init(),
        allocator_4k_page_perm.addr() == layout.allc_4k,
        allocator_2m_page_perm.is_init(),
        allocator_2m_page_perm.addr() == layout.allc_2m,
        allocator_1g_page_perm.is_init(),
        allocator_1g_page_perm.addr() == layout.allc_1g,
        scheduler_page_perm.is_init(),
        scheduler_page_perm.addr() == layout.sched_ptr,
        cpu_set_page_perm.is_init(),
        cpu_set_page_perm.addr() == layout.cpu_set,
        process_page_perm.is_init(),
        process_page_perm.addr() == layout.root_prc,
        cpu_pagetable_page_perm.is_init(),
        cpu_pagetable_page_perm.addr() == layout.cpu_pt,
        thread_page_perm.is_init(),
        thread_page_perm.addr() == layout.root_thrd,
        endpoint_page_perm.is_init(),
        endpoint_page_perm.addr() == layout.root_edp,
        iommu_table_page_perm.is_init(),
        iommu_table_page_perm.addr() == layout.it_ptr,
        iommu_l4_page_perm.is_init(),
        iommu_l4_page_perm.addr() == layout.iommu_l4,
    ensures
        ret.view().addr() == layout.kernel_ptr,
        ret.view().is_init(),
        ret.view().value().inv(),
        ret.view().value().rt_ctn == layout.root_ctn,
        ret.view().value().ctn_mp.dom() =~= set![layout.root_ctn],
        ret.view().value().prc_mp.dom() =~= set![layout.root_prc],
        ret.view().value().thrd_mp.dom() =~= set![layout.root_thrd],
        ret.view().value().edp_mp.dom() =~= set![layout.root_edp],
        ret.view().value().pt_mp.dom() =~= set![layout.cpu_pt],
        ret.view().value().it_mp.dom() =~= set![layout.it_ptr],
{
    let tracked mut kernel_perm = kernel_perm;
    let ghost boot_cpu_page_closure = cpu_l4_tables.dom() + cpu_l3_tables.dom() + cpu_l2_tables.dom() + cpu_l1_tables.dom();
    let (cpu_pagetable, Tracked(cpu_pagetable_lower)) = adopt_boot_dom0_pagetable(
        layout.cpu_cr3, layout.cpu_pt, layout.root_prc, kernel_l4_end, kernel_entries, manifest_4k, layout.root_ctn, cpu_rev_maps,
        Tracked(cpu_l4_tables), Tracked(cpu_l3_tables), Tracked(cpu_l2_tables), Tracked(cpu_l1_tables),
    );
    let (iommu_l4, Tracked(iommu_l4_perm)) = iommu_page_perm_to_page_map(layout.iommu_l4, Tracked(iommu_l4_page_perm));
    assert(iommu_l4_perm.value().iommu_wf()) by {
        assert(iommu_word_valid(0usize)) by (compute);
        assert(!spec_usize2page_entry(0usize).perm.ps && !spec_usize2page_entry(0usize).perm.user
            && !spec_usize2page_entry(0usize).perm.write) by (compute);
        assert_seqs_equal!(iommu_l4_perm.value().spec_seq.view() == Seq::new(512, |i: int| spec_usize2page_entry(0usize)), i => {
            iommu_l4_perm.value().wf_at(i as usize);
        });
    };
    let iommu_table = IommuTable::new(iommu_l4, Tracked(iommu_l4_perm), layout.root_prc);
    let (Tracked(thread_region_perm), thread_sched_node, thread_proc_node, thread_endpoint_node, thread_trap_frame, thread_frame, thread_fp_area) =
        split_thread_page_node_slots(layout.root_thrd, Tracked(thread_page_perm), false);
    let thread = Thread::new_boot_root(layout.root_ctn, layout.root_prc, layout.cpu_pt, layout.root_edp, thread_sched_node, thread_proc_node, thread_endpoint_node, thread_trap_frame,
        false, FpAreaSlot::new(thread_fp_area));
    let mut thrd_mp = ThreadLockedMap::new_empty();
    let (scheduler_node_addr, scheduler_node_perm, process_node_addr, process_node_perm) = retype_boot_root_thread(&mut thrd_mp, layout.root_thrd, thread, initial_regs, Tracked(thread_region_perm), thread_frame);
    let (Tracked(process_region_perm), process_parent_node) = split_process_page_node_slot(layout.root_prc, Tracked(process_page_perm));
    let process = Process::new_boot_root(process_parent_node, layout.cpu_pt, layout.it_ptr, layout.root_thrd, process_node_addr, process_node_perm);
    let scheduler = Scheduler::new_boot_root(layout.root_ctn, layout.root_thrd, scheduler_node_addr, scheduler_node_perm);
    let endpoint = Endpoint::new_root(layout.root_edp, layout.root_ctn, layout.root_thrd);
    let cpu_set = CpuSet::new_root(layout.root_ctn);
    let pcid_allocator = PcidAllocator::new_empty(layout.root_ctn, 0);
    let (Tracked(container_region_perm), container_parent_node) = split_container_page_node_slot(layout.root_ctn, Tracked(container_page_perm));
    let container = Container::new_boot_root(layout.root_ctn, layout.root_prc, owned_pages, container_parent_node);
    let quota_4k = free_4k_pool.length;
    let quota_2m = free_2m_pool.length;
    let quota_1g = free_1g_pool.length;
    proof {
        assert(free_4k_pool.wf() && free_4k_pool.ctn_depth.view() == Some(0) && free_4k_pool.minor.view() == Some(layout.root_ctn)
            && free_2m_pool.wf() && free_2m_pool.ctn_depth.view() == Some(0) && free_2m_pool.minor.view() == Some(layout.root_ctn)
            && free_1g_pool.wf() && free_1g_pool.ctn_depth.view() == Some(0) && free_1g_pool.minor.view() == Some(layout.root_ctn)) by { reveal(boot_page_array_ready); };
        reveal(LinkedList::wf_value_list);
    }
    let allocator_4k = PageAllocator::<ALLOCATOR_SIZE_4K>::new_with_global_pool(layout.root_ctn, 0, free_4k_pool, quota_4k);
    let allocator_2m = PageAllocator::<ALLOCATOR_SIZE_2M>::new_with_global_pool(layout.root_ctn, 0, free_2m_pool, quota_2m);
    let allocator_1g = PageAllocator::<ALLOCATOR_SIZE_1G>::new_with_global_pool(layout.root_ctn, 0, free_1g_pool, quota_1g);
    let tracked cpu_trap_frame = CpuTrapFrameTable::new(Map::tracked_empty());
    let irt_addr = irt_cell_base();
    let irt_base = irt_addr + VTD_TABLE_SIZE;
    assert(VTD_TABLE_SIZE == 4096) by (compute);
    let irt = TokenLock::from_token(irt_cell_init(LockCell::new_unlocked(IommuRootTable::new_disabled(irt_base), (), Ghost(()))));

    let process_rodata = ReadOnlyNode::new(ProcessRO {
        owning_ctn: layout.root_ctn, ctn_depth: 0, parent: None, depth: 0,
        pt_ptr: layout.cpu_pt, cr3: layout.cpu_cr3, iommu_cr3: Some(layout.iommu_l4), it_ptr: Some(layout.it_ptr),
        pcid: 1,
    });
    let process_ghost = ProcessGhost { subtree_set: Ghost(Set::empty()) };
    let container_rodata = ReadOnlyNode::new(ContainerRO {
        parent: None, depth: 0, sched_ptr: layout.sched_ptr, pcid_allc_ptr: layout.pcid_allc_ptr, cpu_set: layout.cpu_set,
        allc_ptr_4k: layout.allc_4k, allc_ptr_2m: layout.allc_2m, allc_ptr_1g: layout.allc_1g,
    });
    let ghost root_threads = Set::<RwLockThreadPtr>::empty().insert(layout.root_thrd);
    let container_ghost = ContainerGhost { subtree_set: Ghost(Set::empty()), owned_prcs: Ghost(Set::empty().insert(layout.root_prc)),
        owned_thrds: Ghost(root_threads), owned_indirect_thrds: Ghost(Set::empty()), owned_edps: Ghost(Set::empty().insert(layout.root_edp)),
    };

    let mut pt_mp = PageTableLockedMap::new_empty();
    let mut it_mp = IommuTableLockedMap::new_empty();
    let mut ctn_mp = ContainerLockedMap::new_empty();
    let mut sched_mp = SchedulerUnLockedMap::new_empty();
    let mut pcid_allc_mp = PcidAllocatorLockedMap::new_empty();
    let mut pcid_counters_mp = PcidCountersUnLockedMap::new_empty();
    let mut cpu_set_mp = CpuSetLockedMap::new_empty();
    let mut prc_mp = ProcessLockedMap::new_empty();
    let mut ep_mp = EndpointLockedMap::new_empty();
    let mut allc_4k_mp = PageAllocatorUnLockedMap::<ALLOCATOR_SIZE_4K>::new_empty();
    let mut allc_2m_mp = PageAllocatorUnLockedMap::<ALLOCATOR_SIZE_2M>::new_empty();
    let mut allc_1g_mp = PageAllocatorUnLockedMap::<ALLOCATOR_SIZE_1G>::new_empty();

    proof {
        assert(vstd::layout::size_of::<PageTableRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<PageTableRwLock>() <= PAGE_SZ_4K) by {
            broadcast use crate::VERUS_layout_of_PageTableRwLock; assert(PAGE_SZ_4K == 4096) by (compute);
        };
    }
    pt_mp.retype_4k_as_unlocked_singleton(layout.cpu_pt, PageTableBigLocked { higher: cpu_pagetable, lower_backup: Ghost(PageTableLower::spec_empty()) }, (), Ghost(()),
        Tracked(cpu_pagetable_page_perm), 0, Ghost(KernelObjId::PageTable(layout.cpu_pt)));
    proof {
        assert(vstd::layout::size_of::<IommuTableRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<IommuTableRwLock>() <= PAGE_SZ_4K) by {
            broadcast use crate::VERUS_layout_of_IommuTableRwLock; assert(PAGE_SZ_4K == 4096) by (compute);
        };
    }
    it_mp.retype_4k_as_unlocked_singleton(layout.it_ptr, iommu_table, (), Ghost(()), Tracked(iommu_table_page_perm), 0, Ghost(KernelObjId::IommuTable(layout.it_ptr)));
    let tracked mut root_retype_lctx = LocalContext::new_bootstrap(0);
    proof { assert(ctn_mp.typed_lock_map_aligned(root_retype_lctx.container_lock_map(), root_retype_lctx.thread_id())) by { reveal(LockedMap::typed_lock_map_aligned); }; }
    let (root_container_lock_perm, Tracked(container_tail_perm)) = container_map_insert_new_2m(
        &mut ctn_mp, layout.root_ctn, container, container_rodata, container_ghost, Tracked(container_region_perm), Tracked(&mut root_retype_lctx));
    ctn_mp.dynamic_wunlock(layout.root_ctn, Tracked(&mut root_retype_lctx), root_container_lock_perm, Ghost(KernelObjId::Container(layout.root_ctn)));
    let tracked boot_lctx = LocalContext::new_bootstrap(0);
    sched_mp.retype_page_to_scheduler_and_insert(layout.sched_ptr, scheduler, Tracked(scheduler_page_perm), Tracked(&boot_lctx));
    let table_perm = pcid_allocator_map_init_boot_2m(&mut pcid_allc_mp, layout.pcid_allc_ptr, pcid_allocator,
        Ghost(pcid_allocator_ghost_initial()), Ghost(layout.root_prc), Tracked(pcid_allocator_page_perm), 0);
    let pcid_counters_table_ptr = pcid_counters_ptr_exec(layout.pcid_allc_ptr);
    pcid_counters_mp.insert_with_perm(pcid_counters_table_ptr, table_perm);
    proof { assert(vstd::layout::size_of::<CpuSetRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<CpuSetRwLock>() <= PAGE_SZ_4K) by { broadcast use crate::VERUS_layout_of_CpuSetRwLock; assert(PAGE_SZ_4K == 4096) by (compute); }; }
    cpu_set_mp.retype_4k_as_unlocked_singleton(layout.cpu_set, cpu_set, (), Ghost(()), Tracked(cpu_set_page_perm), 0, Ghost(KernelObjId::CpuSet(layout.cpu_set)));
    retype_process_region_as_unlocked_singleton(&mut prc_mp, layout.root_prc, process, process_rodata, Ghost(process_ghost), Tracked(process_region_perm), 0);
    proof { assert(vstd::layout::size_of::<EndpointRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<EndpointRwLock>() <= PAGE_SZ_4K) by { broadcast use crate::VERUS_layout_of_EndpointRwLock; assert(PAGE_SZ_4K == 4096) by (compute); }; }
    ep_mp.retype_4k_as_unlocked_singleton(layout.root_edp, endpoint, (), Ghost(()), Tracked(endpoint_page_perm), 0, Ghost(KernelObjId::Endpoint(layout.root_edp)));
    allc_4k_mp.retype_page_to_allocator_and_insert(layout.allc_4k, allocator_4k, Tracked(allocator_4k_page_perm), Tracked(&boot_lctx));
    allc_2m_mp.retype_page_to_allocator_and_insert(layout.allc_2m, allocator_2m, Tracked(allocator_2m_page_perm), Tracked(&boot_lctx));
    allc_1g_mp.retype_page_to_allocator_and_insert(layout.allc_1g, allocator_1g, Tracked(allocator_1g_page_perm), Tracked(&boot_lctx));
    let mut cpu_offline_mp = CpuOfflineFlagsUnLockedMap::new_empty();
    let cpu_offline_flags = CpuOfflineFlags::new_empty(Ghost(layout.root_ctn), Ghost(0usize), Ghost(cpu_offline_flags_ptr(layout.root_ctn)));
    cpu_offline_mp.retype_container_page_tail_and_insert(&ctn_mp, layout.root_ctn, cpu_offline_flags, Tracked(container_tail_perm), Tracked(&boot_lctx));

    let tracked mut pt_lower = Map::<RwLockPageTableRoot, PageTableLower>::tracked_empty();
    proof { pt_lower.tracked_insert(layout.cpu_pt, cpu_pagetable_lower); }
    let dflt_pt = default_pagetable_cell_init(default_pagetable);
    let krnl = KernelK {
        pt_mp, pt_lower: Tracked(pt_lower), it_mp, irt, pg_arr, cpu_arr, pcid_needflush, cpu_offline_mp, cpu_hw_cr3_pcid, cpu_op: Tracked(cpu_op),
        cpu_regs: Tracked(cpu_regs), cpu_trap_frame: Tracked(cpu_trap_frame), cpu_fp: Tracked(cpu_fp), ctn_mp, sched_mp, pcid_allc_mp, pcid_counters_mp, cpu_set_mp,
        prc_mp, thrd_mp, edp_mp: ep_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp, cpu_tlb, iommu_tlb, rt_ctn: layout.root_ctn, dflt_pt, pci_bars,
    };
    proof {
        boot_subsystems_inv_eof(&krnl, layout, kernel_l4_end, *initial_regs, kernel_entries.view(), manifest_4k.view(), pg_arr, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            boot_cpu_page_closure, &free_4k_pool, &free_2m_pool, &free_1g_pool, owned_pages.view(), scheduler_node_addr, process_node_addr);
        boot_memory_management_inv_eof(&krnl, layout, kernel_l4_end, *initial_regs, kernel_entries.view(), manifest_4k.view(), pg_arr, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            boot_cpu_page_closure, &free_4k_pool, &free_2m_pool, &free_1g_pool, owned_pages.view(), scheduler_node_addr, process_node_addr);
        boot_process_management_inv_eof(&krnl, layout, kernel_l4_end, *initial_regs, kernel_entries.view(), manifest_4k.view(), pg_arr, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            boot_cpu_page_closure, &free_4k_pool, &free_2m_pool, &free_1g_pool, owned_pages.view(), scheduler_node_addr, process_node_addr);
        boot_kernel_inv_eof(&krnl, layout, kernel_l4_end, *initial_regs, kernel_entries.view(), manifest_4k.view(), pg_arr, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            boot_cpu_page_closure, &free_4k_pool, &free_2m_pool, &free_1g_pool, owned_pages.view(), scheduler_node_addr, process_node_addr);
    }
    PPtr::<KernelK>::from_usize(layout.kernel_ptr).put(Tracked(&mut kernel_perm), krnl);
    Tracked(kernel_perm)
}
}
