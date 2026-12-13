use vstd::prelude::*;
use vstd::assert_seqs_equal;
use vstd::simple_pptr::*;

mod boot_eof_pages;
mod default_pagetable_cell_t;
mod init_eof;
use default_pagetable_cell_t::default_pagetable_cell_init;
use init_eof::*;

verus! {
use crate::*;

/// The pages the boot glue reserved for the kernel cell and the boot objects. `cpu_pagetable` and `iommu_table` are the lock-root
/// pages of dom0's page table and IOMMU table; `cpu_cr3` and `iommu_l4` are their L4 table pages.
#[derive(Clone, Copy)]
pub struct BootKernelLayout {
    pub kernel_ptr: usize,
    pub root_container: RwLockContainerPtr,
    pub pcid_allocator: RwLockPcidAllocatorPtr,
    pub allocator_4k: RwLockPageAllocatorPtr,
    pub allocator_2m: RwLockPageAllocatorPtr,
    pub allocator_1g: RwLockPageAllocatorPtr,
    pub scheduler: RwLockSchedulerPtr,
    pub cpu_set: RwLockCpuSetPtr,
    pub root_process: RwLockProcessPtr,
    pub cpu_pagetable: RwLockPageTableRoot,
    pub root_thread: RwLockThreadPtr,
    pub root_endpoint: RwLockEndpointPtr,
    pub iommu_table: RwLockPageTableRoot,
    pub iommu_l4: PageMapPtr,
    pub cpu_cr3: PageTableRoot,
}

impl BootKernelLayout {
    /// Every boot object pointer is a valid page pointer (2M-aligned for the root container and the PCID allocator), and
    /// the CPU page table and the IOMMU table are different pages.
    pub open spec fn pointers_wf(&self) -> bool {
        &&& page_ptr_2m_valid(self.root_container)
        &&& page_ptr_2m_valid(self.pcid_allocator)
        &&& page_ptr_valid(self.allocator_4k)
        &&& page_ptr_valid(self.allocator_2m)
        &&& page_ptr_valid(self.allocator_1g)
        &&& page_ptr_valid(self.scheduler)
        &&& page_ptr_valid(self.cpu_set)
        &&& page_ptr_valid(self.root_process)
        &&& page_ptr_valid(self.cpu_pagetable)
        &&& page_ptr_valid(self.root_thread)
        &&& page_ptr_valid(self.root_endpoint)
        &&& page_ptr_valid(self.iommu_table)
        &&& page_ptr_valid(self.iommu_l4)
        &&& page_ptr_valid(self.cpu_cr3)
        &&& self.cpu_pagetable != self.iommu_table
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
            &&& entry.owning_container.view() == root_ctn_ptr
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
        cr3: raw_cr3, pcid: Some(1), kernel_l4_end, l4_table: Tracked(l4_tables), l3_rev_map: Ghost(rev_maps.0), l3_tables: Tracked(l3_tables),
        l2_rev_map: Ghost(rev_maps.1), l2_tables: Tracked(l2_tables), l1_rev_map: Ghost(rev_maps.2), l1_tables: Tracked(l1_tables),
        mapping_4k: Ghost(manifest_4k), mapping_2m: Ghost(Map::empty()), mapping_1g: Ghost(Map::empty()), kernel_entries: Ghost(kernel_entries), proc_ptr: prc_ptr,
    }
}

/// Boot 4K free list: every Free4k page is in it under its node address, and every page in it is a valid Free4k page of
/// the root container.
pub open spec fn boot_free_4k_pool_wf(pg_arr: PageLockedArray, layout: BootKernelLayout, pool: &LinkedList<PagePtr, 233>) -> bool {
    &&& pool.wf()
    &&& pool.view().no_duplicates()
    // The pool belongs to the root container (depth 0).
    &&& pool.container_depth.view() == Some(0)
    &&& pool.minor.view() == Some(layout.root_container)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        index_valid(NUM_PAGES, p_i) && pg_arr.spec_index(p_i).view().view().state is Free4k ==> {
            let page = pg_arr.spec_index(p_i).view().view();
            &&& page.state == PageState::Free4k { allocator_ptr: Ghost(layout.allocator_4k), state: FreePageAllocatorState::GlobalList }
            &&& pool.view().contains(page_index2page_ptr(p_i))
            &&& pool.map().dom().contains(page.free_list_node_storage.addr())
            &&& pool.map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(p_i)
        }
    &&& forall|pg_ptr: PagePtr|
        #![trigger pool.view().contains(pg_ptr)]
        pool.view().contains(pg_ptr) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_valid(pg_ptr)
            &&& page.state == PageState::Free4k { allocator_ptr: Ghost(layout.allocator_4k), state: FreePageAllocatorState::GlobalList }
            &&& page.owning_container == layout.root_container
        }
}

/// Boot 2M free list: every Free2m page is in it under its node address, and every page in it is a valid Free2m page of
/// the root container.
pub open spec fn boot_free_2m_pool_wf(pg_arr: PageLockedArray, layout: BootKernelLayout, pool: &LinkedList<PagePtr, 233>) -> bool {
    &&& pool.wf()
    &&& pool.view().no_duplicates()
    // The pool belongs to the root container (depth 0).
    &&& pool.container_depth.view() == Some(0)
    &&& pool.minor.view() == Some(layout.root_container)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        index_valid(NUM_PAGES, p_i) && pg_arr.spec_index(p_i).view().view().state is Free2m ==> {
            let page = pg_arr.spec_index(p_i).view().view();
            &&& page.state == PageState::Free2m { allocator_ptr: Ghost(layout.allocator_2m), state: FreePageAllocatorState::GlobalList }
            &&& pool.view().contains(page_index2page_ptr(p_i))
            &&& pool.map().dom().contains(page.free_list_node_storage.addr())
            &&& pool.map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(p_i)
        }
    &&& forall|pg_ptr: PagePtr|
        #![trigger pool.view().contains(pg_ptr)]
        pool.view().contains(pg_ptr) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_2m_valid(pg_ptr)
            &&& page.state == PageState::Free2m { allocator_ptr: Ghost(layout.allocator_2m), state: FreePageAllocatorState::GlobalList }
            &&& page.owning_container == layout.root_container
        }
}

/// Boot 1G free list: every Free1g page is in it under its node address, and every page in it is a valid Free1g page of
/// the root container.
pub open spec fn boot_free_1g_pool_wf(pg_arr: PageLockedArray, layout: BootKernelLayout, pool: &LinkedList<PagePtr, 233>) -> bool {
    &&& pool.wf()
    &&& pool.view().no_duplicates()
    // The pool belongs to the root container (depth 0).
    &&& pool.container_depth.view() == Some(0)
    &&& pool.minor.view() == Some(layout.root_container)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        index_valid(NUM_PAGES, p_i) && pg_arr.spec_index(p_i).view().view().state is Free1g ==> {
            let page = pg_arr.spec_index(p_i).view().view();
            &&& page.state == PageState::Free1g { allocator_ptr: Ghost(layout.allocator_1g), state: FreePageAllocatorState::GlobalList }
            &&& pool.view().contains(page_index2page_ptr(p_i))
            &&& pool.map().dom().contains(page.free_list_node_storage.addr())
            &&& pool.map().spec_index(page.free_list_node_storage.addr()) == page_index2page_ptr(p_i)
        }
    &&& forall|pg_ptr: PagePtr|
        #![trigger pool.view().contains(pg_ptr)]
        pool.view().contains(pg_ptr) ==> {
            let page = pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_1g_valid(pg_ptr)
            &&& page.state == PageState::Free1g { allocator_ptr: Ghost(layout.allocator_1g), state: FreePageAllocatorState::GlobalList }
            &&& page.owning_container == layout.root_container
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
    &&& !cpu_page_closure.contains(layout.cpu_pagetable)
    &&& forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().state]
        #![trigger pg_arr.spec_index(p_i).view().view().owning_container]
        index_valid(NUM_PAGES, p_i) ==> {
            let pg_ptr = page_index2page_ptr(p_i);
            let page = pg_arr.spec_index(p_i).view().view();
            let is_cpu_table_page = page.state is Allocated4k && page.state->Allocated4k_state is PageTable && page.state->Allocated4k_state->PageTable_table_type == PT_TYPE;
            let is_iommu_table_page = page.state is Allocated4k && page.state->Allocated4k_state is PageTable && page.state->Allocated4k_state->PageTable_table_type == IOMMU_TYPE;
            &&& !pg_arr.spec_index(p_i).view().locked()
            &&& page.owning_container == layout.root_container
            &&& (page.state matches PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) <==> pg_ptr == layout.root_container
            &&& (page.state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) <==> pg_ptr == layout.pcid_allocator
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) <==> pg_ptr == layout.allocator_4k
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) <==> pg_ptr == layout.allocator_2m
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) <==> pg_ptr == layout.allocator_1g
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) <==> pg_ptr == layout.scheduler
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) <==> pg_ptr == layout.cpu_set
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsProcess }) <==> pg_ptr == layout.root_process
            &&& (page.state == PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: PT_TYPE } }) <==> pg_ptr == layout.cpu_pagetable
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsThread }) <==> pg_ptr == layout.root_thread
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) <==> pg_ptr == layout.root_endpoint
            &&& (page.state == PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: IOMMU_TYPE } }) <==> pg_ptr == layout.iommu_table
            &&& is_cpu_table_page <==> cpu_page_closure.contains(pg_ptr)
            &&& is_cpu_table_page ==> page.state->Allocated4k_state->PageTable_pagetable_root == layout.cpu_pagetable
            &&& is_iommu_table_page <==> pg_ptr == layout.iommu_l4
            &&& is_iommu_table_page ==> page.state->Allocated4k_state->PageTable_pagetable_root == layout.iommu_table
            &&& !(page.state is Owned4k)
            &&& !(page.state is Owned2m)
            &&& !(page.state is Owned1g)
            &&& !(page.state is Mapped2m)
            &&& !(page.state is Mapped1g)
            &&& forall|pt: RwLockPageTableRoot, va: VAddr|
                #![trigger page.mappings().contains((pt, va))]
                page.mappings().contains((pt, va)) <==> {
                    &&& page.state is Mapped4k
                    &&& pt == layout.cpu_pagetable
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
            &&& page.mappings().contains((layout.cpu_pagetable, va))
            &&& page.owning_container == manifest_4k.spec_index(va).owning_container.view()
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
/// present L2 entry, so no L2 entry hides an L1 page, every user root entry
/// that links an L3 page is present, so no root is hidden and no CPU is listed
/// as stale for the whole table, and every L3 entry under a user root entry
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
        pei_valid(kernel_l4_end),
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
        ret.0.proc_ptr == prc_ptr,
        ret.0.kernel_l4_end == kernel_l4_end,
        ret.0.kernel_entries == kernel_entries,
        ret.0.l4_table.view() == l4_tables,
        ret.0.l3_tables.view() == l3_tables,
        ret.1.view().l2_perms.dom() == l2_tables.dom(),
        ret.1.view().l1_rev_map.dom() == l1_tables.dom(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).page_closure() =~= l4_tables.dom() + l3_tables.dom() + l2_tables.dom() + l1_tables.dom(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).mapping_4k() == manifest_4k.view(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).mapping_2m() == Map::<VAddr, MapEntry>::empty(),
        (WholePageTable { higher: ret.0, lower: ret.1.view() }).mapping_1g() == Map::<VAddr, MapEntry>::empty(),
        ret.0.pci.wf(),
        ret.0.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
{
    let higher = PageTableHigher {
        cr3: raw_cr3, pcid: Some(1), kernel_l4_end, l4_table: Tracked(l4_tables), l3_rev_map: Ghost(rev_maps.view().0), l3_tables: Tracked(l3_tables),
        l2_rev_map: Ghost(rev_maps.view().1), mapping_1g: Ghost(Map::empty()), kernel_entries, proc_ptr: prc_ptr, table_stale_cpus: Ghost(Set::empty()),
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
        krnl.ctn_mp.dom() =~= set![layout.root_container],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_processes.view() =~= set![layout.root_process],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view() =~= set![layout.root_thread],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_indirect_threads.view() =~= Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().depth == 0,
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().allocator_ptr_4k == layout.allocator_4k,
        process_effective_quota_4k(krnl.prc_mp.spec_index(layout.root_process)) == 0,
        thread_effective_quota_4k(krnl.thrd_mp.spec_index(layout.root_thread)) == 0,
        krnl.thrd_mp.spec_index(layout.root_thread).view().direct_free_quota_pending_4k.view() == 0,
        krnl.allc_4k_mp.spec_index(layout.allocator_4k).quota.view().view() == krnl.allc_4k_mp.spec_index(layout.allocator_4k).total_free_pages.view(),
    ensures
        container_allocator_quota_sum_4k_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.allc_4k_mp),
{
    let ghost owned_processes = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_processes.view();
    let ghost owned_threads = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view();
    let ghost owned_indirect_threads = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_indirect_threads.view();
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
        singleton_set_implies_set_fold_int_sum_eq_member(owned_processes, layout.root_process, process_value_4k);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thread, thread_value_4k);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thread, direct_pending_value_4k);
        empty_set_implies_set_fold_int_sum_zero(owned_indirect_threads, indirect_pending_value_4k);
    };
    reveal(container_allocator_quota_sum_4k_wf);
}

proof fn boot_layout_implies_container_allocator_quota_sum_2m_wf(krnl: &KernelK, layout: BootKernelLayout)
    requires
        krnl.ctn_mp.dom() =~= set![layout.root_container],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_processes.view() =~= set![layout.root_process],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view() =~= set![layout.root_thread],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_indirect_threads.view() =~= Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().depth == 0,
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().allocator_ptr_2m == layout.allocator_2m,
        process_effective_quota_2m(krnl.prc_mp.spec_index(layout.root_process)) == 0,
        thread_effective_quota_2m(krnl.thrd_mp.spec_index(layout.root_thread)) == 0,
        krnl.thrd_mp.spec_index(layout.root_thread).view().direct_free_quota_pending_2m.view() == 0,
        krnl.allc_2m_mp.spec_index(layout.allocator_2m).quota.view().view() == krnl.allc_2m_mp.spec_index(layout.allocator_2m).total_free_pages.view(),
    ensures
        container_allocator_quota_sum_2m_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.allc_2m_mp),
{
    let ghost owned_processes = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_processes.view();
    let ghost owned_threads = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view();
    let ghost owned_indirect_threads = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_indirect_threads.view();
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
        singleton_set_implies_set_fold_int_sum_eq_member(owned_processes, layout.root_process, process_value_2m);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thread, thread_value_2m);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thread, direct_pending_value_2m);
        empty_set_implies_set_fold_int_sum_zero(owned_indirect_threads, indirect_pending_value_2m);
    };
    reveal(container_allocator_quota_sum_2m_wf);
}

proof fn boot_layout_implies_container_allocator_quota_sum_1g_wf(krnl: &KernelK, layout: BootKernelLayout)
    requires
        krnl.ctn_mp.dom() =~= set![layout.root_container],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_processes.view() =~= set![layout.root_process],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view() =~= set![layout.root_thread],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_indirect_threads.view() =~= Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().depth == 0,
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().allocator_ptr_1g == layout.allocator_1g,
        process_effective_quota_1g(krnl.prc_mp.spec_index(layout.root_process)) == 0,
        thread_effective_quota_1g(krnl.thrd_mp.spec_index(layout.root_thread)) == 0,
        krnl.thrd_mp.spec_index(layout.root_thread).view().direct_free_quota_pending_1g.view() == 0,
        krnl.allc_1g_mp.spec_index(layout.allocator_1g).quota.view().view() == krnl.allc_1g_mp.spec_index(layout.allocator_1g).total_free_pages.view(),
    ensures
        container_allocator_quota_sum_1g_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.allc_1g_mp),
{
    let ghost owned_processes = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_processes.view();
    let ghost owned_threads = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view();
    let ghost owned_indirect_threads = krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_indirect_threads.view();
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
        singleton_set_implies_set_fold_int_sum_eq_member(owned_processes, layout.root_process, process_value_1g);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thread, thread_value_1g);
        singleton_set_implies_set_fold_int_sum_eq_member(owned_threads, layout.root_thread, direct_pending_value_1g);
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
        krnl.ctn_mp.dom() =~= set![layout.root_container],
        krnl.ctn_mp.spec_index(layout.root_container).view().owned_pages.view() =~= all_valid_pages,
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
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view() == (ContainerRO {
            parent: None, depth: 0, scheduler: layout.scheduler, pcid_allocator: layout.pcid_allocator, cpu_set: layout.cpu_set,
            allocator_ptr_4k: layout.allocator_4k, allocator_ptr_2m: layout.allocator_2m, allocator_ptr_1g: layout.allocator_1g,
        }),
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_threads.view() =~= set![layout.root_thread],
        krnl.ctn_mp.spec_index(layout.root_container).view_ghost().owned_endpoints.view() =~= set![layout.root_endpoint],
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
        krnl.prc_mp.dom() =~= set![layout.root_process],
        krnl.prc_mp.spec_index(layout.root_process).view_rodata().view().owning_container == layout.root_container,
        process_pages_wf(krnl.prc_mp, krnl.pg_arr),
        pagetable_pages_wf(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr),
        iommu_table_pages_wf(krnl.it_mp, krnl.pg_arr),
        process_pagetable_wf(krnl.prc_mp, krnl.pt_mp),
        process_iommu_table_wf(krnl.prc_mp, krnl.it_mp),
    ensures
        process_object_pages_owner_wf(krnl.prc_mp, krnl.pt_mp, krnl.it_mp, krnl.pg_arr),
{ reveal(process_object_pages_owner_wf); reveal(boot_page_array_ready); reveal(process_pages_wf); reveal(pagetable_pages_wf); reveal(iommu_table_pages_wf); reveal(process_pagetable_wf); reveal(process_iommu_table_wf); }

proof fn boot_layout_implies_iommu_table_pages_wf(
    krnl: &KernelK, layout: BootKernelLayout, page_array: PageLockedArray, cpu_page_closure: Set<PagePtr>,
    manifest_4k: Map<VAddr, MapEntry>, free_4k_pool: &LinkedList<PagePtr, 233>,
    free_2m_pool: &LinkedList<PagePtr, 233>, free_1g_pool: &LinkedList<PagePtr, 233>,
)
    requires
        krnl.pg_arr == page_array,
        page_ptr_valid(layout.iommu_table),
        page_ptr_valid(layout.iommu_l4),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        krnl.it_mp.dom() =~= set![layout.iommu_table],
        krnl.it_mp.spec_index(layout.iommu_table).view().page_closure() =~= set![layout.iommu_l4],
    ensures
        iommu_table_pages_wf(krnl.it_mp, krnl.pg_arr),
{ reveal(iommu_table_pages_wf); reveal(boot_page_array_ready); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); }

proof fn boot_layout_implies_thread_scheduler_wf(krnl: &KernelK, layout: BootKernelLayout, scheduler_node_addr: usize)
    requires
        krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view().scheduler == layout.scheduler,
        krnl.thrd_mp.dom() =~= set![layout.root_thread],
        krnl.thrd_mp.spec_index(layout.root_thread).view().state == (ThreadState::SCHEDULED { cpu_id: 0 }),
        krnl.thrd_mp.spec_index(layout.root_thread).view().owning_container == layout.root_container,
        krnl.thrd_mp.spec_index(layout.root_thread).view().scheduler_linkedlist_node.addr() == scheduler_node_addr,
        krnl.sched_mp.dom() =~= set![layout.scheduler],
        krnl.sched_mp.spec_index(layout.scheduler).owning_container == layout.root_container,
        forall|cpu_id: CpuId| #![trigger krnl.sched_mp.spec_index(layout.scheduler).shards.spec_index(cpu_id)] index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.sched_mp.spec_index(layout.scheduler).shard(cpu_id).queue.view() == if cpu_id == 0 { seq![layout.root_thread] } else { Seq::<RwLockThreadPtr>::empty() }
            &&& krnl.sched_mp.spec_index(layout.scheduler).shard(cpu_id).queue.map() == if cpu_id == 0 {
                Map::<usize, RwLockThreadPtr>::empty().insert(scheduler_node_addr, layout.root_thread)
            } else { Map::<usize, RwLockThreadPtr>::empty() }
        },
    ensures
        thread_scheduler_wf(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp),
{
    reveal(thread_scheduler_wf);
    let root_queue = krnl.sched_mp.spec_index(layout.scheduler).shard(0).queue;
    assert(root_queue.view().contains(layout.root_thread)) by { root_queue.view().lemma_index_contains(0); };
}

proof fn boot_layout_implies_process_thread_wf(krnl: &KernelK, layout: BootKernelLayout, process_node_addr: usize)
    requires
        krnl.prc_mp.dom() =~= set![layout.root_process],
        !krnl.prc_mp.spec_index(layout.root_process).view().zombie,
        krnl.prc_mp.spec_index(layout.root_process).view().owned_threads.view() =~= seq![layout.root_thread],
        krnl.prc_mp.spec_index(layout.root_process).view().owned_threads.map() =~= Map::<usize, RwLockThreadPtr>::empty().insert(process_node_addr, layout.root_thread),
        krnl.prc_mp.spec_index(layout.root_process).view_rodata().view().owning_container == layout.root_container,
        krnl.prc_mp.spec_index(layout.root_process).view_rodata().view().container_depth == 0,
        krnl.prc_mp.spec_index(layout.root_process).view_rodata().view().depth == 0,
        krnl.prc_mp.spec_index(layout.root_process).view().pagetable == layout.cpu_pagetable,
        krnl.thrd_mp.dom() =~= set![layout.root_thread],
        krnl.thrd_mp.spec_index(layout.root_thread).view().owning_proc == layout.root_process,
        krnl.thrd_mp.spec_index(layout.root_thread).view().owning_container == layout.root_container,
        krnl.thrd_mp.spec_index(layout.root_thread).view().container_depth == 0,
        krnl.thrd_mp.spec_index(layout.root_thread).view().process_depth == 0,
        krnl.thrd_mp.spec_index(layout.root_thread).view().proc_pagetable_ptr == layout.cpu_pagetable,
        krnl.thrd_mp.spec_index(layout.root_thread).view().proc_linkedlist_node.addr() == process_node_addr,
        !krnl.thrd_mp.spec_index(layout.root_thread).view().proc_linkedlist_node.is_init(),
        !krnl.thrd_mp.spec_index(layout.root_thread).being_killed(),
    ensures
        process_thread_wf(krnl.prc_mp, krnl.thrd_mp),
{ reveal(process_thread_wf); krnl.prc_mp.spec_index(layout.root_process).view().owned_threads.view().lemma_index_contains(0); }

/// Operation summary of `finish_init_from_boot`: every field of the kernel object it assembles.
pub open spec fn boot_kernel_state(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    pg_arr: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
) -> bool {
    &&& krnl.rt_ctn == layout.root_container
    &&& krnl.pg_arr == pg_arr
    &&& krnl.pcid_needflush == pcid_needflush
    &&& krnl.cpu_hw_cr3_pcid == cpu_hw_cr3_pcid
    &&& *krnl.dflt_pt == default_pagetable
    // CPUs.
    &&& krnl.cpu_op.view().view() == Seq::new(NUM_CPUS as nat, |i: int| if i == 0 { CpuOpState::Idle } else { CpuOpState::Off })
    &&& forall|cpu_id: CpuId| #![trigger krnl.cpu_op.view().store_buffer(cpu_id)] krnl.cpu_op.view().store_buffer(cpu_id) == Set::<PendingStore>::empty()
    &&& krnl.cpu_regs.view().view().len() == NUM_CPUS
    &&& krnl.cpu_trap_frame.view().view() == Map::<CpuId, TrapFramePerm>::empty()
    &&& krnl.cpu_arr.inv()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_arr.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.cpu_arr.spec_index(cpu_id).view().inv()
            &&& !krnl.cpu_arr.spec_index(cpu_id).view().locked()
            &&& !krnl.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view_ghost() is None
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id)
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container == layout.root_container
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().container_depth == 0
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().state == if cpu_id == 0 { CpuState::Idle } else { CpuState::Off }
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == default_pagetable.view().cr3
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == KERNEL_DEFAULT_PCID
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
    &&& krnl.pt_mp.dom() =~= set![layout.cpu_pagetable]
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).is_init()
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).inv()
    &&& !krnl.pt_mp.spec_index(layout.cpu_pagetable).being_killed()
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).locking_thread() is None
    &&& krnl.pt_lower.view().dom() =~= set![layout.cpu_pagetable]
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).wf()
    &&& forall|p: PageMapPtr, i: L2Index|
        #![trigger whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).lower.l2_locking_thread(p, i)]
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).lower.l2_locking_thread(p, i) is None
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty()
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).lower.hidden_l1_tables_in_locked_windows()
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.cr3 == layout.cpu_cr3
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty()
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.pcid == Some(1usize)
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.pcid_value() == 1
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.proc_ptr == layout.root_process
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.kernel_l4_end == kernel_l4_end
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.kernel_entries.view() == kernel_entries
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).page_closure() =~= cpu_page_closure
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).mapping_4k() == manifest_4k
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).mapping_2m() == Map::<VAddr, MapEntry>::empty()
    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), layout.cpu_pagetable).mapping_1g() == Map::<VAddr, MapEntry>::empty()
    &&& krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty()
    &&& forall|l4i: L4Index|
        #![trigger krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.spec_nonempty_l4(l4i)]
        kernel_l4_end <= l4i
            && pei_valid(l4i)
            && krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.spec_nonempty_l4(l4i) is Some
            ==>
            krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.spec_resolve_mapping_l4(l4i) is Some
    &&& forall|l4i: L4Index, l3i: L3Index|
        #![trigger krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.spec_nonempty_l3(l4i, l3i)]
        kernel_l4_end <= l4i
            && pei_valid(l4i)
            && pei_valid(l3i)
            && krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.spec_nonempty_l3(l4i, l3i) is Some
            ==>
            krnl.pt_mp.spec_index(layout.cpu_pagetable).view().higher.spec_resolve_mapping_l3(l4i, l3i) is Some
    // IOMMU table.
    &&& krnl.it_mp.perms_wf()
    &&& krnl.it_mp.dom() =~= set![layout.iommu_table]
    &&& krnl.it_mp.spec_index(layout.iommu_table).is_init()
    &&& krnl.it_mp.spec_index(layout.iommu_table).inv()
    &&& !krnl.it_mp.spec_index(layout.iommu_table).being_killed()
    &&& krnl.it_mp.spec_index(layout.iommu_table).locking_thread() is None
    &&& krnl.it_mp.spec_index(layout.iommu_table).view().wf()
    &&& krnl.it_mp.spec_index(layout.iommu_table).view().cr3 == layout.iommu_l4
    &&& krnl.it_mp.spec_index(layout.iommu_table).view().did is None
    &&& krnl.it_mp.spec_index(layout.iommu_table).view().is_empty()
    &&& krnl.it_mp.spec_index(layout.iommu_table).view().page_closure() =~= set![layout.iommu_l4]
    &&& krnl.it_mp.spec_index(layout.iommu_table).view().proc_ptr == layout.root_process
    // Root container.
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().uppertree_seq.view() == Seq::<RwLockContainerPtr>::empty()
    &&& !krnl.ctn_mp.spec_index(layout.root_container).view().retire_ready.view()
    &&& !krnl.ctn_mp.spec_index(layout.root_container).view().root_process_removed.view()
    &&& krnl.ctn_mp.perms_wf()
    &&& krnl.ctn_mp.dom() =~= set![layout.root_container]
    &&& krnl.ctn_mp.spec_index(layout.root_container).is_init()
    &&& krnl.ctn_mp.spec_index(layout.root_container).inv()
    &&& !krnl.ctn_mp.spec_index(layout.root_container).being_killed()
    &&& krnl.ctn_mp.spec_index(layout.root_container).locking_thread() is None
    &&& krnl.ctn_mp.spec_index(layout.root_container).control() == LockControl::Clear
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().inv()
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().parent_linkedlist_node.is_init()
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().parent_linkedlist_node.addr() == container_parent_node_addr(layout.root_container)
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().children.view() == Seq::<RwLockContainerPtr>::empty()
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().children.map() == Map::<usize, RwLockContainerPtr>::empty()
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().root_process == layout.root_process
    &&& !krnl.ctn_mp.spec_index(layout.root_container).view().zombie
    &&& krnl.ctn_mp.spec_index(layout.root_container).view().owned_pages.view() == owned_pages
    &&& krnl.ctn_mp.spec_index(layout.root_container).view_rodata().view() == (ContainerRO {
        parent: None, depth: 0, scheduler: layout.scheduler, pcid_allocator: layout.pcid_allocator, cpu_set: layout.cpu_set,
        allocator_ptr_4k: layout.allocator_4k, allocator_ptr_2m: layout.allocator_2m, allocator_ptr_1g: layout.allocator_1g,
    })
    &&& krnl.ctn_mp.spec_index(layout.root_container).view_ghost() == (ContainerGhost { subtree_set: Ghost(Set::empty()), owned_processes: Ghost(Set::empty().insert(layout.root_process)),
        owned_threads: Ghost(Set::empty().insert(layout.root_thread)), owned_indirect_threads: Ghost(Set::empty()), owned_endpoints: Ghost(Set::empty().insert(layout.root_endpoint)),
    })
    // Scheduler.
    &&& krnl.sched_mp.perms_wf()
    &&& krnl.sched_mp.dom() =~= set![layout.scheduler]
    &&& krnl.sched_mp.spec_index(layout.scheduler).inv()
    &&& krnl.sched_mp.spec_index(layout.scheduler).owning_container == layout.root_container
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.sched_mp.spec_index(layout.scheduler).shards.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& !krnl.sched_mp.spec_index(layout.scheduler).shards.spec_index(cpu_id).view().locked()
            &&& krnl.sched_mp.spec_index(layout.scheduler).shard(cpu_id).queue.view() == if cpu_id == 0 { seq![layout.root_thread] } else { Seq::<RwLockThreadPtr>::empty() }
            &&& krnl.sched_mp.spec_index(layout.scheduler).shard(cpu_id).queue.map() == if cpu_id == 0 {
                Map::<usize, RwLockThreadPtr>::empty().insert(scheduler_node_addr, layout.root_thread)
            } else { Map::<usize, RwLockThreadPtr>::empty() }
        }
    // PCID allocator.
    &&& krnl.pcid_allc_mp.perms_wf()
    &&& krnl.pcid_allc_mp.dom() =~= set![layout.pcid_allocator]
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).is_init()
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).inv()
    &&& !krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).being_killed()
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).locking_thread() is None
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view().inv()
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view().owning_container.view() == layout.root_container
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view().container_depth.view() == 0
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view().free_stack.view() == pcid_initial_free_stack()
    &&& forall|pcid: Pcid| #![trigger krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view().free_stack.view().contains(pcid)]
        krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view().free_stack.view().contains(pcid) <==> 2 <= pcid < PCID_MAX
    &&& krnl.pcid_allc_mp.spec_index(layout.pcid_allocator).view_ghost() == pcid_allocator_ghost_with_root(layout.root_process)
    // PCID counter table.
    &&& krnl.pcid_cnt_mp.dom() =~= set![pcid_counters_ptr(layout.pcid_allocator)]
    &&& krnl.pcid_cnt_mp.spec_index(pcid_counters_ptr(layout.pcid_allocator)).addr() == pcid_counters_ptr(layout.pcid_allocator)
    &&& krnl.pcid_cnt_mp.spec_index(pcid_counters_ptr(layout.pcid_allocator)).backing_allocator() == layout.pcid_allocator
    &&& krnl.pcid_cnt_mp.spec_index(pcid_counters_ptr(layout.pcid_allocator)).inv()
    &&& krnl.pcid_cnt_mp.spec_index(pcid_counters_ptr(layout.pcid_allocator)).initially_unlocked_with_root(layout.root_process)
    &&& krnl.pcid_cnt_mp.spec_index(pcid_counters_ptr(layout.pcid_allocator)).owning_container.view() == layout.root_container
    &&& krnl.pcid_cnt_mp.spec_index(pcid_counters_ptr(layout.pcid_allocator)).container_depth.view() == 0
    // CPU set.
    &&& krnl.cpu_set_mp.perms_wf()
    &&& krnl.cpu_set_mp.dom() =~= set![layout.cpu_set]
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).is_init()
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).inv()
    &&& !krnl.cpu_set_mp.spec_index(layout.cpu_set).being_killed()
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).locking_thread() is None
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).view().inv()
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owning_container.view() == layout.root_container
    &&& krnl.cpu_set_mp.spec_index(layout.cpu_set).view().container_depth.view() == 0
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.view().contains(cpu_id)]
        krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.view().contains(cpu_id) <==> index_valid(NUM_CPUS, cpu_id)
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.off_view().contains(cpu_id)]
        krnl.cpu_set_mp.spec_index(layout.cpu_set).view().owned_cpus.off_view().contains(cpu_id) <==> index_valid(NUM_CPUS, cpu_id) && cpu_id != 0
    // Root process.
    &&& krnl.prc_mp.perms_wf()
    &&& krnl.prc_mp.dom() =~= set![layout.root_process]
    &&& krnl.prc_mp.spec_index(layout.root_process).is_init()
    &&& krnl.prc_mp.spec_index(layout.root_process).inv()
    &&& !krnl.prc_mp.spec_index(layout.root_process).being_killed()
    &&& krnl.prc_mp.spec_index(layout.root_process).locking_thread() is None
    &&& krnl.prc_mp.spec_index(layout.root_process).view().inv()
    &&& !krnl.prc_mp.spec_index(layout.root_process).view().zombie
    &&& krnl.prc_mp.spec_index(layout.root_process).view().uppertree_seq.view() == Seq::<RwLockProcessPtr>::empty()
    &&& krnl.prc_mp.spec_index(layout.root_process).view().state.view() is Running
    &&& krnl.prc_mp.spec_index(layout.root_process).view().pcid == 1
    &&& krnl.prc_mp.spec_index(layout.root_process).view().pagetable == layout.cpu_pagetable
    &&& krnl.prc_mp.spec_index(layout.root_process).view().iommu_table == Some(layout.iommu_table)
    &&& krnl.prc_mp.spec_index(layout.root_process).view().quota_4k == 0
    &&& krnl.prc_mp.spec_index(layout.root_process).view().quota_2m == 0
    &&& krnl.prc_mp.spec_index(layout.root_process).view().quota_1g == 0
    &&& krnl.prc_mp.spec_index(layout.root_process).view().parent_linkedlist_node.is_init()
    &&& krnl.prc_mp.spec_index(layout.root_process).view().parent_linkedlist_node.addr() == process_parent_node_addr(layout.root_process)
    &&& krnl.prc_mp.spec_index(layout.root_process).view().children.view() == Seq::<RwLockProcessPtr>::empty()
    &&& krnl.prc_mp.spec_index(layout.root_process).view().owned_threads.view() =~= seq![layout.root_thread]
    &&& krnl.prc_mp.spec_index(layout.root_process).view().owned_threads.map() =~= Map::<usize, RwLockThreadPtr>::empty().insert(process_node_addr, layout.root_thread)
    &&& krnl.prc_mp.spec_index(layout.root_process).view_rodata().view() == (ProcessRO {
        owning_container: layout.root_container, container_depth: 0, parent: None, depth: 0, pagetable: layout.cpu_pagetable, cr3: layout.cpu_cr3,
        iommu_cr3: Some(layout.iommu_l4), iommu_table_ptr: Some(layout.iommu_table), pcid: 1,
    })
    &&& krnl.prc_mp.spec_index(layout.root_process).view_ghost() == (ProcessGhost { subtree_set: Ghost(Set::empty()) })
    // Root thread.
    &&& krnl.thrd_mp.perms_wf()
    &&& krnl.thrd_mp.dom() =~= set![layout.root_thread]
    &&& krnl.thrd_mp.spec_index(layout.root_thread).is_init()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).inv()
    &&& !krnl.thrd_mp.spec_index(layout.root_thread).being_killed()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).locking_thread() is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().state == (ThreadState::SCHEDULED { cpu_id: 0 })
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().last_cpu == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().owning_container == layout.root_container
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().container_depth == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().owning_proc == layout.root_process
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().process_depth == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().proc_pagetable_ptr == layout.cpu_pagetable
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().upper_container_seq.view() == Seq::<RwLockContainerPtr>::empty()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().endpoint_descriptors.spec_index(0) == Some(layout.root_endpoint)
    &&& forall|edp_idx: EndpointIdx|
        #![trigger krnl.thrd_mp.spec_index(layout.root_thread).view().endpoint_descriptors.spec_index(edp_idx)]
        edp_idx_valid(edp_idx)
            && edp_idx != 0
            ==>
            krnl.thrd_mp.spec_index(layout.root_thread).view().endpoint_descriptors.spec_index(edp_idx) is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().ipc_payload is Empty
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().error_code is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().caller is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().callee is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().trap_frame.view() == Some(initial_regs)
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().blocking_endpoint_ptr is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().blocking_endpoint_index is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().free_quota_pending_empty()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().syscall_progress.view() is None
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().reserved_pcid.view() is None
    &&& !krnl.thrd_mp.spec_index(layout.root_thread).view().exited.view()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().temp_alloc_empty()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().quota_4k == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().quota_2m == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().quota_1g == 0
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().endpoint_linkedlist_node.is_init()
    &&& !krnl.thrd_mp.spec_index(layout.root_thread).view().scheduler_linkedlist_node.is_init()
    &&& !krnl.thrd_mp.spec_index(layout.root_thread).view().proc_linkedlist_node.is_init()
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().scheduler_linkedlist_node.addr() == scheduler_node_addr
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().proc_linkedlist_node.addr() == process_node_addr
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().scheduler_linkedlist_node.addr() == thread_scheduler_node_addr(layout.root_thread)
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().proc_linkedlist_node.addr() == thread_process_node_addr(layout.root_thread)
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().endpoint_linkedlist_node.addr() == thread_endpoint_node_addr(layout.root_thread)
    &&& krnl.thrd_mp.spec_index(layout.root_thread).view().trap_frame.addr() == thread_trap_frame_addr(layout.root_thread)
    // Root endpoint.
    &&& krnl.ep_mp.perms_wf()
    &&& krnl.ep_mp.dom() =~= set![layout.root_endpoint]
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).is_init()
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).inv()
    &&& !krnl.ep_mp.spec_index(layout.root_endpoint).being_killed()
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).locking_thread() is None
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().inv()
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().queue.view() == Seq::<RwLockThreadPtr>::empty()
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().queue.map() == Map::<usize, RwLockThreadPtr>::empty()
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().queue.container_depth.view() == Some(0)
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().queue.lock_minor() == seq![layout.root_endpoint]
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().queue_state is RECEIVE
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().rf_counter == 1
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().owning_threads.view() =~= set![(layout.root_thread, 0usize)]
    &&& krnl.ep_mp.spec_index(layout.root_endpoint).view().owning_container == layout.root_container
    // Page allocators.
    &&& krnl.allc_4k_mp.perms_wf()
    &&& krnl.allc_4k_mp.dom() =~= set![layout.allocator_4k]
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).inv()
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).owning_container == layout.root_container
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).total_free_pages.view() == free_4k_pool.view().len()
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).quota.view().view() == free_4k_pool.view().len()
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).quota.view().container_depth == 0
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).quota.view().lock_minor() == seq![layout.root_container]
    &&& !krnl.allc_4k_mp.spec_index(layout.allocator_4k).quota.locked()
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).global_pool.view().view() == free_4k_pool.view()
    &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).global_pool.view().map() == free_4k_pool.map()
    &&& !krnl.allc_4k_mp.spec_index(layout.allocator_4k).global_pool.locked()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.allc_4k_mp.spec_index(layout.allocator_4k).cpu_caches.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.view() == Seq::<PagePtr>::empty()
            &&& krnl.allc_4k_mp.spec_index(layout.allocator_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.map() == Map::<usize, PagePtr>::empty()
            &&& !krnl.allc_4k_mp.spec_index(layout.allocator_4k).cpu_caches.spec_index(cpu_id).view().locked()
        }
    &&& krnl.allc_2m_mp.perms_wf()
    &&& krnl.allc_2m_mp.dom() =~= set![layout.allocator_2m]
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).inv()
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).owning_container == layout.root_container
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).total_free_pages.view() == free_2m_pool.view().len()
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).quota.view().view() == free_2m_pool.view().len()
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).quota.view().container_depth == 0
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).quota.view().lock_minor() == seq![layout.root_container]
    &&& !krnl.allc_2m_mp.spec_index(layout.allocator_2m).quota.locked()
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).global_pool.view().view() == free_2m_pool.view()
    &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).global_pool.view().map() == free_2m_pool.map()
    &&& !krnl.allc_2m_mp.spec_index(layout.allocator_2m).global_pool.locked()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.allc_2m_mp.spec_index(layout.allocator_2m).cpu_caches.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.view() == Seq::<PagePtr>::empty()
            &&& krnl.allc_2m_mp.spec_index(layout.allocator_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.map() == Map::<usize, PagePtr>::empty()
            &&& !krnl.allc_2m_mp.spec_index(layout.allocator_2m).cpu_caches.spec_index(cpu_id).view().locked()
        }
    &&& krnl.allc_1g_mp.perms_wf()
    &&& krnl.allc_1g_mp.dom() =~= set![layout.allocator_1g]
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).inv()
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).owning_container == layout.root_container
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).total_free_pages.view() == free_1g_pool.view().len()
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).quota.view().view() == free_1g_pool.view().len()
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).quota.view().container_depth == 0
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).quota.view().lock_minor() == seq![layout.root_container]
    &&& !krnl.allc_1g_mp.spec_index(layout.allocator_1g).quota.locked()
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).global_pool.view().view() == free_1g_pool.view()
    &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).global_pool.view().map() == free_1g_pool.map()
    &&& !krnl.allc_1g_mp.spec_index(layout.allocator_1g).global_pool.locked()
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.allc_1g_mp.spec_index(layout.allocator_1g).cpu_caches.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).cpu_caches.spec_index(cpu_id).view().view().linked_list.view() == Seq::<PagePtr>::empty()
            &&& krnl.allc_1g_mp.spec_index(layout.allocator_1g).cpu_caches.spec_index(cpu_id).view().view().linked_list.map() == Map::<usize, PagePtr>::empty()
            &&& !krnl.allc_1g_mp.spec_index(layout.allocator_1g).cpu_caches.spec_index(cpu_id).view().locked()
        }
    // CPU offline flags.
    &&& krnl.cpu_offline_mp.perms_wf()
    &&& krnl.cpu_offline_mp.dom() =~= set![cpu_offline_flags_ptr(layout.root_container)]
    &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).inv()
    &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).owning_container.view() == layout.root_container
    &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).container_depth.view() == 0
    &&& forall|cpu_id: CpuId|
        #![trigger krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).flags.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& !krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).flags.spec_index(cpu_id).view().locked()
            &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).flags.spec_index(cpu_id).view().view().index() == (cpu_offline_flags_ptr(layout.root_container), cpu_id)
            &&& !krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(layout.root_container)).flags.spec_index(cpu_id).view().view().requested
        }
}

/// Builds the kernel state from what the boot glue prepared and initializes the cell at `layout.kernel_ptr` with it: the result
/// satisfies the kernel invariant and holds exactly the root container, root process, root thread, root endpoint, dom0's page table
/// and its IOMMU table.
pub fn finish_init_from_boot(
    layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: &Registers, pg_arr: PageLockedArray, pcid_needflush: PcidNeedFlushArray,
    cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>, cpu_arr: CpuLockedArray, cpu_tlb: CpuTLB, iommu_tlb: IommuTLB,
    Tracked(cpu_op): Tracked<CpuOpArray>, Tracked(cpu_regs): Tracked<CpuRegsArray>, free_4k_pool: LinkedList<PagePtr, 233>,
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
        boot_dom0_manifest_wf(manifest_4k.view(), layout.root_container),
        boot_dom0_pagetable_model(layout.cpu_cr3, layout.root_process, kernel_l4_end, kernel_entries.view(), manifest_4k.view(), cpu_l4_tables, cpu_l3_tables, cpu_l2_tables, cpu_l1_tables, cpu_rev_maps.view()).wf(),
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
                &&& cpu_arr.spec_index(cpu_id).view().view().view().owning_container == layout.root_container
                &&& cpu_arr.spec_index(cpu_id).view().view().view().container_depth == 0
                &&& cpu_arr.spec_index(cpu_id).view().view().view().state == if cpu_id == 0 { CpuState::Idle } else { CpuState::Off }
                &&& cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == default_pagetable.view().cr3
                &&& cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == KERNEL_DEFAULT_PCID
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
        cpu_regs.view() == Seq::new(NUM_CPUS as nat, |i: int| *initial_regs),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.view().contains(pg_ptr)] owned_pages.view().contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        container_page_perm.is_init(),
        container_page_perm.addr() == layout.root_container,
        pcid_allocator_page_perm.is_init(),
        pcid_allocator_page_perm.addr() == layout.pcid_allocator,
        allocator_4k_page_perm.is_init(),
        allocator_4k_page_perm.addr() == layout.allocator_4k,
        allocator_2m_page_perm.is_init(),
        allocator_2m_page_perm.addr() == layout.allocator_2m,
        allocator_1g_page_perm.is_init(),
        allocator_1g_page_perm.addr() == layout.allocator_1g,
        scheduler_page_perm.is_init(),
        scheduler_page_perm.addr() == layout.scheduler,
        cpu_set_page_perm.is_init(),
        cpu_set_page_perm.addr() == layout.cpu_set,
        process_page_perm.is_init(),
        process_page_perm.addr() == layout.root_process,
        cpu_pagetable_page_perm.is_init(),
        cpu_pagetable_page_perm.addr() == layout.cpu_pagetable,
        thread_page_perm.is_init(),
        thread_page_perm.addr() == layout.root_thread,
        endpoint_page_perm.is_init(),
        endpoint_page_perm.addr() == layout.root_endpoint,
        iommu_table_page_perm.is_init(),
        iommu_table_page_perm.addr() == layout.iommu_table,
        iommu_l4_page_perm.is_init(),
        iommu_l4_page_perm.addr() == layout.iommu_l4,
    ensures
        ret.view().addr() == layout.kernel_ptr,
        ret.view().is_init(),
        ret.view().value().inv(),
        ret.view().value().rt_ctn == layout.root_container,
        ret.view().value().ctn_mp.dom() =~= set![layout.root_container],
        ret.view().value().prc_mp.dom() =~= set![layout.root_process],
        ret.view().value().thrd_mp.dom() =~= set![layout.root_thread],
        ret.view().value().ep_mp.dom() =~= set![layout.root_endpoint],
        ret.view().value().pt_mp.dom() =~= set![layout.cpu_pagetable],
        ret.view().value().it_mp.dom() =~= set![layout.iommu_table],
{
    let tracked mut kernel_perm = kernel_perm;
    let ghost boot_cpu_page_closure = cpu_l4_tables.dom() + cpu_l3_tables.dom() + cpu_l2_tables.dom() + cpu_l1_tables.dom();
    let (cpu_pagetable, Tracked(cpu_pagetable_lower)) = adopt_boot_dom0_pagetable(
        layout.cpu_cr3, layout.cpu_pagetable, layout.root_process, kernel_l4_end, kernel_entries, manifest_4k, layout.root_container, cpu_rev_maps,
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
    let iommu_table = IommuTable::new(iommu_l4, Tracked(iommu_l4_perm), layout.root_process);
    let (Tracked(thread_region_perm), thread_sched_node, thread_proc_node, thread_endpoint_node, thread_trap_frame, thread_frame) = split_thread_page_node_slots(layout.root_thread, Tracked(thread_page_perm));
    let thread = Thread::new_boot_root(layout.root_container, layout.root_process, layout.cpu_pagetable, layout.root_endpoint, thread_sched_node, thread_proc_node, thread_endpoint_node, thread_trap_frame);
    let mut thrd_mp = ThreadLockedMap::new_empty();
    let (scheduler_node_addr, scheduler_node_perm, process_node_addr, process_node_perm) = retype_boot_root_thread(&mut thrd_mp, layout.root_thread, thread, initial_regs, Tracked(thread_region_perm), thread_frame);
    let (Tracked(process_region_perm), process_parent_node) = split_process_page_node_slot(layout.root_process, Tracked(process_page_perm));
    let process = Process::new_boot_root(process_parent_node, layout.cpu_pagetable, layout.iommu_table, layout.root_thread, process_node_addr, process_node_perm);
    let scheduler = Scheduler::new_boot_root(layout.root_container, layout.root_thread, scheduler_node_addr, scheduler_node_perm);
    let endpoint = Endpoint::new_root(layout.root_endpoint, layout.root_container, layout.root_thread);
    let cpu_set = CpuSet::new_root(layout.root_container);
    let pcid_allocator = PcidAllocator::new_empty(layout.root_container, 0);
    let (Tracked(container_region_perm), container_parent_node) = split_container_page_node_slot(layout.root_container, Tracked(container_page_perm));
    let container = Container::new_boot_root(layout.root_container, layout.root_process, owned_pages, container_parent_node);
    let quota_4k = free_4k_pool.length;
    let quota_2m = free_2m_pool.length;
    let quota_1g = free_1g_pool.length;
    proof {
        assert(free_4k_pool.wf() && free_4k_pool.container_depth.view() == Some(0) && free_4k_pool.minor.view() == Some(layout.root_container)
            && free_2m_pool.wf() && free_2m_pool.container_depth.view() == Some(0) && free_2m_pool.minor.view() == Some(layout.root_container)
            && free_1g_pool.wf() && free_1g_pool.container_depth.view() == Some(0) && free_1g_pool.minor.view() == Some(layout.root_container)) by { reveal(boot_page_array_ready); };
        reveal(LinkedList::wf_value_list);
    }
    let allocator_4k = PageAllocator::<ALLOCATOR_SIZE_4K>::new_with_global_pool(layout.root_container, 0, free_4k_pool, quota_4k);
    let allocator_2m = PageAllocator::<ALLOCATOR_SIZE_2M>::new_with_global_pool(layout.root_container, 0, free_2m_pool, quota_2m);
    let allocator_1g = PageAllocator::<ALLOCATOR_SIZE_1G>::new_with_global_pool(layout.root_container, 0, free_1g_pool, quota_1g);
    let tracked cpu_trap_frame = CpuTrapFrameTable::new(Map::tracked_empty());
    let irt_addr = irt_cell_base();
    let irt_base = irt_addr + VTD_TABLE_SIZE;
    assert(VTD_TABLE_SIZE == 4096) by (compute);
    let irt = TokenLock::from_token(irt_cell_init(LockCell::new_unlocked(IommuRootTable::new_disabled(irt_base), (), Ghost(()))));

    let process_rodata = ReadOnlyNode::new(ProcessRO {
        owning_container: layout.root_container, container_depth: 0, parent: None, depth: 0,
        pagetable: layout.cpu_pagetable, cr3: layout.cpu_cr3, iommu_cr3: Some(layout.iommu_l4), iommu_table_ptr: Some(layout.iommu_table),
        pcid: 1,
    });
    let process_ghost = ProcessGhost { subtree_set: Ghost(Set::empty()) };
    let container_rodata = ReadOnlyNode::new(ContainerRO {
        parent: None, depth: 0, scheduler: layout.scheduler, pcid_allocator: layout.pcid_allocator, cpu_set: layout.cpu_set,
        allocator_ptr_4k: layout.allocator_4k, allocator_ptr_2m: layout.allocator_2m, allocator_ptr_1g: layout.allocator_1g,
    });
    let ghost root_threads = Set::<RwLockThreadPtr>::empty().insert(layout.root_thread);
    let container_ghost = ContainerGhost { subtree_set: Ghost(Set::empty()), owned_processes: Ghost(Set::empty().insert(layout.root_process)),
        owned_threads: Ghost(root_threads), owned_indirect_threads: Ghost(Set::empty()), owned_endpoints: Ghost(Set::empty().insert(layout.root_endpoint)),
    };

    let mut pt_mp = PageTableLockedMap::new_empty();
    let mut it_mp = IommuTableLockedMap::new_empty();
    let mut ctn_mp = ContainerLockedMap::new_empty();
    let mut sched_mp = SchedulerUnLockedMap::new_empty();
    let mut pcid_allc_mp = PcidAllocatorLockedMap::new_empty();
    let mut pcid_cnt_mp = PcidCountersUnLockedMap::new_empty();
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
    pt_mp.retype_4k_as_unlocked_singleton(layout.cpu_pagetable, PageTableBigLocked { higher: cpu_pagetable, lower_backup: Ghost(PageTableLower::spec_empty()) }, (), Ghost(()),
        Tracked(cpu_pagetable_page_perm), 0, Ghost(KernelObjId::PageTable(layout.cpu_pagetable)));
    proof {
        assert(vstd::layout::size_of::<IommuTableRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<IommuTableRwLock>() <= PAGE_SZ_4K) by {
            broadcast use crate::VERUS_layout_of_IommuTableRwLock; assert(PAGE_SZ_4K == 4096) by (compute);
        };
    }
    it_mp.retype_4k_as_unlocked_singleton(layout.iommu_table, iommu_table, (), Ghost(()), Tracked(iommu_table_page_perm), 0, Ghost(KernelObjId::IommuTable(layout.iommu_table)));
    let tracked mut root_retype_lctx = LocalContext::new_bootstrap(0);
    proof { assert(ctn_mp.typed_lock_map_aligned(root_retype_lctx.container_lock_map(), root_retype_lctx.thread_id())) by { reveal(LockedMap::typed_lock_map_aligned); }; }
    let (root_container_lock_perm, Tracked(container_tail_perm)) = container_map_insert_new_2m(
        &mut ctn_mp, layout.root_container, container, container_rodata, container_ghost, Tracked(container_region_perm), Tracked(&mut root_retype_lctx));
    ctn_mp.dynamic_wunlock(layout.root_container, Tracked(&mut root_retype_lctx), root_container_lock_perm, Ghost(KernelObjId::Container(layout.root_container)));
    let tracked boot_lctx = LocalContext::new_bootstrap(0);
    sched_mp.retype_page_to_scheduler_and_insert(layout.scheduler, scheduler, Tracked(scheduler_page_perm), Tracked(&boot_lctx));
    let table_perm = pcid_allocator_map_init_boot_2m(&mut pcid_allc_mp, layout.pcid_allocator, pcid_allocator,
        Ghost(pcid_allocator_ghost_with_root(layout.root_process)), Ghost(layout.root_process), Tracked(pcid_allocator_page_perm), 0);
    let table_ptr = pcid_counters_ptr_exec(layout.pcid_allocator);
    pcid_cnt_mp.insert_with_perm(table_ptr, table_perm);
    proof { assert(vstd::layout::size_of::<CpuSetRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<CpuSetRwLock>() <= PAGE_SZ_4K) by { broadcast use crate::VERUS_layout_of_CpuSetRwLock; assert(PAGE_SZ_4K == 4096) by (compute); }; }
    cpu_set_mp.retype_4k_as_unlocked_singleton(layout.cpu_set, cpu_set, (), Ghost(()), Tracked(cpu_set_page_perm), 0, Ghost(KernelObjId::CpuSet(layout.cpu_set)));
    retype_process_region_as_unlocked_singleton(&mut prc_mp, layout.root_process, process, process_rodata, Ghost(process_ghost), Tracked(process_region_perm), 0);
    proof { assert(vstd::layout::size_of::<EndpointRwLock>() <= PAGE_SZ_4K && vstd::layout::align_of::<EndpointRwLock>() <= PAGE_SZ_4K) by { broadcast use crate::VERUS_layout_of_EndpointRwLock; assert(PAGE_SZ_4K == 4096) by (compute); }; }
    ep_mp.retype_4k_as_unlocked_singleton(layout.root_endpoint, endpoint, (), Ghost(()), Tracked(endpoint_page_perm), 0, Ghost(KernelObjId::Endpoint(layout.root_endpoint)));
    allc_4k_mp.retype_page_to_allocator_and_insert(layout.allocator_4k, allocator_4k, Tracked(allocator_4k_page_perm), Tracked(&boot_lctx));
    allc_2m_mp.retype_page_to_allocator_and_insert(layout.allocator_2m, allocator_2m, Tracked(allocator_2m_page_perm), Tracked(&boot_lctx));
    allc_1g_mp.retype_page_to_allocator_and_insert(layout.allocator_1g, allocator_1g, Tracked(allocator_1g_page_perm), Tracked(&boot_lctx));
    let mut cpu_offline_mp = CpuOfflineFlagsUnLockedMap::new_empty();
    let cpu_offline_flags = CpuOfflineFlags::new_empty(Ghost(layout.root_container), Ghost(0usize), Ghost(cpu_offline_flags_ptr(layout.root_container)));
    cpu_offline_mp.retype_container_page_tail_and_insert(&ctn_mp, layout.root_container, cpu_offline_flags, Tracked(container_tail_perm), Tracked(&boot_lctx));

    let tracked mut pt_lower = Map::<RwLockPageTableRoot, PageTableLower>::tracked_empty();
    proof { pt_lower.tracked_insert(layout.cpu_pagetable, cpu_pagetable_lower); }
    let dflt_pt = default_pagetable_cell_init(default_pagetable);
    let krnl = KernelK {
        pt_mp, pt_lower: Tracked(pt_lower), it_mp, irt, pg_arr, cpu_arr, pcid_needflush, cpu_offline_mp, cpu_hw_cr3_pcid, cpu_op: Tracked(cpu_op),
        cpu_regs: Tracked(cpu_regs), cpu_trap_frame: Tracked(cpu_trap_frame), ctn_mp, sched_mp, pcid_allc_mp, pcid_cnt_mp, cpu_set_mp,
        prc_mp, thrd_mp, ep_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp, cpu_tlb, iommu_tlb, rt_ctn: layout.root_container, dflt_pt, pci_bars,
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
