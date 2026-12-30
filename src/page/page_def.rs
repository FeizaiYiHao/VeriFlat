// Module group: `page_def`, `page_remove_4k`, `page_remove_2m`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::simple_pptr::*;
use crate::define::*;
use crate::primitive::*;
use crate::{va_4k_valid, va_2m_valid, va_1g_valid, *};
#[cfg(verus_keep_ghost)]
use crate::{iova_4k_valid, iova_2m_valid, iova_1g_valid};
use crate::locks::*;
use crate::linkedlist::*;

// ---- page_def.rs ----
verus! {
pub struct Page {
    pub addr: PagePtr,
    pub state: PageState,
    pub ref_count: usize,
    pub owning_ctn: RwLockContainerPtr,
    /// Reverse map of the page tables that map this page, keyed by VA.
    pub mappings: Ghost<Set<(RwLockPageTableRoot, VAddr)>>,
    /// Reverse map of the IOMMU tables that map this page, keyed by IOVA; `ref_count` counts both reverse maps.
    pub iommu_mappings: Ghost<Set<(RwLockPageTableRoot, VAddr)>>,
    /// The page's free-list node: held here unless the page is free and the node is linked into a pool or cache.
    pub free_list_node_storage: ExternalNode<PageIndex>,
    /// The next page of a syscall-local staging chain, meaningful only until an owned page is published.
    pub free_list: RwLockContainerPtr,

    /// Tracked ownership of the physical memory backing this page. Ordinary
    /// Free, Owned, and Mapped pages retain this permission; retyping the
    /// page as a kernel object consumes it.
    pub perm_4k: Tracked<Option<PagePerm4k>>,
    pub perm_2m: Tracked<Option<PagePerm2m>>,
    pub perm_1g: Tracked<Option<PagePerm1g>>,
}

impl Page {
    pub open spec fn mappings(&self) -> Set<(RwLockPageTableRoot, VAddr)> { self.mappings.view() }
    pub open spec fn iommu_mappings(&self) -> Set<(RwLockPageTableRoot, VAddr)> { self.iommu_mappings.view() }

    /// The reference count counts both reverse maps.
    pub open spec fn ref_count_inv(&self) -> bool {
        &&& self.ref_count == self.mappings.view().len() + self.iommu_mappings.view().len()
    }

    /// A mapped page has a nonzero reference count; every other page has none.
    pub open spec fn ref_count_nonzero_iff_mapped(&self) -> bool {
        &&& match self.state {
            PageState::Mapped4k | PageState::Mapped2m | PageState::Mapped1g => { self.ref_count != 0 },
            _ => { self.ref_count == 0 }
        }
    }

    /// A page in a per-cpu cache names a valid cpu.
    pub open spec fn free_cache_cpu_valid(&self) -> bool {
        &&& match self.state {
            PageState::Free4k { state: FreePageAllocatorState::PerCpuCache { cpu_id }, .. }
            | PageState::Free2m { state: FreePageAllocatorState::PerCpuCache { cpu_id }, .. }
            | PageState::Free1g { state: FreePageAllocatorState::PerCpuCache { cpu_id }, .. } => { index_valid(NUM_CPUS, cpu_id) }
            _ => true,
        }
    }

    /// Contents ownership exists while an ordinary page is Free, Owned, or
    /// Mapped. Retyping the page as a kernel object consumes the permission.
    pub open spec fn perm_inv(&self) -> bool {
        let perm_4k = self.perm_4k.view();
        let perm_2m = self.perm_2m.view();
        let perm_1g = self.perm_1g.view();
        &&& match self.state {
            PageState::Free4k { .. } | PageState::Owned4k { .. } | PageState::Mapped4k => perm_4k.is_some(),
            _ => perm_4k.is_none(),
        }
        &&& match self.state {
            PageState::Free2m { .. } | PageState::Owned2m { .. } | PageState::Mapped2m => perm_2m.is_some(),
            _ => perm_2m.is_none(),
        }
        &&& match self.state {
            PageState::Free1g { .. } | PageState::Owned1g { .. } | PageState::Mapped1g => perm_1g.is_some(),
            _ => perm_1g.is_none(),
        }
        // A present perm is initialized.
        &&& perm_4k.is_some() ==> perm_4k->Some_0.is_init()
        &&& perm_2m.is_some() ==> perm_2m->Some_0.is_init()
        &&& perm_1g.is_some() ==> perm_1g->Some_0.is_init()
        // The perm's address matches this page's address.
        &&& perm_4k.is_some() ==> perm_4k->Some_0.addr() == self.addr
        &&& perm_2m.is_some() ==> perm_2m->Some_0.addr() == self.addr
        &&& perm_1g.is_some() ==> perm_1g->Some_0.addr() == self.addr
    }

    /// A free page's node is linked in its free list; every other page holds its node.
    pub open spec fn node_storage_inv(&self) -> bool {
        &&& match self.state {
            PageState::Free4k { .. } | PageState::Free2m { .. } | PageState::Free1g { .. } => { !self.free_list_node_storage.is_init() },
            _ => { self.free_list_node_storage.is_init() }
        }
    }

    /// Every VA and IOVA in the page's mappings is aligned to the page's mapped size.
    #[verifier::opaque]
    pub open spec fn mappings_va_valid(&self) -> bool {
        &&& forall|pt: RwLockPageTableRoot, va: VAddr|
            self.state is Mapped4k && self.mappings().contains((pt, va)) ==> va_4k_valid(va)
        &&& forall|pt: RwLockPageTableRoot, va: VAddr|
            self.state is Mapped2m && self.mappings().contains((pt, va)) ==> va_2m_valid(va)
        &&& forall|pt: RwLockPageTableRoot, va: VAddr|
            self.state is Mapped1g && self.mappings().contains((pt, va)) ==> va_1g_valid(va)
        &&& forall|it: RwLockPageTableRoot, iova: VAddr|
            self.state is Mapped4k && self.iommu_mappings().contains((it, iova)) ==> iova_4k_valid(iova)
        &&& forall|it: RwLockPageTableRoot, iova: VAddr|
            self.state is Mapped2m && self.iommu_mappings().contains((it, iova)) ==> iova_2m_valid(iova)
        &&& forall|it: RwLockPageTableRoot, iova: VAddr|
            self.state is Mapped1g && self.iommu_mappings().contains((it, iova)) ==> iova_1g_valid(iova)
    }

    pub open spec fn is_mapped(&self) -> bool {
        match self.state {
            PageState::Mapped4k | PageState::Mapped2m | PageState::Mapped1g => true,
            _ => false,
        }
    }
    pub open spec fn is_free(&self) -> bool {
        match self.state {
            PageState::Free4k { .. } | PageState::Free2m { .. } | PageState::Free1g { .. } => true,
            _ => false,
        }
    }
    pub open spec fn is_allocated(&self) -> bool {
        match self.state {
            PageState::Allocated4k { .. } | PageState::Allocated2m { .. } => true,
            _ => false,
        }
    }
    pub open spec fn is_owned(&self) -> bool {
        match self.state {
            PageState::Owned4k { .. } | PageState::Owned2m { .. } | PageState::Owned1g { .. } => true,
            _ => false,
        }
    }
    pub open spec fn is_merged(&self) -> bool {
        match self.state {
            PageState::Merged2m | PageState::Merged1g => true,
            _ => false,
        }
    }
    /// Lock order below the page-table family (page-table, IOMMU-table, window locks): not free/mapped/merged, not a page-table page.
    pub open spec fn orders_below_table_locks(&self) -> bool {
        &&& !self.is_free()
        &&& !self.is_mapped()
        &&& !self.is_merged()
        &&& !(self.state is Allocated4k && self.state->Allocated4k_state is PageTable)
    }
    /// Lock order below cpu-set, scheduler and allocator locks: not free, not merged.
    pub open spec fn orders_below_allocator_locks(&self) -> bool {
        &&& !self.is_free()
        &&& !self.is_merged()
    }
    pub open spec fn free_page_lock_major() -> LockMajorId { FREE_PAGE_LOCK_MAJOR }
    pub open spec fn mapped_page_lock_major() -> LockMajorId { MAPPED_PAGE_LOCK_MAJOR }
    pub open spec fn merged_page_lock_major() -> LockMajorId { MERGED_PAGE_LOCK_MAJOR }
    pub open spec fn allocated_page_lock_major() -> LockMajorId { ALLOCATED_PAGE_MAJOR }
}

impl LockInvTrait for Page {
    /// The page's mappings, reference count, free-list node, allocator cpu, and memory perm agree with its state.
    open spec fn inv(&self) -> bool {
        &&& self.mappings_va_valid()
        &&& self.ref_count_inv()
        &&& self.ref_count_nonzero_iff_mapped()
        &&& self.node_storage_inv()
        &&& self.free_cache_cpu_valid()
        &&& self.perm_inv()
    }
}

impl LockMajorTrait for Page {
    open spec fn lock_major_1(&self) -> LockMajorId { Self::free_page_lock_major() }
    open spec fn lock_major_2(&self) -> LockMajorId { Self::mapped_page_lock_major() }
    open spec fn lock_major_3(&self) -> LockMajorId { Self::merged_page_lock_major() }
    open spec fn lock_major_default(&self) -> LockMajorId {
        if self.is_owned() { OWNED_PAGE_LOCK_MAJOR }
        else if self.state is Allocated4k && self.state->Allocated4k_state is PageTable { PAGETABLE_PAGE_MAJOR }
        else if self.state is Allocated4k && self.state->Allocated4k_state is AsEndpoint { ENDPOINT_PAGE_MAJOR }
        else { Self::allocated_page_lock_major() }
    }
    open spec fn lock_major_1_predicate(&self) -> bool { self.is_free() }
    open spec fn lock_major_2_predicate(&self) -> bool { self.is_mapped() }
    open spec fn lock_major_3_predicate(&self) -> bool { self.is_merged() }
    open spec fn lock_major_default_predicate(&self) -> bool { self.is_allocated() }
}

impl LockOwnerIdTrait for Page {
    open spec fn container_depth(&self) -> LockOwnerId { LockOwnerId::None }
    open spec fn process_depth(&self) -> LockOwnerId { LockOwnerId::None }
}

/// `free_list` is syscall-local staging state until an owned page is published.
pub fn set_4k_staging_next(page: &mut Page, next: PagePtr)
    requires
        old(page).inv(),
        old(page).state is Owned4k || old(page).state is Free4k,
    ensures
        final(page).inv(),
        final(page).free_list == next,
        final(page).addr == old(page).addr,
        final(page).state == old(page).state,
        final(page).ref_count == old(page).ref_count,
        final(page).owning_ctn == old(page).owning_ctn,
        final(page).mappings == old(page).mappings,
        final(page).iommu_mappings == old(page).iommu_mappings,
        final(page).free_list_node_storage == old(page).free_list_node_storage,
        final(page).perm_4k == old(page).perm_4k,
        final(page).perm_2m == old(page).perm_2m,
        final(page).perm_1g == old(page).perm_1g,
{
    proof { reveal(Page::mappings_va_valid); }
    page.free_list = next;
}

pub fn convert_owned_4k_to_free_global(page: &mut Page, allc_ptr: RwLockPageAllocatorPtr, owning_container: RwLockContainerPtr) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Owned4k,
    ensures
        final(page).inv(),
        final(page).state == (PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList }),
        final(page).owning_ctn == owning_container,
        final(page).free_list == old(page).free_list,
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        final(page).free_list_node_storage.addr() == ret.0,
        final(page).addr == old(page).addr,
        final(page).ref_count == old(page).ref_count,
        final(page).mappings == old(page).mappings,
        final(page).iommu_mappings == old(page).iommu_mappings,
        final(page).perm_4k == old(page).perm_4k,
        final(page).perm_2m == old(page).perm_2m,
        final(page).perm_1g == old(page).perm_1g,
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, Tracked(node_perm)) = page.free_list_node_storage.take();
    page.state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList };
    page.owning_ctn = owning_container;
    (node_addr, Tracked(node_perm))
}

/// Extract the 4k page perm from a page that is Free4k or Owned4k.
/// Sets perm_4k to None. The caller must ensure perm_4k is Some.
pub fn take_perm_4k(page: &mut Page) -> (ret: Tracked<PagePerm4k>)
    requires
        old(page).perm_4k.view().is_some(),
        old(page).perm_inv(),
        old(page).state is Free4k || old(page).state is Owned4k,
    ensures
        final(page).perm_4k.view().is_none(),
        ret.view() == old(page).perm_4k.view().unwrap(),
        ret.view().is_init(),
        ret.view().addr() == final(page).addr,
        // All other fields unchanged.
        final(page).addr == old(page).addr,
        final(page).state == old(page).state,
        final(page).ref_count == old(page).ref_count,
        final(page).owning_ctn == old(page).owning_ctn,
        final(page).mappings.view() == old(page).mappings.view(),
        final(page).iommu_mappings.view() == old(page).iommu_mappings.view(),
        final(page).free_list_node_storage == old(page).free_list_node_storage,
        final(page).free_list == old(page).free_list,
        final(page).perm_2m.view() == old(page).perm_2m.view(),
        final(page).perm_1g.view() == old(page).perm_1g.view(),
{
    let tracked ret = page.perm_4k.borrow_mut().tracked_take();
    Tracked(ret)
}

pub fn retype_owned_4k_to_kernel_object(page: &mut Page, new_state: PageState) -> (ret: Tracked<PagePerm4k>)
    requires
        old(page).inv(),
        old(page).state is Owned4k,
        new_state is Allocated4k,
    ensures
        final(page).inv(),
        *final(page) == (Page { state: new_state, perm_4k: final(page).perm_4k, ..*old(page) }),
        final(page).state == new_state,
        final(page).perm_4k.view().is_none(),
        ret.view().is_init(),
        ret.view().addr() == final(page).addr,
{
    proof { reveal(Page::mappings_va_valid); }
    let Tracked(ret) = take_perm_4k(page);
    page.state = new_state;
    Tracked(ret)
}

/// Return the memory of a retired 4k kernel object to CPU cache `cpu_id` of `allc_ptr`.
pub fn convert_kernel_object_4k_to_free_cache(page: &mut Page, Tracked(perm): Tracked<PagePerm4k>, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Allocated4k,
        perm.is_init(),
        perm.addr() == old(page).addr,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        final(page).inv(),
        *final(page) == (Page { state: PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } },
            free_list_node_storage: final(page).free_list_node_storage, perm_4k: final(page).perm_4k, ..*old(page) }),
        final(page).perm_4k.view() == Some(perm),
        final(page).free_list_node_storage.addr() == old(page).free_list_node_storage.addr(),
        ret.0 == old(page).free_list_node_storage.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == old(page).addr,
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, mut node_perm) = page.free_list_node_storage.take();
    node_update_value(node_addr, &mut node_perm, page.addr);
    page.perm_4k = Tracked(Some(perm));
    page.state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    (node_addr, node_perm)
}

/// Return the memory of a retired 2M kernel object to the global pool of `allc_ptr`, owned by `owning_container`.
pub fn convert_kernel_object_2m_to_free_global(page: &mut Page, Tracked(perm): Tracked<PagePerm2m>, allc_ptr: RwLockPageAllocatorPtr, owning_container: RwLockContainerPtr)
    -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Allocated2m,
        perm.is_init(),
        perm.addr() == old(page).addr,
    ensures
        final(page).inv(),
        *final(page) == (Page { state: PageState::Free2m { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList }, owning_ctn: owning_container,
            free_list_node_storage: final(page).free_list_node_storage, perm_2m: final(page).perm_2m, ..*old(page) }),
        final(page).perm_2m.view() == Some(perm),
        final(page).free_list_node_storage.addr() == old(page).free_list_node_storage.addr(),
        ret.0 == old(page).free_list_node_storage.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == old(page).addr,
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, mut node_perm) = page.free_list_node_storage.take();
    node_update_value(node_addr, &mut node_perm, page.addr);
    page.perm_2m = Tracked(Some(perm));
    page.state = PageState::Free2m { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList };
    page.owning_ctn = owning_container;
    (node_addr, node_perm)
}

/// Return the memory of a retired 4K kernel object to the global pool of `allc_ptr`, owned by `owning_container`.
pub fn convert_kernel_object_4k_to_free_global(page: &mut Page, Tracked(perm): Tracked<PagePerm4k>, allc_ptr: RwLockPageAllocatorPtr, owning_container: RwLockContainerPtr)
    -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Allocated4k,
        perm.is_init(),
        perm.addr() == old(page).addr,
    ensures
        final(page).inv(),
        *final(page) == (Page { state: PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList }, owning_ctn: owning_container,
            free_list_node_storage: final(page).free_list_node_storage, perm_4k: final(page).perm_4k, ..*old(page) }),
        final(page).perm_4k.view() == Some(perm),
        final(page).free_list_node_storage.addr() == old(page).free_list_node_storage.addr(),
        ret.0 == old(page).free_list_node_storage.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == old(page).addr,
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, mut node_perm) = page.free_list_node_storage.take();
    node_update_value(node_addr, &mut node_perm, page.addr);
    page.perm_4k = Tracked(Some(perm));
    page.state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList };
    page.owning_ctn = owning_container;
    (node_addr, node_perm)
}

pub fn take_perm_2m(page: &mut Page) -> (ret: Tracked<PagePerm2m>)
    requires
        old(page).perm_2m.view().is_some(),
        old(page).perm_inv(),
        old(page).state is Free2m || old(page).state is Owned2m,
    ensures
        final(page).perm_2m.view().is_none(),
        ret.view() == old(page).perm_2m.view().unwrap(),
        ret.view().is_init(),
        ret.view().addr() == final(page).addr,
        final(page).addr == old(page).addr,
        final(page).state == old(page).state,
        final(page).ref_count == old(page).ref_count,
        final(page).owning_ctn == old(page).owning_ctn,
        final(page).mappings.view() == old(page).mappings.view(),
        final(page).iommu_mappings.view() == old(page).iommu_mappings.view(),
        final(page).free_list_node_storage == old(page).free_list_node_storage,
        final(page).free_list == old(page).free_list,
        final(page).perm_4k.view() == old(page).perm_4k.view(),
        final(page).perm_1g.view() == old(page).perm_1g.view(),
{
    let tracked ret = page.perm_2m.borrow_mut().tracked_take();
    Tracked(ret)
}

/// Add one reverse mapping to an already-published 4K page.
pub fn add_4k_mapping(page: &mut Page, pagetable_ptr: RwLockPageTableRoot, va: VAddr)
    requires
        old(page).inv(),
        old(page).state is Mapped4k,
        va_4k_valid(va),
        !old(page).mappings().contains((pagetable_ptr, va)),
        old(page).ref_count < usize::MAX,
    ensures
        final(page).inv(),
        final(page).mappings() == old(page).mappings().insert((pagetable_ptr, va)),
        final(page).iommu_mappings == old(page).iommu_mappings,
        final(page).ref_count == old(page).ref_count + 1,
        final(page).addr == old(page).addr,
        final(page).state == old(page).state,
        final(page).owning_ctn == old(page).owning_ctn,
        final(page).free_list_node_storage == old(page).free_list_node_storage,
        final(page).free_list == old(page).free_list,
        final(page).perm_4k.view() == old(page).perm_4k.view(),
        final(page).perm_2m.view() == old(page).perm_2m.view(),
        final(page).perm_1g.view() == old(page).perm_1g.view(),
{
    page.mappings = Ghost(page.mappings().insert((pagetable_ptr, va)));
    page.ref_count = page.ref_count + 1;
    proof { reveal(Page::mappings_va_valid); assert(page.iommu_mappings() == old(page).iommu_mappings()); }
}

/// Add one IOMMU reverse mapping to an already-published 4K page.
pub fn add_4k_iommu_mapping(page: &mut Page, iommu_table_ptr: RwLockPageTableRoot, iova: VAddr)
    requires
        old(page).inv(),
        old(page).state is Mapped4k,
        crate::iova_4k_valid(iova),
        !old(page).iommu_mappings().contains((iommu_table_ptr, iova)),
        old(page).ref_count < usize::MAX,
    ensures
        final(page).inv(),
        final(page).iommu_mappings() == old(page).iommu_mappings().insert((iommu_table_ptr, iova)),
        final(page).mappings == old(page).mappings,
        final(page).ref_count == old(page).ref_count + 1,
        final(page).addr == old(page).addr,
        final(page).state == old(page).state,
        final(page).owning_ctn == old(page).owning_ctn,
        final(page).free_list_node_storage == old(page).free_list_node_storage,
        final(page).free_list == old(page).free_list,
        final(page).perm_4k.view() == old(page).perm_4k.view(),
        final(page).perm_2m.view() == old(page).perm_2m.view(),
        final(page).perm_1g.view() == old(page).perm_1g.view(),
{
    page.iommu_mappings = Ghost(page.iommu_mappings().insert((iommu_table_ptr, iova)));
    page.ref_count = page.ref_count + 1;
    proof { reveal(Page::mappings_va_valid); assert(page.mappings() == old(page).mappings()); }
}
}

// ---- page_remove_4k.rs ----
verus! {
pub fn remove_shared_4k_mapping(page: &mut Page, pagetable_ptr: RwLockPageTableRoot, va: VAddr)
    requires
        old(page).inv(),
        old(page).state is Mapped4k,
        old(page).mappings().contains((pagetable_ptr, va)),
        old(page).ref_count > 1,
    ensures
        final(page).inv(),
        final(page).mappings() == old(page).mappings().remove((pagetable_ptr, va)),
        final(page).ref_count == old(page).ref_count - 1,
        *final(page) == (Page { mappings: final(page).mappings, ref_count: final(page).ref_count, ..*old(page) }),
{
    page.mappings = Ghost(page.mappings().remove((pagetable_ptr, va)));
    page.ref_count = page.ref_count - 1;
    proof { reveal(Page::mappings_va_valid); assert(page.iommu_mappings() == old(page).iommu_mappings()); }
}

pub fn remove_last_4k_mapping_to_cache(page: &mut Page, pagetable_ptr: RwLockPageTableRoot, va: VAddr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Mapped4k,
        old(page).mappings().contains((pagetable_ptr, va)),
        old(page).ref_count == 1,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        final(page).inv(),
        final(page).state == (PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } }),
        final(page).mappings() == Set::<(RwLockPageTableRoot, VAddr)>::empty(),
        final(page).mappings() == old(page).mappings().remove((pagetable_ptr, va)),
        final(page).ref_count == 0,
        ret.0 == old(page).free_list_node_storage.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == old(page).addr,
        final(page).free_list_node_storage.addr() == old(page).free_list_node_storage.addr(),
        *final(page) == (Page { state: final(page).state, mappings: final(page).mappings, ref_count: 0, free_list_node_storage: final(page).free_list_node_storage, ..*old(page) }),
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, mut node_perm) = page.free_list_node_storage.take();
    node_update_value(node_addr, &mut node_perm, page.addr);
    page.mappings = Ghost(Set::empty());
    page.ref_count = 0;
    page.state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    (node_addr, node_perm)
}
}

verus! {
pub fn remove_shared_4k_iommu_mapping(page: &mut Page, iommu_table_ptr: RwLockPageTableRoot, iova: VAddr)
    requires
        old(page).inv(),
        old(page).state is Mapped4k,
        old(page).iommu_mappings().contains((iommu_table_ptr, iova)),
        old(page).ref_count > 1,
    ensures
        final(page).inv(),
        final(page).iommu_mappings() == old(page).iommu_mappings().remove((iommu_table_ptr, iova)),
        final(page).ref_count == old(page).ref_count - 1,
        *final(page) == (Page { iommu_mappings: final(page).iommu_mappings, ref_count: final(page).ref_count, ..*old(page) }),
{
    page.iommu_mappings = Ghost(page.iommu_mappings().remove((iommu_table_ptr, iova)));
    page.ref_count = page.ref_count - 1;
    proof { reveal(Page::mappings_va_valid); assert(page.mappings() == old(page).mappings()); }
}

pub fn remove_last_4k_iommu_mapping_to_cache(page: &mut Page, iommu_table_ptr: RwLockPageTableRoot, iova: VAddr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Mapped4k,
        old(page).iommu_mappings().contains((iommu_table_ptr, iova)),
        old(page).ref_count == 1,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        final(page).inv(),
        final(page).state == (PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } }),
        final(page).iommu_mappings() == Set::<(RwLockPageTableRoot, VAddr)>::empty(),
        final(page).iommu_mappings() == old(page).iommu_mappings().remove((iommu_table_ptr, iova)),
        final(page).mappings() == Set::<(RwLockPageTableRoot, VAddr)>::empty(),
        final(page).ref_count == 0,
        ret.0 == old(page).free_list_node_storage.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == old(page).addr,
        final(page).free_list_node_storage.addr() == old(page).free_list_node_storage.addr(),
        *final(page) == (Page { state: final(page).state, iommu_mappings: final(page).iommu_mappings, ref_count: 0, free_list_node_storage: final(page).free_list_node_storage, ..*old(page) }),
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, mut node_perm) = page.free_list_node_storage.take();
    node_update_value(node_addr, &mut node_perm, page.addr);
    page.iommu_mappings = Ghost(Set::empty());
    page.ref_count = 0;
    page.state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    (node_addr, node_perm)
}
}

// ---- page_remove_2m.rs ----
verus! {
pub fn remove_shared_2m_mapping(page: &mut Page, pagetable_ptr: RwLockPageTableRoot, va: VAddr)
    requires
        old(page).inv(),
        old(page).state is Mapped2m,
        old(page).mappings().contains((pagetable_ptr, va)),
        old(page).ref_count > 1,
    ensures
        final(page).inv(),
        final(page).mappings() == old(page).mappings().remove((pagetable_ptr, va)),
        final(page).ref_count == old(page).ref_count - 1,
        *final(page) == (Page { mappings: final(page).mappings, ref_count: final(page).ref_count, ..*old(page) }),
{
    page.mappings = Ghost(page.mappings().remove((pagetable_ptr, va)));
    page.ref_count = page.ref_count - 1;
    proof { reveal(Page::mappings_va_valid); assert(page.iommu_mappings() == old(page).iommu_mappings()); }
}

pub fn remove_last_2m_mapping_to_cache(page: &mut Page, pagetable_ptr: RwLockPageTableRoot, va: VAddr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        old(page).inv(),
        old(page).state is Mapped2m,
        old(page).mappings().contains((pagetable_ptr, va)),
        old(page).ref_count == 1,
        index_valid(NUM_CPUS, cpu_id),
    ensures
        final(page).inv(),
        final(page).state == (PageState::Free2m { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } }),
        final(page).mappings() == Set::<(RwLockPageTableRoot, VAddr)>::empty(),
        final(page).mappings() == old(page).mappings().remove((pagetable_ptr, va)),
        final(page).ref_count == 0,
        ret.0 == old(page).free_list_node_storage.addr(),
        ret.1.view().is_init(),
        ret.1.view().addr() == ret.0,
        ret.1.view().value().view() == old(page).addr,
        final(page).free_list_node_storage.addr() == old(page).free_list_node_storage.addr(),
        *final(page) == (Page { state: final(page).state, mappings: final(page).mappings, ref_count: 0, free_list_node_storage: final(page).free_list_node_storage, ..*old(page) }),
{
    proof { reveal(Page::mappings_va_valid); }
    let (node_addr, mut node_perm) = page.free_list_node_storage.take();
    node_update_value(node_addr, &mut node_perm, page.addr);
    page.mappings = Ghost(Set::empty());
    page.ref_count = 0;
    page.state = PageState::Free2m { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    (node_addr, node_perm)
}
}
