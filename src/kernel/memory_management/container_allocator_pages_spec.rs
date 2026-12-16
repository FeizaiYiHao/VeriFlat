use vstd::prelude::*;
use crate::*;

verus! {
/// Each container's 4K allocator exists, names the container, and carries its depth.
pub open spec fn container_allocator_4k_container2allocator_wf(ctn_mp: ContainerLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>) -> bool {
    forall|c: RwLockContainerPtr|
        #![trigger ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k]
        ctn_mp.dom().contains(c) ==> {
            let ro = ctn_mp.spec_index(c).view_rodata().view();
            &&& allc_4k_mp.dom().contains(ro.allc_ptr_4k)
            &&& allc_4k_mp.spec_index(ro.allc_ptr_4k).owning_ctn == c
            &&& allc_4k_mp.spec_index(ro.allc_ptr_4k).quota.view().ctn_depth == ro.depth
        }
}

/// Each container's 2M allocator exists, names the container, and carries its depth.
pub open spec fn container_allocator_2m_container2allocator_wf(ctn_mp: ContainerLockedMap, allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>) -> bool {
    forall|c: RwLockContainerPtr|
        #![trigger ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m]
        ctn_mp.dom().contains(c) ==> {
            let ro = ctn_mp.spec_index(c).view_rodata().view();
            &&& allc_2m_mp.dom().contains(ro.allc_ptr_2m)
            &&& allc_2m_mp.spec_index(ro.allc_ptr_2m).owning_ctn == c
            &&& allc_2m_mp.spec_index(ro.allc_ptr_2m).quota.view().ctn_depth == ro.depth
        }
}

/// Each container's 1G allocator exists, names the container, and carries its depth.
pub open spec fn container_allocator_1g_container2allocator_wf(ctn_mp: ContainerLockedMap, allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>) -> bool {
    forall|c: RwLockContainerPtr|
        #![trigger ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g]
        ctn_mp.dom().contains(c) ==> {
            let ro = ctn_mp.spec_index(c).view_rodata().view();
            &&& allc_1g_mp.dom().contains(ro.allc_ptr_1g)
            &&& allc_1g_mp.spec_index(ro.allc_ptr_1g).owning_ctn == c
            &&& allc_1g_mp.spec_index(ro.allc_ptr_1g).quota.view().ctn_depth == ro.depth
        }
}

/// Each container's 4K, 2M, and 1G allocators exist, name the container, and carry its depth. That an allocator's owner names it back
/// follows from the allocator page's owner (container_allocator_wf_allocator_{4k,2m,1g}_at).
#[verifier::opaque]
pub open spec fn container_allocator_wf(
    ctn_mp: ContainerLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>,
    allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>,
) -> bool {
    &&& container_allocator_4k_container2allocator_wf(ctn_mp, allc_4k_mp)
    &&& container_allocator_2m_container2allocator_wf(ctn_mp, allc_2m_mp)
    &&& container_allocator_1g_container2allocator_wf(ctn_mp, allc_1g_mp)
}

/// Container `ctn_ptr`'s 4K, 2M, and 1G allocators exist, belong to it, and carry its depth.
pub proof fn container_allocator_wf_at(
    ctn_mp: ContainerLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>,
    allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, ctn_ptr: RwLockContainerPtr,
)
    requires
        container_allocator_wf(ctn_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp),
        ctn_mp.dom().contains(ctn_ptr),
    ensures
        ({
            let ro = ctn_mp.spec_index(ctn_ptr).view_rodata().view();
            &&& allc_4k_mp.dom().contains(ro.allc_ptr_4k)
            &&& allc_4k_mp.spec_index(ro.allc_ptr_4k).owning_ctn == ctn_ptr
            &&& allc_4k_mp.spec_index(ro.allc_ptr_4k).quota.view().ctn_depth == ro.depth
            &&& allc_2m_mp.dom().contains(ro.allc_ptr_2m)
            &&& allc_2m_mp.spec_index(ro.allc_ptr_2m).owning_ctn == ctn_ptr
            &&& allc_2m_mp.spec_index(ro.allc_ptr_2m).quota.view().ctn_depth == ro.depth
            &&& allc_1g_mp.dom().contains(ro.allc_ptr_1g)
            &&& allc_1g_mp.spec_index(ro.allc_ptr_1g).owning_ctn == ctn_ptr
            &&& allc_1g_mp.spec_index(ro.allc_ptr_1g).quota.view().ctn_depth == ro.depth
        }),
{ reveal(container_allocator_wf); }

/// The owner of 4K allocator `allc_ptr` exists and names it as its 4K allocator: the allocator's page is an As4kAllocator page, whose
/// owner names the allocator and owns the page, and that owner's allocator names it as owner.
pub proof fn container_allocator_wf_allocator_4k_at(
    ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>,
    allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>, allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, pg_arr: PageLockedArray, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        container_allocator_wf(ctn_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp),
        allocator_4k_pages_wf(allc_4k_mp, pg_arr),
        page_object_owner_wf(ctn_mp, thrd_mp, pg_arr),
        container_owned_pages_wf(ctn_mp, pg_arr),
        allc_4k_mp.dom().contains(allc_ptr),
    ensures
        ctn_mp.dom().contains(allc_4k_mp.spec_index(allc_ptr).owning_ctn),
        ctn_mp.spec_index(allc_4k_mp.spec_index(allc_ptr).owning_ctn).view_rodata().view().allc_ptr_4k == allc_ptr,
{
    allocator_4k_pages_wf_at(allc_4k_mp, pg_arr, allc_ptr); page_ptr_roundtrip();
    page_object_owner_wf_at(ctn_mp, thrd_mp, pg_arr, page_ptr2page_index(allc_ptr)); container_owned_pages_wf_backward_at(ctn_mp, pg_arr, page_ptr2page_index(allc_ptr));
    reveal(container_allocator_wf);
}

/// The owner of 2M allocator `allc_ptr` exists and names it as its 2M allocator: the allocator's page is an As2mAllocator page, whose
/// owner names the allocator and owns the page, and that owner's allocator names it as owner.
pub proof fn container_allocator_wf_allocator_2m_at(
    ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>,
    allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>, allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, pg_arr: PageLockedArray, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        container_allocator_wf(ctn_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp),
        allocator_2m_pages_wf(allc_2m_mp, pg_arr),
        page_object_owner_wf(ctn_mp, thrd_mp, pg_arr),
        container_owned_pages_wf(ctn_mp, pg_arr),
        allc_2m_mp.dom().contains(allc_ptr),
    ensures
        ctn_mp.dom().contains(allc_2m_mp.spec_index(allc_ptr).owning_ctn),
        ctn_mp.spec_index(allc_2m_mp.spec_index(allc_ptr).owning_ctn).view_rodata().view().allc_ptr_2m == allc_ptr,
{
    allocator_2m_pages_wf_at(allc_2m_mp, pg_arr, allc_ptr); page_ptr_roundtrip();
    page_object_owner_wf_at(ctn_mp, thrd_mp, pg_arr, page_ptr2page_index(allc_ptr)); container_owned_pages_wf_backward_at(ctn_mp, pg_arr, page_ptr2page_index(allc_ptr));
    reveal(container_allocator_wf);
}

/// The owner of 1G allocator `allc_ptr` exists and names it as its 1G allocator: the allocator's page is an As1gAllocator page, whose
/// owner names the allocator and owns the page, and that owner's allocator names it as owner.
pub proof fn container_allocator_wf_allocator_1g_at(
    ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>,
    allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>, allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, pg_arr: PageLockedArray, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        container_allocator_wf(ctn_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp),
        allocator_1g_pages_wf(allc_1g_mp, pg_arr),
        page_object_owner_wf(ctn_mp, thrd_mp, pg_arr),
        container_owned_pages_wf(ctn_mp, pg_arr),
        allc_1g_mp.dom().contains(allc_ptr),
    ensures
        ctn_mp.dom().contains(allc_1g_mp.spec_index(allc_ptr).owning_ctn),
        ctn_mp.spec_index(allc_1g_mp.spec_index(allc_ptr).owning_ctn).view_rodata().view().allc_ptr_1g == allc_ptr,
{
    allocator_1g_pages_wf_at(allc_1g_mp, pg_arr, allc_ptr); page_ptr_roundtrip();
    page_object_owner_wf_at(ctn_mp, thrd_mp, pg_arr, page_ptr2page_index(allc_ptr)); container_owned_pages_wf_backward_at(ctn_mp, pg_arr, page_ptr2page_index(allc_ptr));
    reveal(container_allocator_wf);
}

/// Every page a container lists in its owned pages is valid, and a page that is not a merged huge-page tail is owned by that container.
pub open spec fn container_owned_pages_container2page_wf(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|c: RwLockContainerPtr, pg_ptr: PagePtr|
        #![trigger ctn_mp.spec_index(c).view().owned_pgs.view().contains(pg_ptr)]
        ctn_mp.dom().contains(c) && ctn_mp.spec_index(c).view().owned_pgs.view().contains(pg_ptr) ==> {
            &&& page_ptr_valid(pg_ptr)
            &&& !pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().is_merged() ==> pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == c
        }
}

/// Every page that is not a merged huge-page tail has an existing owning container that lists it in its owned pages.
pub open spec fn container_owned_pages_page2container_wf(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().owning_ctn]
        index_valid(NUM_PAGES, p_i) && !pg_arr.spec_index(p_i).view().view().is_merged()
            ==>
            ctn_mp.dom().contains(pg_arr.spec_index(p_i).view().view().owning_ctn)
            && ctn_mp.spec_index(pg_arr.spec_index(p_i).view().view().owning_ctn).view().owned_pgs.view().contains(page_index2page_ptr(p_i))
}

/// A container lists a tail of a 2M region in its owned pages exactly when it lists the region's head.
pub open spec fn container_owned_pages_2m_region_wf(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|c: RwLockContainerPtr, p_i: PageIndex, p_j: PageIndex|
        #![trigger ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_j)), page_index_is_2m_tail_of(p_i, p_j)]
        #![trigger ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_i)), page_index_is_2m_tail_of(p_i, p_j)]
        ctn_mp.dom().contains(c) && index_valid(NUM_PAGES, p_i) && index_valid(NUM_PAGES, p_j)
            && page_state_2m_head_or_tail(pg_arr.spec_index(p_i).view().view().state) && !(pg_arr.spec_index(p_i).view().view().state is Merged2m)
            && page_index_is_2m_tail_of(p_i, p_j)
            ==> (ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_j)) <==> ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_i)))
}

/// A container lists a tail of a 1G region in its owned pages exactly when it lists the region's head.
pub open spec fn container_owned_pages_1g_region_wf(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|c: RwLockContainerPtr, p_i: PageIndex, p_j: PageIndex|
        #![trigger ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_j)), page_index_is_1g_tail_of(p_i, p_j)]
        #![trigger ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_i)), page_index_is_1g_tail_of(p_i, p_j)]
        ctn_mp.dom().contains(c) && index_valid(NUM_PAGES, p_i) && index_valid(NUM_PAGES, p_j)
            && page_state_1g_head_or_tail(pg_arr.spec_index(p_i).view().view().state) && !(pg_arr.spec_index(p_i).view().view().state is Merged1g)
            && page_index_is_1g_tail_of(p_i, p_j)
            ==> (ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_j)) <==> ctn_mp.spec_index(c).view().owned_pgs.view().contains(page_index2page_ptr(p_i)))
}

/// Containers' owned pages and pages' owning containers agree in both directions; a merged huge-page tail is listed with its region head and carries no owner of its own.
#[verifier::opaque]
pub open spec fn container_owned_pages_wf(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray) -> bool {
    &&& container_owned_pages_container2page_wf(ctn_mp, pg_arr)
    &&& container_owned_pages_page2container_wf(ctn_mp, pg_arr)
    &&& container_owned_pages_2m_region_wf(ctn_mp, pg_arr)
    &&& container_owned_pages_1g_region_wf(ctn_mp, pg_arr)
}

pub proof fn container_owned_pages_wf_backward_at(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray, pg_idx: PageIndex)
    requires
        container_owned_pages_wf(ctn_mp, pg_arr),
        index_valid(NUM_PAGES, pg_idx),
        !pg_arr.spec_index(pg_idx).view().view().is_merged(),
    ensures
        ctn_mp.dom().contains(pg_arr.spec_index(pg_idx).view().view().owning_ctn),
        ctn_mp.spec_index(pg_arr.spec_index(pg_idx).view().view().owning_ctn).view().owned_pgs.view().contains(page_index2page_ptr(pg_idx)),
{ reveal(container_owned_pages_wf); }
}
