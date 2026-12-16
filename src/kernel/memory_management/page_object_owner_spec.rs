use vstd::prelude::*;
use crate::*;

verus! {
/// Every kernel-object page belongs to the container that holds the object: a container page belongs to the container
/// itself, the scheduler, CPU set, PCID allocator, and page allocator pages to the container naming them, and a thread
/// or endpoint page to the container owning that object. An Unavailable page (a BAR page is one) belongs to the root
/// container, the one without a parent. A page staged in a thread's temp cache belongs to that thread's container, or
/// to a container not being killed that is write-locked by the same thread that write-locks the staging thread (that the thread
/// is in the thread map is thread_staged_pages_wf's).
// Proof dependency (confirmed): thread_staged_pages_wf (thread_staged_pages_wf_page_at).
#[verifier::opaque]
pub open spec fn page_object_owner_wf(ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|p_i: PageIndex|
        #![trigger pg_arr.spec_index(p_i).view().view().owning_ctn]
        index_valid(NUM_PAGES, p_i) ==> {
            let page = pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let container_lock = ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container_lock.view_ghost().owned_thrds.view().contains(pg_ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container_lock.view_ghost().owned_edps.view().contains(pg_ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container_lock.view_rodata().view().sched_ptr == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container_lock.view_rodata().view().cpu_set == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container_lock.view_rodata().view().allc_ptr_4k == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container_lock.view_rodata().view().allc_ptr_2m == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container_lock.view_rodata().view().allc_ptr_1g == pg_ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == pg_ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container_lock.view_rodata().view().pcid_allc_ptr == pg_ptr
            &&& page.state is Unavailable ==> container_lock.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr }
                    else if page.state is Owned2m { page.state->Owned2m_thrd_ptr }
                    else { page.state->Owned1g_thrd_ptr };
                let thread_lock = thrd_mp.spec_index(thrd_ptr);
                &&& {
                    ||| page.owning_ctn == thread_lock.view().owning_ctn
                    ||| {
                        &&& container_lock.locking_thread() is Write
                        &&& thread_lock.locking_thread() is Write
                        &&& container_lock.locking_thread()->Write_thrd_id == thread_lock.locking_thread()->Write_thrd_id
                        &&& !container_lock.being_killed()
                    }
                }
            }
        }
}

pub proof fn page_object_owner_wf_at(ctn_mp: ContainerLockedMap, thrd_mp: ThreadLockedMap, pg_arr: PageLockedArray, pg_idx: PageIndex)
    requires
        page_object_owner_wf(ctn_mp, thrd_mp, pg_arr),
        index_valid(NUM_PAGES, pg_idx),
    ensures
        ({
            let page = pg_arr.spec_index(pg_idx).view().view();
            let pg_ptr = page_index2page_ptr(pg_idx);
            let container_lock = ctn_mp.spec_index(page.owning_ctn);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> container_lock.view_ghost().owned_thrds.view().contains(pg_ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> container_lock.view_ghost().owned_edps.view().contains(pg_ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> container_lock.view_rodata().view().sched_ptr == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> container_lock.view_rodata().view().cpu_set == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> container_lock.view_rodata().view().allc_ptr_4k == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> container_lock.view_rodata().view().allc_ptr_2m == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> container_lock.view_rodata().view().allc_ptr_1g == pg_ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> page.owning_ctn == pg_ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> container_lock.view_rodata().view().pcid_allc_ptr == pg_ptr
            &&& page.state is Unavailable ==> container_lock.view_rodata().view().parent is None
            &&& page.state is Owned4k || page.state is Owned2m || page.state is Owned1g ==> {
                let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thrd_ptr }
                    else if page.state is Owned2m { page.state->Owned2m_thrd_ptr }
                    else { page.state->Owned1g_thrd_ptr };
                let thread_lock = thrd_mp.spec_index(thrd_ptr);
                &&& {
                    ||| page.owning_ctn == thread_lock.view().owning_ctn
                    ||| {
                        &&& container_lock.locking_thread() is Write
                        &&& thread_lock.locking_thread() is Write
                        &&& container_lock.locking_thread()->Write_thrd_id == thread_lock.locking_thread()->Write_thrd_id
                        &&& !container_lock.being_killed()
                    }
                }
            }
        }),
{ reveal(page_object_owner_wf); }

/// Page `pg_idx` in a kernel-object state holds that object: its owner names the object (page_object_owner_wf), the owner exists
/// (container_owned_pages_wf), and the owner's object, thread, or endpoint is in its map (the container-to-object halves).
pub proof fn page_object_owner_wf_object_at(k: KernelK, pg_idx: PageIndex)
    requires
        page_object_owner_wf(k.ctn_mp, k.thrd_mp, k.pg_arr),
        container_owned_pages_wf(k.ctn_mp, k.pg_arr),
        container_allocator_wf(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp),
        container_scheduler_wf(k.ctn_mp, k.sched_mp),
        container_cpu_set_wf(k.ctn_mp, k.cpu_set_mp),
        container_pcid_allocator_wf(k.ctn_mp, k.pcid_allc_mp),
        container_thread_wf(k.ctn_mp, k.thrd_mp),
        container_endpoint_wf(k.ctn_mp, k.edp_mp),
        index_valid(NUM_PAGES, pg_idx),
    ensures
        ({
            let state = k.pg_arr.spec_index(pg_idx).view().view().state;
            let pg_ptr = page_index2page_ptr(pg_idx);
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> k.allc_4k_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> k.allc_2m_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> k.allc_1g_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> k.sched_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> k.cpu_set_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> k.pcid_allc_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> k.ctn_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> k.thrd_mp.dom().contains(pg_ptr)
            &&& state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> k.edp_mp.dom().contains(pg_ptr)
        }),
{
    let page = k.pg_arr.spec_index(pg_idx).view().view();
    let pg_ptr = page_index2page_ptr(pg_idx);
    page_object_owner_wf_at(k.ctn_mp, k.thrd_mp, k.pg_arr, pg_idx);
    if !page.is_merged() {
        let c = page.owning_ctn;
        container_owned_pages_wf_backward_at(k.ctn_mp, k.pg_arr, pg_idx);
        container_allocator_wf_at(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp, c); container_scheduler_wf_container_at(k.ctn_mp, k.sched_mp, c);
        container_cpu_set_wf_container_at(k.ctn_mp, k.cpu_set_mp, c); container_pcid_allocator_wf_container_at(k.ctn_mp, k.pcid_allc_mp, c);
        container_thread_wf_owned_thread_at(k.ctn_mp, k.thrd_mp, c, pg_ptr);
        assert(k.ctn_mp.spec_index(c).view_ghost().owned_edps.view().contains(pg_ptr) ==> k.edp_mp.dom().contains(pg_ptr)) by { reveal(container_endpoint_wf); };
    }
}
}
