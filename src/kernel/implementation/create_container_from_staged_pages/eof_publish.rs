use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;
use super::*;

verus! {
#[verifier::opaque]
pub open spec fn publish_staged_container_root_eof_preconditions(
    pre: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr, pcid_allocator_page: PagePtr,
    allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr, scheduler_page: PagePtr, cpu_set_page: PagePtr,
    process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr, funding_pages: Seq<PagePtr>, allocator_quota_4k: usize,
    process_quota_4k: usize
) -> bool {
    let container_head = page_ptr2page_index(container_page);
    let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
    let moved_pages = new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).union(funding_pages.to_set());
    &&& pre.ctn_mp.dom().contains(parent_ctn_ptr)
    &&& pre.ctn_mp.spec_index(parent_ctn_ptr).view().owned_pages.view().contains(thread_page)
    &&& !moved_pages.contains(thread_page)
    &&& !pre.ctn_mp.spec_index(parent_ctn_ptr).being_killed()
    &&& pre.pg_arr.spec_index(page_ptr2page_index(thread_page)).view().view().state == (PageState::Owned4k { thread_ptr: current_thrd_ptr })
    &&& pre.pg_arr.spec_index(page_ptr2page_index(thread_page)).view().view().owning_container == parent_ctn_ptr
    &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 8
    &&& funding_pages.len() <= pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_4k - 8
    &&& pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_2m >= 2
    &&& !pre.ctn_mp.dom().contains(container_page)
    &&& !pre.pcid_allc_mp.dom().contains(pcid_allocator_page)
    &&& !pre.allc_4k_mp.dom().contains(allocator_4k_page)
    &&& !pre.allc_2m_mp.dom().contains(allocator_2m_page)
    &&& !pre.allc_1g_mp.dom().contains(allocator_1g_page)
    &&& !pre.sched_mp.dom().contains(scheduler_page)
    &&& !pre.cpu_set_mp.dom().contains(cpu_set_page)
    &&& !pre.prc_mp.dom().contains(process_page)
    &&& !pre.pt_mp.dom().contains(pagetable_page)
    &&& pre.thrd_mp.dom().contains(current_thrd_ptr)
    &&& funding_pages.len() == allocator_quota_4k + process_quota_4k
    &&& forall|pg_ptr: PagePtr|
        #![trigger pre.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_4k.view().contains(pg_ptr)]
        #![trigger funding_pages.to_set().contains(pg_ptr)]
        #![trigger new_container_bootstrap_4k_pages(allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).contains(pg_ptr)]
        pre.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_4k.view().contains(pg_ptr) <==> new_container_bootstrap_4k_pages(
            allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page
        ).contains(pg_ptr) || funding_pages.to_set().contains(pg_ptr) || pg_ptr == thread_page
    &&& forall|pg_ptr: PagePtr|
        #![trigger pre.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_2m.view().contains(pg_ptr)]
        pre.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_2m.view().contains(pg_ptr) <==> pg_ptr == container_page || pg_ptr == pcid_allocator_page
    &&& pre.pg_arr.spec_index(container_head).view().view().state == (PageState::Owned2m { thread_ptr: current_thrd_ptr })
    &&& pre.pg_arr.spec_index(pcid_allocator_head).view().view().state == (PageState::Owned2m { thread_ptr: current_thrd_ptr })
    &&& moved_pages.subset_of(pre.ctn_mp.spec_index(parent_ctn_ptr).view().owned_pages.view())
    &&& staged_4k_page_chain(pre.pg_arr, funding_pages)
}

#[verifier::opaque]
pub open spec fn publish_staged_container_root_eof_transition_framing(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize
) -> bool {
    let container_head = page_ptr2page_index(container_page);
    let pcid_allocator_head = page_ptr2page_index(pcid_allocator_page);
    let allocator_4k_index = page_ptr2page_index(allocator_4k_page);
    let allocator_2m_index = page_ptr2page_index(allocator_2m_page);
    let allocator_1g_index = page_ptr2page_index(allocator_1g_page);
    let scheduler_index = page_ptr2page_index(scheduler_page);
    let cpu_set_index = page_ptr2page_index(cpu_set_page);
    let process_index = page_ptr2page_index(process_page);
    let pagetable_index = page_ptr2page_index(pagetable_page);
    let l4_index = page_ptr2page_index(l4_page);
    let root_pcid: Pcid = (KERNEL_DEFAULT_PCID + 1) as usize;
    let child_uppers = pre.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().push(parent_ctn_ptr);
    let moved_pages = new_container_moved_pages(container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page).union(funding_pages.to_set());
    let funding_indices = funding_pages.map_values(|pg_ptr: PagePtr| page_ptr2page_index(pg_ptr)).to_set();
    let unpublished = |index: PageIndex| index != container_head && index != pcid_allocator_head && index != allocator_4k_index && index != allocator_2m_index && index != allocator_1g_index
        && index != scheduler_index && index != cpu_set_index && index != process_index && index != pagetable_index && index != l4_index;
    &&& post.it_mp == pre.it_mp
    &&& post.irt == pre.irt
    &&& post.cpu_arr == pre.cpu_arr
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.cpu_hw_cr3_pcid == pre.cpu_hw_cr3_pcid
    &&& post.cpu_op == pre.cpu_op
    &&& post.cpu_regs == pre.cpu_regs
    &&& post.cpu_trap_frame == pre.cpu_trap_frame
    &&& post.ep_mp == pre.ep_mp
    &&& post.cpu_tlb == pre.cpu_tlb
    &&& post.iommu_tlb == pre.iommu_tlb
    &&& post.rt_ctn == pre.rt_ctn
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index).view().view().mappings()]
        #![trigger pre.pg_arr.spec_index(index).view().view().mappings()]
        index_valid(NUM_PAGES, index) ==> post.pg_arr.spec_index(index).view().view().mappings() == pre.pg_arr.spec_index(index).view().view().mappings()
    &&& forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index).view().view().iommu_mappings()]
        #![trigger pre.pg_arr.spec_index(index).view().view().iommu_mappings()]
        index_valid(NUM_PAGES, index) ==> post.pg_arr.spec_index(index).view().view().iommu_mappings() == pre.pg_arr.spec_index(index).view().view().iommu_mappings()
    &&& forall|index: PageIndex| #![trigger post.pg_arr.spec_index(index)]
        index_valid(NUM_PAGES, index) && !funding_indices.contains(index) && unpublished(index)
            ==> post.pg_arr.spec_index(index) == pre.pg_arr.spec_index(index)
    &&& forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index).view().view().state]
        #![trigger pre.pg_arr.spec_index(index).view().view().state]
        index_valid(NUM_PAGES, index) && !funding_indices.contains(index) && unpublished(index)
            ==> post.pg_arr.spec_index(index).view().view().state == pre.pg_arr.spec_index(index).view().view().state
    &&& forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index).view().view().owning_container]
        #![trigger pre.pg_arr.spec_index(index).view().view().owning_container]
        index_valid(NUM_PAGES, index) && !funding_indices.contains(index) && unpublished(index)
            ==> post.pg_arr.spec_index(index).view().view().owning_container == pre.pg_arr.spec_index(index).view().view().owning_container
    &&& forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index).view().view().free_list_node_storage]
        #![trigger pre.pg_arr.spec_index(index).view().view().free_list_node_storage]
        index_valid(NUM_PAGES, index) && !funding_indices.contains(index) && unpublished(index)
            ==> post.pg_arr.spec_index(index).view().view().free_list_node_storage == pre.pg_arr.spec_index(index).view().view().free_list_node_storage
    &&& forall|pg_ptr: PagePtr|
        #![trigger funding_pages.to_set().contains(pg_ptr)]
        #![trigger funding_pages.contains(pg_ptr)]
        funding_pages.to_set().contains(pg_ptr) ==> {
            &&& post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(allocator_4k_page), state: FreePageAllocatorState::GlobalList })
            &&& post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == container_page
        }
    &&& forall|pg_ptr: PagePtr|
        #![trigger post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list]
        #![trigger pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list]
        funding_pages.to_set().contains(pg_ptr) ==> post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list == pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list
    &&& post.pg_arr.spec_index(container_head).view().view().state == (PageState::Allocated2m { state: Allocated2MPageState::AsContainer })
    &&& post.pg_arr.spec_index(pcid_allocator_head).view().view().state == (PageState::Allocated2m { state: Allocated2MPageState::AsPcidAllocator })
    &&& post.pg_arr.spec_index(allocator_4k_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::As4KAllocator })
    &&& post.pg_arr.spec_index(allocator_2m_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::As2MAllocator })
    &&& post.pg_arr.spec_index(allocator_1g_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::As1GAllocator })
    &&& post.pg_arr.spec_index(scheduler_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::AsScheduler })
    &&& post.pg_arr.spec_index(cpu_set_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::AsCpuSet })
    &&& post.pg_arr.spec_index(process_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::AsProcess })
    &&& post.pg_arr.spec_index(pagetable_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::AsPageTableRoot { table_type: PT_TYPE } })
    &&& post.pg_arr.spec_index(l4_index).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::PageTable { pagetable_root: pagetable_page, table_type: PT_TYPE } })
    &&& post.pg_arr.spec_index(container_head).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(pcid_allocator_head).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(allocator_4k_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(allocator_2m_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(allocator_1g_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(scheduler_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(cpu_set_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(process_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(pagetable_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(l4_index).view().view().owning_container == container_page
    &&& post.pg_arr.spec_index(page_ptr2page_index(thread_page)) == pre.pg_arr.spec_index(page_ptr2page_index(thread_page))
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom().insert(container_page)
    &&& forall|ptr: RwLockContainerPtr|
        #![trigger post.ctn_mp.dom().contains(ptr)]
        #![trigger post.ctn_mp.spec_index(ptr)]
        post.ctn_mp.dom().contains(ptr) && ptr != container_page ==> {
            &&& pre.ctn_mp.dom().contains(ptr)
            &&& ptr != parent_ctn_ptr ==> post.ctn_mp.spec_index(ptr).view_lock() == pre.ctn_mp.spec_index(ptr).view_lock()
            &&& post.ctn_mp.spec_index(ptr).is_init() == pre.ctn_mp.spec_index(ptr).is_init()
            &&& post.ctn_mp.spec_index(ptr).view_rodata() == pre.ctn_mp.spec_index(ptr).view_rodata()
            &&& post.ctn_mp.spec_index(ptr).locking_thread() == pre.ctn_mp.spec_index(ptr).locking_thread()
            &&& post.ctn_mp.spec_index(ptr).killer_info() == pre.ctn_mp.spec_index(ptr).killer_info()
            &&& post.ctn_mp.spec_index(ptr).control() == pre.ctn_mp.spec_index(ptr).control()
            &&& post.ctn_mp.spec_index(ptr).view().parent_linkedlist_node == pre.ctn_mp.spec_index(ptr).view().parent_linkedlist_node
            &&& post.ctn_mp.spec_index(ptr).view_ghost().owned_threads == pre.ctn_mp.spec_index(ptr).view_ghost().owned_threads
            &&& post.ctn_mp.spec_index(ptr).view_ghost().owned_processes == pre.ctn_mp.spec_index(ptr).view_ghost().owned_processes
            &&& post.ctn_mp.spec_index(ptr).view_ghost().owned_indirect_threads == pre.ctn_mp.spec_index(ptr).view_ghost().owned_indirect_threads
            &&& post.ctn_mp.spec_index(ptr).view_ghost().owned_endpoints == pre.ctn_mp.spec_index(ptr).view_ghost().owned_endpoints
            &&& post.ctn_mp.spec_index(ptr).view().retire_ready.view() == pre.ctn_mp.spec_index(ptr).view().retire_ready.view()
            &&& ptr != parent_ctn_ptr ==> post.ctn_mp.spec_index(ptr).view() == pre.ctn_mp.spec_index(ptr).view()
        }
    &&& forall|ptr: RwLockContainerPtr|
        #![trigger post.ctn_mp.spec_index(ptr).view().uppertree_seq]
        #![trigger pre.ctn_mp.spec_index(ptr).view().uppertree_seq]
        pre.ctn_mp.dom().contains(ptr) ==> post.ctn_mp.spec_index(ptr).view().uppertree_seq == pre.ctn_mp.spec_index(ptr).view().uppertree_seq
    &&& forall|ptr: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(ptr).view().children.view()]
        pre.ctn_mp.dom().contains(ptr) && ptr != parent_ctn_ptr ==> post.ctn_mp.spec_index(ptr).view().children.view() == pre.ctn_mp.spec_index(ptr).view().children.view()
    &&& forall|ptr: RwLockContainerPtr|
        #![trigger child_uppers.contains(ptr)]
        child_uppers.contains(ptr) ==> post.ctn_mp.spec_index(ptr).view_ghost().subtree_set.view() == pre.ctn_mp.spec_index(ptr).view_ghost().subtree_set.view().insert(container_page)
    &&& forall|ptr: RwLockContainerPtr|
        #![trigger pre.ctn_mp.dom().contains(ptr)]
        pre.ctn_mp.dom().contains(ptr) && !child_uppers.contains(ptr) ==> post.ctn_mp.spec_index(ptr).view_ghost().subtree_set == pre.ctn_mp.spec_index(ptr).view_ghost().subtree_set
    &&& post.ctn_mp.spec_index(parent_ctn_ptr).view().children.view() == pre.ctn_mp.spec_index(parent_ctn_ptr).view().children.view().push(container_page)
    &&& post.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().dom().contains(post.ctn_mp.spec_index(container_page).view().parent_linkedlist_node.addr())
    &&& post.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().spec_index(post.ctn_mp.spec_index(container_page).view().parent_linkedlist_node.addr()) == container_page
    &&& forall|node_addr: usize|
        #![trigger pre.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().dom().contains(node_addr)]
        pre.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().dom().contains(node_addr) ==> {
            &&& post.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().dom().contains(node_addr)
            &&& post.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().spec_index(node_addr) == pre.ctn_mp.spec_index(parent_ctn_ptr).view().children.map().spec_index(node_addr)
        }
    &&& post.ctn_mp.spec_index(parent_ctn_ptr).view() == (Container {
        children: post.ctn_mp.spec_index(parent_ctn_ptr).view().children, owned_pages: post.ctn_mp.spec_index(parent_ctn_ptr).view().owned_pages,
        ..pre.ctn_mp.spec_index(parent_ctn_ptr).view()
    })
    &&& post.ctn_mp.spec_index(parent_ctn_ptr).view().owned_pages.view() == pre.ctn_mp.spec_index(parent_ctn_ptr).view().owned_pages.view().difference(moved_pages)
    &&& post.ctn_mp.spec_index(container_page).view().root_process == process_page
    &&& !post.ctn_mp.spec_index(container_page).view().zombie
    &&& post.ctn_mp.spec_index(container_page).control() == LockControl::DynamicProcess(LockOwnerId::Some(0))
    &&& post.ctn_mp.spec_index(container_page).view_ghost().owned_processes.view() == set![process_page]
    &&& post.ctn_mp.spec_index(container_page).view_ghost().owned_endpoints.view().is_empty()
    &&& !post.ctn_mp.spec_index(container_page).view().retire_ready.view()
    &&& !post.ctn_mp.spec_index(container_page).view().root_process_removed.view()
    &&& post.ctn_mp.spec_index(container_page).view().owned_pages.view() == moved_pages
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().parent == Some(parent_ctn_ptr)
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().depth == pre.ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth + 1
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().scheduler == scheduler_page
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().pcid_allocator == pcid_allocator_page
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().cpu_set == cpu_set_page
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().allocator_ptr_4k == allocator_4k_page
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().allocator_ptr_2m == allocator_2m_page
    &&& post.ctn_mp.spec_index(container_page).view_rodata().view().allocator_ptr_1g == allocator_1g_page
    &&& post.ctn_mp.spec_index(container_page).view().children.view().len() == 0
    &&& !post.ctn_mp.spec_index(container_page).view().parent_linkedlist_node.is_init()
    &&& post.ctn_mp.spec_index(container_page).view().parent_linkedlist_node.addr() == container_parent_node_addr(container_page)
    &&& post.ctn_mp.spec_index(container_page).view().uppertree_seq.view() == child_uppers
    &&& post.ctn_mp.spec_index(container_page).view_ghost().subtree_set.view().is_empty()
    &&& post.ctn_mp.spec_index(container_page).view_ghost().owned_threads.view().is_empty()
    &&& post.ctn_mp.spec_index(container_page).view_ghost().owned_indirect_threads.view().is_empty()
    &&& post.prc_mp.dom() =~= pre.prc_mp.dom().insert(process_page)
    &&& forall|ptr: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(ptr)] pre.prc_mp.dom().contains(ptr) ==> post.prc_mp.spec_index(ptr) == pre.prc_mp.spec_index(ptr)
    &&& post.prc_mp.spec_index(process_page).wlocked()
    &&& !post.prc_mp.spec_index(process_page).being_killed()
    &&& !post.prc_mp.spec_index(process_page).view().zombie
    &&& post.prc_mp.spec_index(process_page).view().state.view() is Creating
    &&& post.prc_mp.spec_index(process_page).view().pcid == root_pcid
    &&& post.prc_mp.spec_index(process_page).view().pagetable == pagetable_page
    &&& post.prc_mp.spec_index(process_page).view().iommu_table is None
    &&& post.prc_mp.spec_index(process_page).view().quota_4k == process_quota_4k
    &&& post.prc_mp.spec_index(process_page).view().quota_2m == 0
    &&& post.prc_mp.spec_index(process_page).view().quota_1g == 0
    &&& post.prc_mp.spec_index(process_page).view().children.view().len() == 0
    &&& post.prc_mp.spec_index(process_page).view().owned_threads.view().len() == 0
    &&& post.prc_mp.spec_index(process_page).view().parent_linkedlist_node.is_init()
    &&& post.prc_mp.spec_index(process_page).view().parent_linkedlist_node.addr() == process_parent_node_addr(process_page)
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().owning_container == container_page
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().container_depth == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().parent is None
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().depth == 0
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().pagetable == pagetable_page
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().cr3 == l4_page
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().iommu_cr3 is None
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().iommu_table_ptr is None
    &&& post.prc_mp.spec_index(process_page).view_rodata().view().pcid == root_pcid
    &&& post.prc_mp.spec_index(process_page).view().uppertree_seq.view().len() == 0
    &&& post.prc_mp.spec_index(process_page).view_ghost().subtree_set.view().is_empty()
    &&& post.pt_mp.dom() =~= pre.pt_mp.dom().insert(pagetable_page)
    &&& forall|ptr: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(ptr)] pre.pt_mp.dom().contains(ptr) ==> {
        &&& post.pt_mp.spec_index(ptr) == pre.pt_mp.spec_index(ptr)
        &&& post.pt_mp.spec_index(ptr).view().higher == pre.pt_mp.spec_index(ptr).view().higher
    }
    &&& !post.pt_mp.spec_index(pagetable_page).being_killed()
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.proc_ptr == process_page
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.pcid is Some
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.pcid_value() == root_pcid
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.cr3 == l4_page
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.kernel_l4_end == pre.dflt_pt.view().kernel_l4_end
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty()
    &&& post.pt_mp.spec_index(pagetable_page).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty()
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_page, post.pt_lower.view().spec_index(pagetable_page))
    &&& post.pt_mp.spec_index(pagetable_page).view().lower_backup.view() == post.pt_lower.view().spec_index(pagetable_page)
    &&& forall|pt_ptr: RwLockPageTableRoot|
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr)]
        pre.pt_mp.dom().contains(pt_ptr) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr)
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_page).wf()
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_page).is_empty()
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_page).page_closure() =~= set![l4_page]
    &&& post.sched_mp.dom() =~= pre.sched_mp.dom().insert(scheduler_page)
    &&& forall|ptr: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(ptr)] pre.sched_mp.dom().contains(ptr) ==> post.sched_mp.spec_index(ptr) == pre.sched_mp.spec_index(ptr)
    &&& post.sched_mp.spec_index(scheduler_page).owning_container == container_page
    &&& forall|cpu_id: CpuId|
        #![trigger post.sched_mp.spec_index(scheduler_page).shards.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& !post.sched_mp.spec_index(scheduler_page).shards.spec_index(cpu_id).view().locked()
            &&& post.sched_mp.spec_index(scheduler_page).shard(cpu_id).queue.view() == Seq::<RwLockThreadPtr>::empty()
        }
    &&& post.cpu_set_mp.dom() =~= pre.cpu_set_mp.dom().insert(cpu_set_page)
    &&& forall|ptr: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(ptr)] pre.cpu_set_mp.dom().contains(ptr) ==> post.cpu_set_mp.spec_index(ptr) == pre.cpu_set_mp.spec_index(ptr)
    &&& post.cpu_set_mp.spec_index(cpu_set_page).view().owning_container.view() == container_page
    &&& post.cpu_set_mp.spec_index(cpu_set_page).view().container_depth.view() == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& post.cpu_set_mp.spec_index(cpu_set_page).view().owned_cpus.view().is_empty()
    &&& post.cpu_set_mp.spec_index(cpu_set_page).view().owned_cpus.closed_view().is_empty()
    &&& !post.cpu_set_mp.spec_index(cpu_set_page).being_killed()
    &&& post.cpu_offline_mp.perms_wf()
    &&& post.cpu_offline_mp.dom() =~= pre.cpu_offline_mp.dom().insert(cpu_offline_flags_ptr(container_page))
    &&& forall|ptr: RwLockCpuOfflineFlagsPtr| #![trigger post.cpu_offline_mp.spec_index(ptr)] pre.cpu_offline_mp.dom().contains(ptr) ==> post.cpu_offline_mp.spec_index(ptr) == pre.cpu_offline_mp.spec_index(ptr)
    &&& post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).inv()
    &&& post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).owning_container.view() == container_page
    &&& post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).container_depth.view() == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& forall|cpu_id: CpuId|
        #![trigger post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).flags.spec_index(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) ==> {
            &&& !post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).flags.spec_index(cpu_id).view().locked()
            &&& post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).flags.spec_index(cpu_id).view().view().index() == (cpu_offline_flags_ptr(container_page), cpu_id)
            &&& !post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(container_page)).flags.spec_index(cpu_id).view().view().requested
        }
    &&& post.pcid_allc_mp.dom() =~= pre.pcid_allc_mp.dom().insert(pcid_allocator_page)
    &&& forall|ptr: RwLockPcidAllocatorPtr| #![trigger post.pcid_allc_mp.spec_index(ptr)] pre.pcid_allc_mp.dom().contains(ptr) ==> post.pcid_allc_mp.spec_index(ptr) == pre.pcid_allc_mp.spec_index(ptr)
    &&& post.pcid_allc_mp.spec_index(pcid_allocator_page).view().owning_container.view() == container_page
    &&& post.pcid_allc_mp.spec_index(pcid_allocator_page).view().container_depth.view() == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& post.pcid_allc_mp.spec_index(pcid_allocator_page).view().ref_counters.spec_index(root_pcid) == 1
    &&& post.pcid_allc_mp.spec_index(pcid_allocator_page).view().id_to_proc.view().spec_index(root_pcid as int) =~= set![process_page]
    &&& forall|pcid: Pcid|
        #![trigger post.pcid_allc_mp.spec_index(pcid_allocator_page).view().ref_counters.spec_index(pcid)]
        pcid_valid(pcid) && pcid != root_pcid ==> post.pcid_allc_mp.spec_index(pcid_allocator_page).view().ref_counters.spec_index(pcid) == 0
    &&& post.allc_4k_mp.dom() =~= pre.allc_4k_mp.dom().insert(allocator_4k_page)
    &&& post.allc_2m_mp.dom() =~= pre.allc_2m_mp.dom().insert(allocator_2m_page)
    &&& post.allc_1g_mp.dom() =~= pre.allc_1g_mp.dom().insert(allocator_1g_page)
    &&& forall|ptr: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(ptr)] pre.allc_4k_mp.dom().contains(ptr) ==> post.allc_4k_mp.spec_index(ptr) == pre.allc_4k_mp.spec_index(ptr)
    &&& forall|ptr: RwLockPageAllocatorPtr| #![trigger post.allc_2m_mp.spec_index(ptr)] pre.allc_2m_mp.dom().contains(ptr) ==> post.allc_2m_mp.spec_index(ptr) == pre.allc_2m_mp.spec_index(ptr)
    &&& forall|ptr: RwLockPageAllocatorPtr| #![trigger post.allc_1g_mp.spec_index(ptr)] pre.allc_1g_mp.dom().contains(ptr) ==> post.allc_1g_mp.spec_index(ptr) == pre.allc_1g_mp.spec_index(ptr)
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).quota.locking_thread() is None
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).global_pool.locking_thread() is None
    &&& forall|cpu: CpuId|
        #![trigger post.allc_4k_mp.spec_index(allocator_4k_page).cpu_caches.spec_index(cpu).view().locking_thread()]
        index_valid(NUM_CPUS, cpu) ==> post.allc_4k_mp.spec_index(allocator_4k_page).cpu_caches.spec_index(cpu).view().locking_thread() is None
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).owning_container == container_page
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).global_pool.view().view() == funding_pages
    &&& forall|pg_ptr: PagePtr|
        #![trigger funding_pages.to_set().contains(pg_ptr)]
        #![trigger funding_pages.contains(pg_ptr)]
        funding_pages.to_set().contains(pg_ptr) ==> {
            &&& page_ptr_valid(pg_ptr)
            &&& page_ptr_valid(pg_ptr) ==> {
                let node_addr = post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().free_list_node_storage.addr();
                &&& post.allc_4k_mp.spec_index(allocator_4k_page).global_pool.view().map().dom().contains(node_addr)
                &&& post.allc_4k_mp.spec_index(allocator_4k_page).global_pool.view().map().spec_index(node_addr) == pg_ptr
            }
        }
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).total_free_pages.view() == funding_pages.len()
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).quota.view().view() == allocator_quota_4k
    &&& post.allc_4k_mp.spec_index(allocator_4k_page).quota.view().container_depth == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& forall|cpu_id: CpuId|
        #![trigger post.allc_4k_mp.spec_index(allocator_4k_page).cpu_caches.spec_index(cpu_id).view().view().view()]
        index_valid(NUM_CPUS, cpu_id) ==> post.allc_4k_mp.spec_index(allocator_4k_page).cpu_caches.spec_index(cpu_id).view().view().view() == Seq::<PagePtr>::empty()
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).quota.locking_thread() is None
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).global_pool.locking_thread() is None
    &&& forall|cpu: CpuId|
        #![trigger post.allc_2m_mp.spec_index(allocator_2m_page).cpu_caches.spec_index(cpu).view().locking_thread()]
        index_valid(NUM_CPUS, cpu) ==> post.allc_2m_mp.spec_index(allocator_2m_page).cpu_caches.spec_index(cpu).view().locking_thread() is None
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).owning_container == container_page
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).global_pool.view().view() == Seq::<PagePtr>::empty()
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).total_free_pages.view() == 0
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).quota.view().view() == 0
    &&& post.allc_2m_mp.spec_index(allocator_2m_page).quota.view().container_depth == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& forall|cpu_id: CpuId|
        #![trigger post.allc_2m_mp.spec_index(allocator_2m_page).cpu_caches.spec_index(cpu_id).view().view().view()]
        index_valid(NUM_CPUS, cpu_id) ==> post.allc_2m_mp.spec_index(allocator_2m_page).cpu_caches.spec_index(cpu_id).view().view().view() == Seq::<PagePtr>::empty()
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).quota.locking_thread() is None
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).global_pool.locking_thread() is None
    &&& forall|cpu: CpuId|
        #![trigger post.allc_1g_mp.spec_index(allocator_1g_page).cpu_caches.spec_index(cpu).view().locking_thread()]
        index_valid(NUM_CPUS, cpu) ==> post.allc_1g_mp.spec_index(allocator_1g_page).cpu_caches.spec_index(cpu).view().locking_thread() is None
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).owning_container == container_page
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).global_pool.view().view() == Seq::<PagePtr>::empty()
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).total_free_pages.view() == 0
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).quota.view().view() == 0
    &&& post.allc_1g_mp.spec_index(allocator_1g_page).quota.view().container_depth == post.ctn_mp.spec_index(container_page).view_rodata().view().depth
    &&& forall|cpu_id: CpuId|
        #![trigger post.allc_1g_mp.spec_index(allocator_1g_page).cpu_caches.spec_index(cpu_id).view().view().view()]
        index_valid(NUM_CPUS, cpu_id) ==> post.allc_1g_mp.spec_index(allocator_1g_page).cpu_caches.spec_index(cpu_id).view().view().view() == Seq::<PagePtr>::empty()
    &&& forall|ptr: RwLockThreadPtr| #![trigger post.thrd_mp.lock_id_by_key(ptr)]
        pre.thrd_mp.dom().contains(ptr) && ptr != current_thrd_ptr ==> post.thrd_mp.lock_id_by_key(ptr) == pre.thrd_mp.lock_id_by_key(ptr)
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, current_thrd_ptr)
    &&& post.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
        temp_alloc_cache_4k: Ghost(set![thread_page]), temp_alloc_cache_2m: Ghost(Set::empty()),
        quota_4k: (pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_4k as int - 8 - funding_pages.len()) as usize,
        quota_2m: (pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_2m as int - 2) as usize,
        ..pre.thrd_mp.spec_index(current_thrd_ptr).view()
    })
    &&& post.thrd_mp.spec_index(current_thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(current_thrd_ptr).locking_thread()
    &&& post.thrd_mp.spec_index(current_thrd_ptr).locking_thread() is Write
    &&& post.thrd_mp.spec_index(current_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(current_thrd_ptr).being_killed()
    &&& post.thrd_mp.spec_index(current_thrd_ptr).killer_info() == pre.thrd_mp.spec_index(current_thrd_ptr).killer_info()
    &&& post.thrd_mp.spec_index(current_thrd_ptr).view_ghost() == pre.thrd_mp.spec_index(current_thrd_ptr).view_ghost()
    &&& thread_quota_4k_fields_unchanged(pre.thrd_mp, post.thrd_mp)
    &&& thread_quota_2m_fields_unchanged(pre.thrd_mp, post.thrd_mp)
    &&& thread_quota_1g_fields_unchanged(pre.thrd_mp, post.thrd_mp)
}

pub(super) proof fn publish_staged_container_root_eof_postconditions(
    pre: KernelK, post: KernelK, pre_lctx: LocalContext, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr,
    container_page: PagePtr, pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize, parent_container_lock_perm: LockPerm,
    current_thread_lock_perm: LockPerm, post_lctx: LocalContext, funding_page_lock_perms: Map<PagePtr, LockPerm>,
)
    requires
        pre.inv(),
        forall|i: PageIndex| #![trigger post.pg_arr.spec_index(i)]
            index_valid(NUM_PAGES, i) && post.pg_arr.spec_index(i) != pre.pg_arr.spec_index(i)
                ==> pre.pg_arr.spec_index(i).view().wlocked_by_thread(pre_lctx.thread_id()) && post.pg_arr.spec_index(i).view().wlocked_by_thread(pre_lctx.thread_id()),
        post.ctn_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
        post.prc_mp.perms_wf(),
        post.pcid_allc_mp.perms_wf(),
        post.pt_mp.perms_wf(),
        post.cpu_set_mp.perms_wf(),
        pre_lctx.thread_id() == post_lctx.thread_id(),
        typed_lock_maps_aligned(&post, &post_lctx),
        typed_lock_map_contains_mode(pre_lctx.container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.container_lock_map(), container_page, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.process_lock_map(), process_page, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.pcid_allocator_lock_map(), pcid_allocator_page, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.pagetable_lock_map(), pagetable_page, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.cpu_set_lock_map(), cpu_set_page, TypedLockMode::Write),
        typed_lock_maps_aligned(&pre, &pre_lctx),
        parent_container_lock_perm.lock_id() == pre.ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        current_thread_lock_perm.lock_id() == pre.thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
            allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
            funding_pages, allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page,
            allocator_2m_page, allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page,
            funding_pages, allocator_quota_4k, process_quota_4k,
        ),
        funding_page_lock_perms.dom() == funding_pages.to_set(),
        forall|pg_ptr: PagePtr|
            #![trigger funding_page_lock_perms.dom().contains(pg_ptr)]
            funding_page_lock_perms.dom().contains(pg_ptr) ==> {
                &&& typed_lock_map_contains_mode(post_lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write)
                &&& funding_page_lock_perms.spec_index(pg_ptr).lock_id() == post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id
            },
    ensures
        other_threads_holdings_kept(pre, post, pre_lctx.thread_id()),
        post.cpu_tlb == pre.cpu_tlb,
        post.cpu_arr == pre.cpu_arr,
        post.pcid_needflush == pre.pcid_needflush,
        post.cpu_hw_cr3_pcid == pre.cpu_hw_cr3_pcid,
        post.cpu_op == pre.cpu_op,
        post.cpu_regs == pre.cpu_regs,
        post.cpu_trap_frame == pre.cpu_trap_frame,
        post.ep_mp == pre.ep_mp,
        post.allc_4k_mp.dom() == pre.allc_4k_mp.dom().insert(allocator_4k_page),
        post.allc_2m_mp.dom() == pre.allc_2m_mp.dom().insert(allocator_2m_page),
        post.allc_1g_mp.dom() == pre.allc_1g_mp.dom().insert(allocator_1g_page),
        post.pg_arr.spec_index(page_ptr2page_index(allocator_4k_page)).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::As4KAllocator }),
        post.pg_arr.spec_index(page_ptr2page_index(allocator_2m_page)).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::As2MAllocator }),
        post.pg_arr.spec_index(page_ptr2page_index(allocator_1g_page)).view().view().state == (PageState::Allocated4k { state: Allocated4KPageState::As1GAllocator }),
        !post.ctn_mp.spec_index(container_page).being_killed(),
        post.ctn_mp.spec_index(container_page).view_rodata().view().parent == Some(parent_ctn_ptr),
        post.ctn_mp.spec_index(container_page).view_rodata().view().scheduler == scheduler_page,
        post.ctn_mp.spec_index(container_page).view_rodata().view().allocator_ptr_4k == allocator_4k_page,
        post.ctn_mp.spec_index(container_page).view_ghost().owned_processes.view() == set![process_page],
        post.ctn_mp.spec_index(container_page).view().root_process == process_page,
        !post.prc_mp.spec_index(process_page).being_killed(),
        !post.prc_mp.spec_index(process_page).view().zombie,
        post.prc_mp.spec_index(process_page).view().state.view() is Creating,
        post.prc_mp.spec_index(process_page).view_rodata().view().owning_container == container_page,
        post.prc_mp.spec_index(process_page).view_rodata().view().pagetable == pagetable_page,
        post.prc_mp.spec_index(process_page).view().quota_4k == process_quota_4k,
        post.allc_4k_mp.spec_index(allocator_4k_page).owning_container == container_page,
        post.allc_4k_mp.spec_index(allocator_4k_page).global_pool.view().view() == funding_pages,
        post.allc_4k_mp.spec_index(allocator_4k_page).total_free_pages.view() == funding_pages.len(),
        post.allc_4k_mp.spec_index(allocator_4k_page).quota.view().view() == allocator_quota_4k,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_page).is_empty(),
        post.pt_mp.spec_index(pagetable_page).view().higher.proc_ptr == process_page,
        post.pt_mp.spec_index(pagetable_page).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        post.prc_mp.spec_index(process_page).view().iommu_table is None,
        post.ctn_mp.spec_index(container_page).view().uppertree_seq.view() == pre.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().push(parent_ctn_ptr),
        post.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq == pre.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq,
        post.ctn_mp.spec_index(parent_ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(parent_ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(container_page).view_rodata().view().cpu_set == cpu_set_page,
        post.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_4k.view() == set![thread_page],
        post.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_2m.view().is_empty(),
        post.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_1g == pre.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_1g,
        post.thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_fields_unchanged(&pre.thrd_mp.spec_index(current_thrd_ptr).view(),),
        post.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
            quota_4k: post.thrd_mp.spec_index(current_thrd_ptr).view().quota_4k, quota_2m: post.thrd_mp.spec_index(current_thrd_ptr).view().quota_2m,
            temp_alloc_cache_4k: post.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_4k, temp_alloc_cache_2m: post.thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_2m,
            ..pre.thrd_mp.spec_index(current_thrd_ptr).view()
        }),
        post.thrd_mp.spec_index(current_thrd_ptr).view().owning_container == pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_container,
        post.thrd_mp.spec_index(current_thrd_ptr).view().owning_proc == pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_proc,
        post.thrd_mp.spec_index(current_thrd_ptr).view().proc_pagetable_ptr == pre.thrd_mp.spec_index(current_thrd_ptr).view().proc_pagetable_ptr,
        post.thrd_mp.spec_index(current_thrd_ptr).view().state == pre.thrd_mp.spec_index(current_thrd_ptr).view().state,
        post.thrd_mp.spec_index(current_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(current_thrd_ptr).view().quota_4k == pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_4k - 8 - funding_pages.len(),
        post.thrd_mp.spec_index(current_thrd_ptr).view().quota_2m == pre.thrd_mp.spec_index(current_thrd_ptr).view().quota_2m - 2,
        post.pg_arr.spec_index(page_ptr2page_index(thread_page)) == pre.pg_arr.spec_index(page_ptr2page_index(thread_page)),
        post.pg_arr.spec_index(page_ptr2page_index(thread_page)).view().view().state == (PageState::Owned4k { thread_ptr: current_thrd_ptr }),
        post.pg_arr.spec_index(page_ptr2page_index(thread_page)).view().view().owning_container == parent_ctn_ptr,
        !post.ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        post.ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_processes == pre.ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_processes,
        !post.ctn_mp.spec_index(container_page).view().owned_pages.view().contains(thread_page),
        post.pt_mp.dom().contains(pagetable_page),
        post.ctn_mp.dom().contains(parent_ctn_ptr),
        post.ctn_mp.dom().contains(container_page),
        post.prc_mp.dom().contains(process_page),
        post.thrd_mp.dom().contains(current_thrd_ptr),
        post.sched_mp.dom().contains(scheduler_page),
        post.cpu_set_mp.dom().contains(cpu_set_page),
        post.pcid_allc_mp.dom().contains(pcid_allocator_page),
        held_cpus_unchanged(pre.cpu_arr, post.cpu_arr, &pre_lctx),
        held_processes_unchanged(pre.prc_mp, post.prc_mp, &pre_lctx),
        held_pagetables_unchanged(pre.pt_mp, post.pt_mp, &pre_lctx),
        held_cpu_sets_unchanged(pre.cpu_set_mp, post.cpu_set_mp, &pre_lctx),
        parent_container_lock_perm.lock_id() == post.ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        current_thread_lock_perm.lock_id() == post.thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        staged_4k_page_chain(post.pg_arr, funding_pages),
        post.ctn_mp.spec_index(parent_ctn_ptr).view().owned_pages.view().contains(thread_page),
        forall|pg_ptr: PagePtr|
            #![trigger funding_page_lock_perms.dom().contains(pg_ptr)]
            funding_page_lock_perms.dom().contains(pg_ptr) ==> {
                &&& post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(allocator_4k_page), state: FreePageAllocatorState::GlobalList })
                &&& post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_container == container_page
                &&& typed_lock_map_contains_mode(post_lctx.page_lock_map(), page_ptr2page_index(pg_ptr), TypedLockMode::Write)
                &&& funding_page_lock_perms.spec_index(pg_ptr).lock_id() == post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread()->Write_lock_id
            },
{
    assert(other_threads_holdings_kept(pre, post, pre_lctx.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, pre_lctx.thread_id());
        reveal(other_threads_holdings_kept);
        reveal(publish_staged_container_root_eof_transition_framing);
        reveal(publish_staged_container_root_eof_preconditions);
        let actor = pre_lctx.thread_id();
        assert(process_objects_kept(pre, post, actor)) by {
            pre.ctn_mp.typed_lock_map_aligned_write_at(pre_lctx.container_lock_map(), actor, parent_ctn_ptr);
            pre.thrd_mp.typed_lock_map_aligned_write_at(pre_lctx.thread_lock_map(), actor, current_thrd_ptr);
            post.ctn_mp.typed_lock_map_aligned_write_at(post_lctx.container_lock_map(), actor, container_page);
            post.prc_mp.typed_lock_map_aligned_write_at(post_lctx.process_lock_map(), actor, process_page);
            post.pcid_allc_mp.typed_lock_map_aligned_write_at(post_lctx.pcid_allocator_lock_map(), actor, pcid_allocator_page);
            container_perms_wf_implies_map_perms_wf(pre.ctn_mp); process_perms_wf_implies_map_perms_wf(pre.prc_mp); pcid_allocator_perms_wf_implies_map_perms_wf(pre.pcid_allc_mp);
        };
        assert(table_roots_kept(pre, post, actor)) by {
            post.pt_mp.typed_lock_map_aligned_write_at(post_lctx.pagetable_lock_map(), actor, pagetable_page);
            post.cpu_set_mp.typed_lock_map_aligned_write_at(post_lctx.cpu_set_lock_map(), actor, cpu_set_page);
            pagetable_perms_wf_implies_map_perms_wf(pre.pt_mp); cpu_set_perms_wf_implies_map_perms_wf(pre.cpu_set_mp);
        };
    };
    reveal(publish_staged_container_root_eof_transition_framing); reveal(publish_staged_container_root_eof_preconditions);
    assert(held_cpus_unchanged(pre.cpu_arr, post.cpu_arr, &pre_lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
    assert(held_processes_unchanged(pre.prc_mp, post.prc_mp, &pre_lctx)) by { pre.prc_mp.typed_lock_map_aligned_held_in_dom(pre_lctx.process_lock_map(), pre_lctx.thread_id()); };
    assert(held_pagetables_unchanged(pre.pt_mp, post.pt_mp, &pre_lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
    assert(held_cpu_sets_unchanged(pre.cpu_set_mp, post.cpu_set_mp, &pre_lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
}
}
