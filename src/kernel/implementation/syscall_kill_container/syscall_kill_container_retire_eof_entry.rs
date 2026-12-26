use vstd::prelude::*;
use crate::*;
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_alloc_page::free_4k_page::kill_container_quota_fold::container_without_processes_or_threads_implies_allocator_quotas_eq_total_free_pages;
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::free_4k_page::kill_container_quota_fold::container_without_processes_or_threads_implies_allocator_quotas_eq_total_free_pages;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_spec::*;

verus! {
/// The retired container `ctn_ptr` is marked and childless, has parent `parent_ptr` and `owner_ptr` in its upper
/// tree, owns no process, thread, indirect thread, or cpu, and has zero quotas.
pub(crate) open spec fn kill_container_retire_eof_target_empty(pre: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr) -> bool {
    let target = pre.ctn_mp.spec_index(ctn_ptr);
    let ro = target.view_rodata().view();
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& pre.ctn_mp.dom().contains(parent_ptr)
    &&& pre.ctn_mp.dom().contains(owner_ptr)
    &&& owner_ptr != ctn_ptr
    &&& target.being_killed()
    &&& target.view().children.view().len() == 0
    &&& target.view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty()
    &&& target.view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty()
    &&& target.view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty()
    &&& ro.parent == Some(parent_ptr)
    &&& target.view().uppertree_seq.view().contains(owner_ptr)
    &&& pre.cpu_set_mp.spec_index(ro.cpu_set).view().owned_cpus.view().is_empty()
    &&& pre.allc_4k_mp.spec_index(ro.allc_ptr_4k).quota.view().value == 0
    &&& pre.allc_2m_mp.spec_index(ro.allc_ptr_2m).quota.view().value == 0
    &&& pre.allc_1g_mp.spec_index(ro.allc_ptr_1g).quota.view().value == 0
}

/// A childless container's subtree holds no container.
pub(crate) broadcast proof fn kill_container_retire_eof_subtree_empty(pre: KernelK, ctn_ptr: RwLockContainerPtr, sub: RwLockContainerPtr)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
    ensures !(#[trigger] pre.ctn_mp.spec_index(ctn_ptr).view_ghost().subtree_set.view().contains(sub)),
{
    if pre.ctn_mp.spec_index(ctn_ptr).view_ghost().subtree_set.view().contains(sub) {
        let d = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth;
        let uppers = pre.ctn_mp.spec_index(sub).view().uppertree_seq.view();
        assert(pre.ctn_mp.dom().contains(sub) && uppers.len() > d && uppers[d as int] == ctn_ptr) by { reveal(container_subtree_set_wf); };
        container_objects_wf_at(pre.ctn_mp, ctn_ptr); container_objects_wf_at(pre.ctn_mp, sub);
        let x = if uppers.len() == d + 1 { sub } else { uppers[d + 1] };
        if uppers.len() != d + 1 {
            container_uppertree_seq_wf_at(pre.rt_ctn, pre.ctn_mp, sub, x); container_uppertree_seq_wf_index_of_at(pre.rt_ctn, pre.ctn_mp, sub, x); container_objects_wf_at(pre.ctn_mp, x);
        }
        container_root_wf_at(pre.rt_ctn, pre.ctn_mp, x);
        assert(pre.ctn_mp.spec_index(x).view_rodata().view().parent == Some(ctn_ptr)) by { reveal(container_uppertree_seq_parent_wf); };
        assert(pre.ctn_mp.spec_index(ctn_ptr).view().children.view().contains(x)) by { reveal(container_children_parent_wf); };
    }
}

/// An endpoint whose owner is a childless container without threads has no holder `m`: every holder of an endpoint
/// lives in its owner's subtree.
pub(crate) broadcast proof fn kill_container_retire_eof_no_endpoint_holder(pre: KernelK, e: RwLockEndpointPtr, m: (RwLockThreadPtr, EndpointIdx))
    requires
        pre.inv(),
        pre.edp_mp.dom().contains(e),
        pre.ctn_mp.dom().contains(pre.edp_mp.spec_index(e).view().owning_ctn),
        pre.ctn_mp.spec_index(pre.edp_mp.spec_index(e).view().owning_ctn).view().children.view().len() == 0,
        pre.ctn_mp.spec_index(pre.edp_mp.spec_index(e).view().owning_ctn).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
    ensures !(#[trigger] pre.edp_mp.spec_index(e).view().owning_thrds.view().contains(m)),
{
    let (t, idx) = m;
    assert(!pre.edp_mp.spec_index(e).view().owning_thrds.view().contains((t, idx))) by {
        reveal(thread_endpoint_descriptors_wf); reveal(container_thread_endpoint_wf); reveal(container_thread_wf); broadcast use kill_container_retire_eof_subtree_empty;
    };
}

/// A childless container without threads owns no endpoint: every endpoint has a holder in its owner's subtree.
pub(crate) broadcast proof fn kill_container_retire_eof_no_endpoint(pre: KernelK, ctn_ptr: RwLockContainerPtr, e: RwLockEndpointPtr)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
    ensures !(#[trigger] pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_edps.view().contains(e)),
{
    if pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_edps.view().contains(e) {
        assert(pre.edp_mp.dom().contains(e) && pre.edp_mp.spec_index(e).view().owning_ctn == ctn_ptr) by { reveal(container_endpoint_wf); };
        let endpoint = pre.edp_mp.spec_index(e).view();
        reveal(endpoint_objects_wf);
        assert(endpoint.owning_thrds.view() =~= Set::<(RwLockThreadPtr, EndpointIdx)>::empty()) by { broadcast use kill_container_retire_eof_no_endpoint_holder; };
    }
}

/// A mapped page whose owner is a childless container without processes records no page-table or IOMMU mapping `m`:
/// every mapping belongs to a process in its owner's subtree.
pub(crate) broadcast proof fn kill_container_retire_eof_no_mapping(pre: KernelK, i: PageIndex, m: (RwLockPageTableRoot, VAddr))
    requires
        pre.inv(),
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().is_mapped(),
        pre.ctn_mp.spec_index(pre.pg_arr.spec_index(i).view().view().owning_ctn).view().children.view().len() == 0,
        pre.ctn_mp.spec_index(pre.pg_arr.spec_index(i).view().view().owning_ctn).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
    ensures
        #![trigger pre.pg_arr.spec_index(i).view().view().mappings().contains(m)]
        #![trigger pre.pg_arr.spec_index(i).view().view().iommu_mappings().contains(m)]
        !pre.pg_arr.spec_index(i).view().view().mappings().contains(m) && !pre.pg_arr.spec_index(i).view().view().iommu_mappings().contains(m),
{
    let (table, va) = m;
    container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, i);
    assert(!pre.pg_arr.spec_index(i).view().view().mappings().contains((table, va))) by {
        reveal(container_process_page_pagetable_wf); reveal(container_process_wf); broadcast use kill_container_retire_eof_subtree_empty;
    };
    assert(!pre.pg_arr.spec_index(i).view().view().iommu_mappings().contains((table, va))) by {
        reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(container_process_wf); broadcast use kill_container_retire_eof_subtree_empty;
    };
}

/// A page owned by a childless container without processes is not mapped.
proof fn kill_container_retire_eof_no_mapped_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
    ensures !pre.pg_arr.spec_index(i).view().view().is_mapped(),
{
    let page = pre.pg_arr.spec_index(i).view().view();
    if page.is_mapped() {
        page_array_wf_at(pre.pg_arr, i);
        assert(page.mappings() =~= Set::<(RwLockPageTableRoot, VAddr)>::empty() && page.iommu_mappings() =~= Set::<(RwLockPageTableRoot, VAddr)>::empty()) by {
            broadcast use kill_container_retire_eof_no_mapping;
        };
    }
}

/// A page owned by a container without processes is no process object page and no page of a process's tables.
proof fn kill_container_retire_eof_no_process_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
    ensures !page_state_is_process_kernel_page(pre.pg_arr.spec_index(i).view().view().state),
{
    let state = pre.pg_arr.spec_index(i).view().view().state;
    if page_state_is_process_kernel_page(state) {
        process_object_pages_owner_wf_at(pre.prc_mp, pre.pt_mp, pre.it_mp, pre.pg_arr, i);
        reveal(process_pages_wf); reveal(pagetable_pages_wf); reveal(iommu_table_pages_wf); reveal(container_process_wf); reveal(process_pagetable_wf); reveal(process_iommu_table_wf);
        if state->Allocated4k_state is AsPageTableRoot {
        } else if state->Allocated4k_state is PageTable {
        }
    }
}

/// A page owned by a container without processes, threads, or indirect threads and with zero 4K quota is not a free
/// 4K page: its 4K allocator holds no free page.
proof fn kill_container_retire_eof_no_free_4k_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k).quota.view().value == 0,
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
    ensures !(pre.pg_arr.spec_index(i).view().view().state is Free4k),
{
    let page = pre.pg_arr.spec_index(i).view().view();
    if page.state is Free4k {
        container_without_processes_or_threads_implies_allocator_quotas_eq_total_free_pages(pre, ctn_ptr);
        allocator_4k_free_lists_wf_at(pre.allc_4k_mp, pre.pg_arr, i);
        let a = page.state->Free4k_allc_ptr.view();
        assert(a == pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k) by {
            container_allocator_wf_allocator_4k_at(pre.ctn_mp, pre.thrd_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, pre.pg_arr, a);
        };
        let allocator = pre.allc_4k_mp.spec_index(a);
        allocator_objects_wf_at(pre.allc_4k_mp, a);
        if page.state->Free4k_state is PerCpuCache {
            let cpu = page.state->Free4k_state->PerCpuCache_cpu_id;
            allocator.cpu_caches.view_index_eq_element_value(); cache_len_fold_implies_ge_cache_len_at_index(allocator.cpu_caches.view(), cpu as int);
            allocator.cpu_caches.spec_index(cpu).view().view().linked_list.wf_implies_view_len_eq_len();
        } else {
            cache_len_fold_implies_nonneg(allocator.cpu_caches.view()); allocator.global_pool.view().wf_implies_view_len_eq_len();
        }
    }
}

/// A page owned by a container without processes, threads, or indirect threads and with zero 2M quota is not a free
/// 2M page: its 2M allocator holds no free page.
proof fn kill_container_retire_eof_no_free_2m_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m).quota.view().value == 0,
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
    ensures !(pre.pg_arr.spec_index(i).view().view().state is Free2m),
{
    let page = pre.pg_arr.spec_index(i).view().view();
    if page.state is Free2m {
        container_without_processes_or_threads_implies_allocator_quotas_eq_total_free_pages(pre, ctn_ptr);
        allocator_2m_free_lists_wf_at(pre.allc_2m_mp, pre.pg_arr, i);
        let a = page.state->Free2m_allc_ptr.view();
        assert(a == pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m) by {
            container_allocator_wf_allocator_2m_at(pre.ctn_mp, pre.thrd_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, pre.pg_arr, a);
        };
        let allocator = pre.allc_2m_mp.spec_index(a);
        allocator_objects_wf_at(pre.allc_2m_mp, a);
        if page.state->Free2m_state is PerCpuCache {
            let cpu = page.state->Free2m_state->PerCpuCache_cpu_id;
            allocator.cpu_caches.view_index_eq_element_value(); cache_len_fold_implies_ge_cache_len_at_index(allocator.cpu_caches.view(), cpu as int);
            allocator.cpu_caches.spec_index(cpu).view().view().linked_list.wf_implies_view_len_eq_len();
        } else {
            cache_len_fold_implies_nonneg(allocator.cpu_caches.view()); allocator.global_pool.view().wf_implies_view_len_eq_len();
        }
    }
}

/// A page owned by a container without processes, threads, or indirect threads and with zero 1G quota is not a free
/// 1G page: its 1G allocator holds no free page.
proof fn kill_container_retire_eof_no_free_1g_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g).quota.view().value == 0,
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
    ensures !(pre.pg_arr.spec_index(i).view().view().state is Free1g),
{
    let page = pre.pg_arr.spec_index(i).view().view();
    if page.state is Free1g {
        container_without_processes_or_threads_implies_allocator_quotas_eq_total_free_pages(pre, ctn_ptr);
        let a = page.state->Free1g_allc_ptr.view();
        let ptr = page_index2page_ptr(i);
        if page.state->Free1g_state is PerCpuCache {
            let cpu = page.state->Free1g_state->PerCpuCache_cpu_id;
            assert(index_valid(NUM_CPUS, cpu) && pre.allc_1g_mp.dom().contains(a) && pre.allc_1g_mp.spec_index(a).owning_ctn == ctn_ptr
                && pre.allc_1g_mp.spec_index(a).cpu_caches.spec_index(cpu).view().view().view().contains(ptr)) by {
                reveal(allocator_1g_free_lists_wf); reveal(allocator_cpu_cache_1g_pages_wf);
            };
        } else {
            assert(pre.allc_1g_mp.dom().contains(a) && pre.allc_1g_mp.spec_index(a).owning_ctn == ctn_ptr && pre.allc_1g_mp.spec_index(a).global_pool.view().view().contains(ptr)) by {
                reveal(allocator_1g_free_lists_wf); reveal(allocator_global_pool_1g_pages_wf); page_index_roundtrip();
            };
        }
        assert(a == pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g) by {
            container_allocator_wf_allocator_1g_at(pre.ctn_mp, pre.thrd_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, pre.pg_arr, a);
        };
        let allocator = pre.allc_1g_mp.spec_index(a);
        allocator_objects_wf_at(pre.allc_1g_mp, a);
        if page.state->Free1g_state is PerCpuCache {
            let cpu = page.state->Free1g_state->PerCpuCache_cpu_id;
            allocator.cpu_caches.view_index_eq_element_value(); cache_len_fold_implies_ge_cache_len_at_index(allocator.cpu_caches.view(), cpu as int);
            allocator.cpu_caches.spec_index(cpu).view().view().linked_list.wf_implies_view_len_eq_len();
        } else {
            cache_len_fold_implies_nonneg(allocator.cpu_caches.view()); allocator.global_pool.view().wf_implies_view_len_eq_len();
        }
    }
}

/// A page owned by a container without processes, threads, indirect threads, or quota is not free.
proof fn kill_container_retire_eof_no_free_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k).quota.view().value == 0,
        pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m).quota.view().value == 0,
        pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g).quota.view().value == 0,
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
    ensures !pre.pg_arr.spec_index(i).view().view().is_free(),
{
    kill_container_retire_eof_no_free_4k_page_at(pre, ctn_ptr, i); kill_container_retire_eof_no_free_2m_page_at(pre, ctn_ptr, i);
    kill_container_retire_eof_no_free_1g_page_at(pre, ctn_ptr, i);
}

/// A 2M head page owned by the retired container is one of its two 2M object pages.
proof fn kill_container_retire_eof_owned_head_2m_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
        page_state_2m_head_or_tail(pre.pg_arr.spec_index(i).view().view().state),
        !pre.pg_arr.spec_index(i).view().view().is_merged(),
    ensures
        i == page_ptr2page_index(ctn_ptr) || i == page_ptr2page_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
{
    let state = pre.pg_arr.spec_index(i).view().view().state;
    kill_container_retire_eof_no_free_page_at(pre, ctn_ptr, i); kill_container_retire_eof_no_mapped_page_at(pre, ctn_ptr, i);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, i); thread_staged_pages_wf_page_at(pre.thrd_mp, pre.pg_arr, i); page_index_roundtrip();
    if state is Owned2m { container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, state->Owned2m_thrd_ptr); }
}

/// A non-merged page the retired container `ctn_ptr` owns is one of its five 4K or two 2M object pages.
proof fn kill_container_retire_eof_owned_page_at(pre: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
        index_valid(NUM_PAGES, i),
        pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr,
        !pre.pg_arr.spec_index(i).view().view().is_merged(),
    ensures
        ({
            let ro = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
            ||| i == page_ptr2page_index(ro.sched_ptr) || i == page_ptr2page_index(ro.cpu_set) || i == page_ptr2page_index(ro.allc_ptr_4k)
            ||| i == page_ptr2page_index(ro.allc_ptr_2m) || i == page_ptr2page_index(ro.allc_ptr_1g)
            ||| i == page_ptr2page_index(ctn_ptr) || i == page_ptr2page_index(ro.pcid_allc_ptr)
        }),
{
    let state = pre.pg_arr.spec_index(i).view().view().state;
    page_index_roundtrip();
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, i); thread_staged_pages_wf_page_at(pre.thrd_mp, pre.pg_arr, i);
    kill_container_retire_eof_no_free_page_at(pre, ctn_ptr, i); kill_container_retire_eof_no_mapped_page_at(pre, ctn_ptr, i);
    kill_container_retire_eof_no_process_page_at(pre, ctn_ptr, i);
    if state is Owned4k || state is Owned2m || state is Owned1g {
        let t = if state is Owned4k { state->Owned4k_thrd_ptr } else if state is Owned2m { state->Owned2m_thrd_ptr } else { state->Owned1g_thrd_ptr };
        container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, t);
    }
    if state is Allocated2m {
        kill_container_retire_eof_owned_head_2m_at(pre, ctn_ptr, parent_ptr, owner_ptr, i);
    } else if state is Allocated4k {
        kill_container_retire_eof_no_endpoint(pre, ctn_ptr, page_index2page_ptr(i));
    }
}

/// Every non-merged page the retired container `ctn_ptr` owns is one of its object pages.
pub(crate) broadcast proof fn kill_container_retire_eof_owned_page(pre: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, i: PageIndex)
    requires
        pre.inv(),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        #![trigger kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr), pre.pg_arr.spec_index(i).view().view().owning_ctn]
        index_valid(NUM_PAGES, i) && pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr && !pre.pg_arr.spec_index(i).view().view().is_merged() ==> ({
            let ro = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
            ||| i == page_ptr2page_index(ro.sched_ptr) || i == page_ptr2page_index(ro.cpu_set) || i == page_ptr2page_index(ro.allc_ptr_4k)
            ||| i == page_ptr2page_index(ro.allc_ptr_2m) || i == page_ptr2page_index(ro.allc_ptr_1g)
            ||| i == page_ptr2page_index(ctn_ptr) || i == page_ptr2page_index(ro.pcid_allc_ptr)
        }),
{
    if index_valid(NUM_PAGES, i) && pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr && !pre.pg_arr.spec_index(i).view().view().is_merged() {
        kill_container_retire_eof_owned_page_at(pre, ctn_ptr, parent_ptr, owner_ptr, i);
    }
}
/// The retired container owns its object pages: five 4K pages for its scheduler, cpu set, and allocators and two 2M heads for itself and its PCID allocator, none an I/O page.
pub(crate) proof fn kill_container_retire_eof_object_pages(pre: KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        kill_container_retire_eof_target_empty(pre, ctn_ptr, parent_ptr, owner_ptr),
    ensures
        ({
            let ro = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
            let pages_4k = kill_container_retire_pages_4k(ro);
            let heads = kill_container_retire_heads(ctn_ptr, ro);
            &&& pages_4k[0] == page_ptr2page_index(ro.sched_ptr) && pages_4k[1] == page_ptr2page_index(ro.cpu_set) && pages_4k[2] == page_ptr2page_index(ro.allc_ptr_4k)
            &&& pages_4k[3] == page_ptr2page_index(ro.allc_ptr_2m) && pages_4k[4] == page_ptr2page_index(ro.allc_ptr_1g) && pages_4k.len() == 5
            &&& heads[0] == page_ptr2page_index(ctn_ptr) && heads[1] == page_ptr2page_index(ro.pcid_allc_ptr) && heads.len() == 2
            &&& page_ptr_valid(ro.sched_ptr) && page_ptr_valid(ro.cpu_set) && page_ptr_valid(ro.allc_ptr_4k) && page_ptr_valid(ro.allc_ptr_2m)
            &&& page_ptr_valid(ro.allc_ptr_1g) && page_ptr_valid(ctn_ptr) && page_ptr_2m_valid(ro.pcid_allc_ptr)
            &&& forall|k: int| #![trigger pages_4k[k]] 0 <= k < 5 ==> {
                let page = pre.pg_arr.spec_index(pages_4k[k]).view().view();
                &&& index_valid(NUM_PAGES, pages_4k[k])
                &&& page.owning_ctn == ctn_ptr
                &&& page.state is Allocated4k
            }
            &&& pre.pg_arr.spec_index(pages_4k[0]).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler })
            &&& pre.pg_arr.spec_index(pages_4k[1]).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet })
            &&& pre.pg_arr.spec_index(pages_4k[2]).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator })
            &&& pre.pg_arr.spec_index(pages_4k[3]).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator })
            &&& pre.pg_arr.spec_index(pages_4k[4]).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator })
            &&& forall|k: int| #![trigger heads[k]] 0 <= k < 2 ==> {
                let page = pre.pg_arr.spec_index(heads[k]).view().view();
                &&& page_index_2m_valid(heads[k])
                &&& page.owning_ctn == ctn_ptr
                &&& page.state is Allocated2m
            }
            &&& pre.pg_arr.spec_index(heads[0]).view().view().state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer })
            &&& pre.pg_arr.spec_index(heads[1]).view().view().state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator })
        }),
{
    let ro = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
    let pages_4k = kill_container_retire_pages_4k(ro);
    let heads = kill_container_retire_heads(ctn_ptr, ro);
    page_ptr_roundtrip(); page_index_roundtrip();
    container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, ctn_ptr); container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ctn_ptr); container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, ctn_ptr);
    scheduler_pages_wf_at(pre.sched_mp, pre.pg_arr, ro.sched_ptr); cpu_set_pages_wf_at(pre.cpu_set_mp, pre.pg_arr, ro.cpu_set);
    allocator_4k_pages_wf_at(pre.allc_4k_mp, pre.pg_arr, ro.allc_ptr_4k); allocator_2m_pages_wf_at(pre.allc_2m_mp, pre.pg_arr, ro.allc_ptr_2m);
    allocator_1g_pages_wf_at(pre.allc_1g_mp, pre.pg_arr, ro.allc_ptr_1g); pcid_allocator_pages_wf_at(pre.pcid_allc_mp, pre.pg_arr, ro.pcid_allc_ptr);
    container_pages_wf_container_at(pre.ctn_mp, pre.pg_arr, ctn_ptr);
    let c0 = pre.pg_arr.spec_index(pages_4k[0]).view().view().owning_ctn;
    let c1 = pre.pg_arr.spec_index(pages_4k[1]).view().view().owning_ctn;
    let c2 = pre.pg_arr.spec_index(pages_4k[2]).view().view().owning_ctn;
    let c3 = pre.pg_arr.spec_index(pages_4k[3]).view().view().owning_ctn;
    let c4 = pre.pg_arr.spec_index(pages_4k[4]).view().view().owning_ctn;
    let c6 = pre.pg_arr.spec_index(heads[1]).view().view().owning_ctn;
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, pages_4k[0]); container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, pages_4k[0]); container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, c0);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, pages_4k[1]); container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, pages_4k[1]); container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, c1);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, pages_4k[2]); container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, pages_4k[2]);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c2);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, pages_4k[3]); container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, pages_4k[3]);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c3);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, pages_4k[4]); container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, pages_4k[4]);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c4);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, heads[0]);
    page_object_owner_wf_at(pre.ctn_mp, pre.thrd_mp, pre.pg_arr, heads[1]); container_owned_pages_wf_backward_at(pre.ctn_mp, pre.pg_arr, heads[1]);
    container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, c6);
    page_array_wf_at(pre.pg_arr, pages_4k[0]); page_array_wf_at(pre.pg_arr, pages_4k[1]); page_array_wf_at(pre.pg_arr, pages_4k[2]); page_array_wf_at(pre.pg_arr, pages_4k[3]);
    page_array_wf_at(pre.pg_arr, pages_4k[4]); page_array_wf_at(pre.pg_arr, heads[0]); page_array_wf_at(pre.pg_arr, heads[1]);
    hugepage_2m_wf_head_at(pre.pg_arr, heads[0]); hugepage_2m_wf_head_at(pre.pg_arr, heads[1]);
}
} // verus!
