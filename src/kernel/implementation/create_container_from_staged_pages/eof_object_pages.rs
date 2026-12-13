use vstd::prelude::*;
use crate::*;
use super::*;

verus! {
pub(super) proof fn publish_staged_container_root_eof_object_pages_allocators_pagetable(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(allocator_4k_pages_wf(post.allc_4k_mp, post.pg_arr)) by {
        assert(allocator_4k_pages_page2allocator_wf(pre.allc_4k_mp, pre.pg_arr)) by { reveal(allocator_4k_pages_wf); };
        assert(allocator_4k_pages_allocator2page_wf(pre.allc_4k_mp, pre.pg_arr)) by { reveal(allocator_4k_pages_wf); };
        assert(allocator_4k_pages_page2allocator_wf(post.allc_4k_mp, post.pg_arr)) by { page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; };
        assert(allocator_4k_pages_allocator2page_wf(post.allc_4k_mp, post.pg_arr)) by { page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; };
        reveal(allocator_4k_pages_wf);
    };
    assert(allocator_2m_pages_wf(post.allc_2m_mp, post.pg_arr)) by {
        assert(allocator_2m_pages_page2allocator_wf(pre.allc_2m_mp, pre.pg_arr)) by { reveal(allocator_2m_pages_wf); };
        assert(allocator_2m_pages_allocator2page_wf(pre.allc_2m_mp, pre.pg_arr)) by { reveal(allocator_2m_pages_wf); };
        assert(allocator_2m_pages_page2allocator_wf(post.allc_2m_mp, post.pg_arr)) by { page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; };
        assert(allocator_2m_pages_allocator2page_wf(post.allc_2m_mp, post.pg_arr)) by { page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; };
        reveal(allocator_2m_pages_wf);
    };
    assert(allocator_1g_pages_wf(post.allc_1g_mp, post.pg_arr)) by {
        assert(allocator_1g_pages_page2allocator_wf(pre.allc_1g_mp, pre.pg_arr)) by { reveal(allocator_1g_pages_wf); };
        assert(allocator_1g_pages_allocator2page_wf(pre.allc_1g_mp, pre.pg_arr)) by { reveal(allocator_1g_pages_wf); };
        assert(allocator_1g_pages_page2allocator_wf(post.allc_1g_mp, post.pg_arr)) by { page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; };
        assert(allocator_1g_pages_allocator2page_wf(post.allc_1g_mp, post.pg_arr)) by { page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; };
        reveal(allocator_1g_pages_wf);
    };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        assert(pagetable_root_page_page2table_wf(pre.pt_mp, pre.pg_arr)) by { reveal(pagetable_pages_wf); };
        assert(pagetable_closure_page_page2table_wf(pre.pt_mp, pre.pt_lower.view(), pre.pg_arr)) by { reveal(pagetable_pages_wf); };
        assert(pagetable_root_page_table2page_wf(pre.pt_mp, pre.pg_arr)) by { reveal(pagetable_pages_wf); };
        assert(pagetable_closure_page_table2page_wf(pre.pt_mp, pre.pt_lower.view(), pre.pg_arr)) by { reveal(pagetable_pages_wf); };
        assert(pagetable_root_page_page2table_wf(post.pt_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); };
        assert(pagetable_closure_page_page2table_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
            broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
        };
        assert(pagetable_root_page_table2page_wf(post.pt_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); };
        assert(pagetable_closure_page_table2page_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { broadcast use publish_staged_container_root_eof_existing_pagetable_closure_page_backward; };
        reveal(pagetable_pages_wf);
    };
}

pub(super) proof fn publish_staged_container_root_eof_object_pages_process_thread_iommu_endpoint(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        process_pages_wf(post.prc_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); reveal(process_pages_wf); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; reveal(iommu_table_pages_wf); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
}

pub(super) proof fn publish_staged_container_root_eof_object_pages_scheduler_cpu_set(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); reveal(scheduler_pages_wf); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); reveal(cpu_set_pages_wf); };
}

/// EOF closure of `publish_staged_container_root`: every PCID-allocator page holds an allocator.
proof fn publish_staged_container_root_eof_object_pages_pcid_allocator_pages(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|p_i: PageIndex| #![trigger post.pg_arr.spec_index(p_i).view().view().state] index_valid(NUM_PAGES, p_i)
            && (post.pg_arr.spec_index(p_i).view().view().state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator })
            ==> post.pcid_allc_mp.dom().contains(page_index2page_ptr(p_i)),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip(); reveal(pcid_allocator_pages_wf);
}

/// EOF closure of `publish_staged_container_root`: every PCID allocator sits on a PCID-allocator page.
proof fn publish_staged_container_root_eof_object_pages_pcid_allocator_allocators(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures
        forall|pa: RwLockPcidAllocatorPtr| #![trigger post.pcid_allc_mp.dom().contains(pa)] post.pcid_allc_mp.dom().contains(pa)
            ==> page_ptr_valid(pa) && (post.pg_arr.spec_index(page_ptr2page_index(pa)).view().view().state matches PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_2m_valid_implies_page_index_2m_valid(pcid_allocator_page);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); page_index_roundtrip(); reveal(pcid_allocator_pages_wf);
}

pub(super) proof fn publish_staged_container_root_eof_object_pages_pcid_allocator(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
{
    publish_staged_container_root_eof_object_pages_pcid_allocator_pages(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    publish_staged_container_root_eof_object_pages_pcid_allocator_allocators(
        pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
        allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
        allocator_quota_4k, process_quota_4k,
    );
    reveal(pcid_allocator_pages_wf);
}

pub(super) proof fn publish_staged_container_root_eof_object_pages_container_process_pagetable(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
    ensures container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by {
        broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
        reveal(process_pagetable_wf); reveal(container_owned_pages_wf); reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf);
        reveal(mapped_1g_page_pagetable_wf); reveal(container_process_page_pagetable_wf);
    };
}

pub(super) proof fn publish_staged_container_root_eof_object_pages_iommu(
    pre: KernelK, post: KernelK, parent_ctn_ptr: RwLockContainerPtr, current_thrd_ptr: RwLockThreadPtr, container_page: PagePtr,
    pcid_allocator_page: PagePtr, allocator_4k_page: PagePtr, allocator_2m_page: PagePtr, allocator_1g_page: PagePtr,
    scheduler_page: PagePtr, cpu_set_page: PagePtr, process_page: PagePtr, pagetable_page: PagePtr, l4_page: PagePtr, thread_page: PagePtr,
    funding_pages: Seq<PagePtr>, allocator_quota_4k: usize, process_quota_4k: usize,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        page_ptr_2m_valid(container_page),
        page_ptr_2m_valid(pcid_allocator_page),
        page_ptr_valid(allocator_4k_page),
        page_ptr_valid(allocator_2m_page),
        page_ptr_valid(allocator_1g_page),
        page_ptr_valid(scheduler_page),
        page_ptr_valid(cpu_set_page),
        page_ptr_valid(process_page),
        page_ptr_valid(pagetable_page),
        page_ptr_valid(l4_page),
        page_ptr_valid(thread_page),
        publish_staged_container_root_eof_transition_framing(
            pre, post, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
        publish_staged_container_root_eof_preconditions(
            pre, parent_ctn_ptr, current_thrd_ptr, container_page, pcid_allocator_page, allocator_4k_page, allocator_2m_page,
            allocator_1g_page, scheduler_page, cpu_set_page, process_page, pagetable_page, l4_page, thread_page, funding_pages,
            allocator_quota_4k, process_quota_4k,
        ),
    ensures page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
{
    hide(Seq::contains);
    reveal(publish_staged_container_root_eof_transition_framing);
    assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by {
        broadcast use publish_staged_container_root_eof_unmodified_object_page_state_eq; reveal(page_mappings_iommu_table_wf); reveal(iommu_table_objects_wf); reveal(container_owned_pages_wf);
        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
    };
}
}
