use vstd::prelude::*;
use crate::*;

verus! {
/// Clears the record `(pagetable, va)` of a non-empty 1G leaf from the page `pg_ptr`, whose last mapping it was, pushes the page through its free-list node at `node_addr` onto the global pool of the owner's 1G allocator `allc_ptr`, credits the thread's pending free 1G quota at `depth`, and
/// clears that leaf; every other non-empty entry of the table is unchanged.
#[verifier::opaque]
pub(super) open spec fn remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
) -> bool {
    let pg_idx = page_ptr2page_index(pg_ptr);
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
    let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable);
    let old_page = pre.pg_arr.spec_index(pg_idx).view();
    let new_page = post.pg_arr.spec_index(pg_idx).view();
    let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    let old_allocator = pre.allc_1g_mp.spec_index(allc_ptr);
    let new_allocator = post.allc_1g_mp.spec_index(allc_ptr);
    &&& post == (KernelK { pt_mp: post.pt_mp, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, allc_1g_mp: post.allc_1g_mp, ..pre })
    &&& post.pt_lower == pre.pt_lower
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, pagetable)
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).view().higher.cr3 == pre.pt_mp.spec_index(p).view().higher.cr3
        && post.pt_mp.spec_index(p).view().higher.pcid == pre.pt_mp.spec_index(p).view().higher.pcid && post.pt_mp.spec_index(p).view().higher.prc_ptr == pre.pt_mp.spec_index(p).view().higher.prc_ptr
    &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
        pre.pt_mp.dom().contains(p) && p != pagetable ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p)
    &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p).higher.pci.view()]
        pre.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).higher.pci.view() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).higher.pci.view()
    &&& post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread()
    &&& post.pt_mp.spec_index(pagetable).being_killed() == pre.pt_mp.spec_index(pagetable).being_killed()
    &&& post.pt_mp.spec_index(pagetable).view().lower_backup.view() == pre.pt_mp.spec_index(pagetable).view().lower_backup.view()
    &&& new_c.lower == old_c.lower
    &&& new_c.higher == (PageTableHigher { l3_tables: new_c.higher.l3_tables, mapping_1g: new_c.higher.mapping_1g, ..old_c.higher })
    &&& new_c.mapping_4k() == old_c.mapping_4k() && new_c.mapping_2m() == old_c.mapping_2m() && new_c.mapping_1g() == old_c.mapping_1g().remove(va)
    &&& new_c.page_closure() == old_c.page_closure()
    &&& forall|l4i: L4Index| #![trigger new_c.spec_resolve_mapping_l4(l4i)] old_c.kernel_l4_end() <= l4i && pei_valid(l4i) ==> new_c.spec_resolve_mapping_l4(l4i) == old_c.spec_resolve_mapping_l4(l4i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_resolve_mapping_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> new_c.spec_resolve_mapping_l3(l4i, l3i) == old_c.spec_resolve_mapping_l3(l4i, l3i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_resolve_mapping_1g_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && (l4i, l3i) != (spec_v2l4index(va), spec_v2l3index(va)) ==> new_c.spec_resolve_mapping_1g_l3(l4i, l3i) == old_c.spec_resolve_mapping_1g_l3(l4i, l3i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_resolve_mapping_l2(l4i, l3i, l2i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> new_c.spec_resolve_mapping_l2(l4i, l3i, l2i) == old_c.spec_resolve_mapping_l2(l4i, l3i, l2i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> new_c.spec_resolve_mapping_2m_l2(l4i, l3i, l2i) == old_c.spec_resolve_mapping_2m_l2(l4i, l3i, l2i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger new_c.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> new_c.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) == old_c.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i)
    &&& forall|l4i: L4Index| #![trigger new_c.spec_nonempty_l4(l4i)] old_c.kernel_l4_end() <= l4i && pei_valid(l4i) ==> new_c.spec_nonempty_l4(l4i) == old_c.spec_nonempty_l4(l4i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_nonempty_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) ==> new_c.spec_nonempty_l3(l4i, l3i) == old_c.spec_nonempty_l3(l4i, l3i)
    &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_nonempty_1g_l3(l4i, l3i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && (l4i, l3i) != (spec_v2l4index(va), spec_v2l3index(va)) ==> new_c.spec_nonempty_1g_l3(l4i, l3i) == old_c.spec_nonempty_1g_l3(l4i, l3i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_nonempty_l2(l4i, l3i, l2i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> new_c.spec_nonempty_l2(l4i, l3i, l2i) == old_c.spec_nonempty_l2(l4i, l3i, l2i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_nonempty_2m_l2(l4i, l3i, l2i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> new_c.spec_nonempty_2m_l2(l4i, l3i, l2i) == old_c.spec_nonempty_2m_l2(l4i, l3i, l2i)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
        old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) ==> new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) == old_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)
    &&& new_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is None
    &&& new_c.spec_resolve_mapping_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is None
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& forall|i: PageIndex|
        #![trigger pre.pg_arr.spec_index(i).view().view().state]
        #![trigger post.pg_arr.spec_index(i).view().view().state]
        index_valid(NUM_PAGES, i) ==> {
            &&& post.pg_arr.spec_index(i).view().view().state == if i == pg_idx { PageState::Free1g { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList } } else { pre.pg_arr.spec_index(i).view().view().state }
            &&& post.pg_arr.spec_index(i).view().view().owning_ctn == pre.pg_arr.spec_index(i).view().view().owning_ctn
            &&& (i != pg_idx ==> post.pg_arr.spec_index(i).view().view().mappings() == pre.pg_arr.spec_index(i).view().view().mappings())
        }
    &&& new_page.is_init() == old_page.is_init()
    &&& new_page.view_rodata() == old_page.view_rodata()
    &&& new_page.view_ghost() == old_page.view_ghost()
    &&& new_page.locking_thread() == old_page.locking_thread()
    &&& new_page.being_killed() == old_page.being_killed()
    &&& new_page.view().free_list_node_storage.addr() == node_addr
    &&& new_page.view() == (Page {
        state: PageState::Free1g { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList },
        mappings: Ghost(old_page.view().mappings().remove((pagetable, va))), ref_count: 0, free_list_node_storage: new_page.view().free_list_node_storage, ..old_page.view()
    })
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& forall|t: RwLockThreadPtr|
        #![trigger pre.thrd_mp.spec_index(t).view().temp_allc_cache_4k]
        #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_4k]
        #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_2m]
        #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_1g]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).view().temp_allc_cache_4k == pre.thrd_mp.spec_index(t).view().temp_allc_cache_4k
            &&& post.thrd_mp.spec_index(t).view().temp_allc_cache_2m == pre.thrd_mp.spec_index(t).view().temp_allc_cache_2m
            &&& post.thrd_mp.spec_index(t).view().temp_allc_cache_1g == pre.thrd_mp.spec_index(t).view().temp_allc_cache_1g
        }
    &&& new_thread.is_init() == old_thread.is_init()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view() == (Thread { direct_free_quota_pending_1g: new_thread.view().direct_free_quota_pending_1g, indirect_free_quota_pending_1g: new_thread.view().indirect_free_quota_pending_1g, ..old_thread.view() })
    &&& new_counter == old_counter + 1
    &&& new_thread.view().free_quota_pending_1g_at_depth(depth) == new_counter
    &&& new_thread.view().direct_free_quota_pending_1g.view() == old_thread.view().direct_free_quota_pending_1g.view() + if depth == old_thread.view().ctn_depth { 1int } else { 0int }
    &&& new_thread.view().indirect_free_quota_pending_1g.view()
        == if depth < old_thread.view().ctn_depth { old_thread.view().indirect_free_quota_pending_1g.view().update(depth as int, new_counter) } else { old_thread.view().indirect_free_quota_pending_1g.view() }
    &&& forall|t: RwLockThreadPtr|
        #![trigger pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_4k]
        #![trigger post.thrd_mp.spec_index(t).view().direct_free_quota_pending_4k]
        #![trigger thread_effective_quota_2m(pre.thrd_mp.spec_index(t))]
        #![trigger pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m]
        #![trigger pre.thrd_mp.spec_index(t).view().indirect_free_quota_pending_2m]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().direct_free_quota_pending_4k == pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_4k
            &&& post.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m == pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m
            &&& post.thrd_mp.spec_index(t).view().indirect_free_quota_pending_4k == pre.thrd_mp.spec_index(t).view().indirect_free_quota_pending_4k
            &&& post.thrd_mp.spec_index(t).view().indirect_free_quota_pending_2m == pre.thrd_mp.spec_index(t).view().indirect_free_quota_pending_2m
        }
    &&& post.allc_1g_mp.dom() == pre.allc_1g_mp.dom()
    &&& post.allc_1g_mp.unchanged_except(&pre.allc_1g_mp, allc_ptr)
    &&& forall|a: RwLockPageAllocatorPtr, p: PagePtr| #![trigger post.allc_1g_mp.spec_index(a).global_pool.view().view().contains(p)]
        pre.allc_1g_mp.dom().contains(a) ==> post.allc_1g_mp.spec_index(a).global_pool.view().view().contains(p)
            == (pre.allc_1g_mp.spec_index(a).global_pool.view().view().contains(p) || (a == allc_ptr && p == pg_ptr))
    &&& new_allocator.quota == old_allocator.quota
    &&& new_allocator.total_free_pgs.view() == old_allocator.total_free_pgs.view() + 1
    &&& new_allocator.global_pool.view().view() == old_allocator.global_pool.view().view().insert(0, pg_ptr)
    &&& new_allocator.global_pool.view().map() == old_allocator.global_pool.view().map().insert(node_addr, pg_ptr)
    &&& new_allocator.global_pool.locking_thread() == old_allocator.global_pool.locking_thread()
    &&& new_allocator.cpu_caches == old_allocator.cpu_caches
    &&& new_allocator.owning_ctn == old_allocator.owning_ctn
}

/// The process-management invariant closes after the thread is credited one pending free 1G quota at `depth`.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_process_management_inv(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_thread_process_management_fields(post.prc_mp, pre.thrd_mp, post.thrd_mp); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
}

/// The process and PCI-function links of the page tables close: no table changes its process or its PCI function array.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_process_links(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        pre.pt_mp.dom().contains(pagetable),
    ensures
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pagetable_pci_and_proc_ptr_unchanged_implies_pci_function_ownership_wf_preserved(pre.irt.view(), pre.prc_mp, pre.pt_mp, post.pt_mp); };
}

/// Mapped4k pages and the 4K leaves stay related after the last mapping of `pg_ptr`, the 1G leaf `va`, is cleared.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_mapped_4k_pages(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_1g_valid(va)
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is Some
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped1g
            &&& old_page.mappings().contains((pagetable, va))
        }),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.subsystems_inv(),
    ensures
        mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    pre.default_pagetable_wf_at(pagetable);
    assert(mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        broadcast use spec_va_4k_valid_index_roundtrip; reveal(mapped_4k_page_pagetable_wf); reveal(pagetable_lower_wf);
    };
}

/// Mapped2m pages and the 2M leaves stay related after the last mapping of `pg_ptr`, the 1G leaf `va`, is cleared.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_mapped_2m_pages(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_1g_valid(va)
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is Some
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped1g
            &&& old_page.mappings().contains((pagetable, va))
        }),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.subsystems_inv(),
    ensures
        mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    pre.default_pagetable_wf_at(pagetable);
    assert(mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        broadcast use spec_va_2m_valid_index_roundtrip; reveal(mapped_2m_page_pagetable_wf); reveal(pagetable_lower_wf);
    };
}

/// Mapped1g pages and the 1G leaves stay related after the last mapping of `pg_ptr`, the 1G leaf `va`, is cleared.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_mapped_1g_pages(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_1g_valid(va)
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is Some
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped1g
            &&& old_page.mappings().contains((pagetable, va))
        }),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.subsystems_inv(),
    ensures
        mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    pre.default_pagetable_wf_at(pagetable);
    assert(mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        broadcast use spec_va_1g_valid_index_roundtrip, spec_index2va_2m_valid; reveal(mapped_1g_page_pagetable_wf); reveal(pagetable_lower_wf);
    };
}

/// The relations of pages to containers, IOMMU tables and processes close after the last mapping of `pg_ptr`, the non-empty 1G
/// leaf `va`, is dropped and cleared.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_page_relations(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_1g_valid(va)
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is Some
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped1g
            &&& old_page.mappings().contains((pagetable, va))
        }),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        post.subsystems_inv(),
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
    ensures
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    page_array_wf_at(pre.pg_arr, pg_idx);
    pre.default_pagetable_wf_at(pagetable);
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); };
    remove_last_nonempty_1g_mapping_to_allocator_eof_process_links(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
}

/// The 1G allocator relations close after `pg_ptr` enters the head of the owner allocator's global pool.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_free_1g_pages(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize, owner: RwLockContainerPtr,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.state is Mapped1g
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& pre.allc_1g_mp.dom().contains(allc_ptr)
            &&& !pre.allc_1g_mp.spec_index(allc_ptr).global_pool.view().map().dom().contains(node_addr)
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g == allc_ptr
        }),
        post.subsystems_inv(),
        forall|a: RwLockPageAllocatorPtr, c: CpuId| #![trigger post.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c)] #![trigger pre.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c)]
            pre.allc_1g_mp.dom().contains(a) && a != allc_ptr ==> post.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c).view().view().view() == pre.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c).view().view().view(),
    ensures
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
        allocator_1g_cpu_caches_empty_wf(post.allc_1g_mp),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_allocator_wf); };
    assert(allocator_free_page_ptrs_wf(post.allc_1g_mp)) by { reveal(allocator_free_page_ptrs_wf); };
    assert(allocator_1g_cpu_caches_empty_wf(post.allc_1g_mp)) by { reveal(allocator_1g_cpu_caches_empty_wf); };
    assert(allocator_cpu_cache_1g_pages_wf(post.allc_1g_mp, post.pg_arr)) by { reveal(allocator_1g_free_lists_wf); reveal(allocator_cpu_cache_1g_pages_wf); };
    assert(allocator_global_pool_1g_pages_wf(post.allc_1g_mp, post.pg_arr)) by {
        reveal(allocator_1g_free_lists_wf); reveal(allocator_global_pool_1g_pages_wf); reveal(container_allocator_wf); reveal(allocator_free_page_ptrs_wf);
        seq_insert_head_implies_contains::<PagePtr>(); page_ptr_roundtrip(); page_index_roundtrip();
    };
    reveal(allocator_1g_free_lists_wf);
}

/// The page ownership relations close after the 1G head `pg_ptr` turns from a mapped page into a free page of the owner allocator; its tails stay merged into it.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_page_owners(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        page_ptr_valid(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state is Mapped1g,
        post.subsystems_inv(),
    ensures
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    let pg_idx = page_ptr2page_index(pg_ptr);
    assert(index_valid(NUM_PAGES, pg_idx)) by { page_ptr_valid_implies_page_index_valid(); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { reveal(hugepage_1g_wf); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
        thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
    };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by { container_allocator_free_4k_page_wf_preserved_for_nonfree_page_change(post.allc_4k_mp, pre.pg_arr, post.pg_arr, pg_idx); };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, pg_idx); };
}

/// The allocator quota and kill-retire relations close after the freed page's quota unit moves to the thread's pending free 1G counter at the owner's `depth`.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize, owner: RwLockContainerPtr,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
            &&& pre.allc_1g_mp.dom().contains(allc_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& old_thread.locking_thread() is Write
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().depth == depth
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g == allc_ptr
            &&& depth <= old_thread.view().ctn_depth
            &&& (if depth == old_thread.view().ctn_depth { owner == old_thread.view().owning_ctn } else { old_thread.view().upper_ctn_seq.view().spec_index(depth as int) == owner })
            &&& old_counter == old_thread.view().free_quota_pending_1g_at_depth(depth)
        }),
        post.subsystems_inv(),
    ensures
        container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
        reveal(container_allocator_quota_sum_1g_wf); reveal(container_allocator_wf); reveal(container_thread_wf); reveal(container_uppertree_seq_wf); reveal(thread_objects_wf);
        unchanged_members_implies_thread_effective_quota_1g_fold_sum_eq_forall();
        thread_pending_1g_change_at_one_thread_implies_folds_change_by(thrd_ptr, if depth == pre.thrd_mp.spec_index(thrd_ptr).view().ctn_depth { 1int } else { 0int }, depth as int,
            if depth < pre.thrd_mp.spec_index(thrd_ptr).view().ctn_depth { 1int } else { 0int });
    };
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
        container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
    };
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
        container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
    };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
        container_thread_wf_thread_at(pre.ctn_mp, pre.thrd_mp, thrd_ptr); container_thread_wf_uppertree_at(pre.ctn_mp, pre.thrd_mp, thrd_ptr);
        if depth < thread.ctn_depth {
            assert(thread.upper_ctn_seq.view().contains(owner)) by { container_objects_wf_at(pre.ctn_mp, thread.owning_ctn); };
            container_uppertree_seq_wf_at(pre.rt_ctn, pre.ctn_mp, thread.owning_ctn, owner);
        }
        reveal(container_kill_retire_wf);
    };
}

/// `remove_last_nonempty_1g_mapping_to_allocator` EOF: the CPU TLB and paging-structure caches stay consistent after the non-empty 1G leaf `va` of `pagetable` is cleared: its root does not resolve or the leaf is hidden, and the table lists no CPU stale, so no TLB entry or cached directory entry
/// names it.
proof fn remove_last_nonempty_1g_mapping_to_allocator_eof_cpu_caches(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr,
    old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        pre.pt_mp.dom().contains(pagetable),
        va_1g_valid(va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is Some,
        pre.pt_mp.spec_index(pagetable).view().higher.kernel_l4_end <= spec_v2l4index(va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l4(spec_v2l4index(va)) is None
            || !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.perm.present,
        pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
    ensures
        cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
        cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush),
{
    cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb);
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable); pagetable_lower_wf_at(post.pt_mp, post.pt_lower.view(), pagetable);
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        reveal(cpu_tlb_wf); reveal(WholePageTable::wf_mapping_4k); reveal(WholePageTable::wf_mapping_2m); reveal(PageTableHigher::wf_mapping_1g);
        broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip;
    };
    assert(cpu_structure_cache_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
}

/// EOF closure of `remove_last_nonempty_1g_mapping_to_allocator`: the non-empty 1G leaf `va` and its record leave together, so the freed page carries no other record and no CPU caches it, the page heads the owner's 1G global pool, and its quota unit moves to the thread's pending 1G counter at the
/// owner's depth.
pub(super) proof fn remove_last_nonempty_1g_mapping_to_allocator_eof(
    pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, va: VAddr, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, depth: usize,
    allc_ptr: RwLockPageAllocatorPtr, old_counter: usize, new_counter: usize, node_addr: usize,
)
    requires
        pre.inv(),
        remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr),
        ({
            let old_page = pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view();
            let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
            let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
            &&& pre.pt_mp.dom().contains(pagetable)
            &&& va_1g_valid(va)
            &&& pre.pt_mp.spec_index(pagetable).view().higher.kernel_l4_end <= spec_v2l4index(va)
            &&& old_c.spec_resolve_mapping_l4(spec_v2l4index(va)) is None || !old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.perm.present
            &&& pre.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty()
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va)) is Some
            &&& old_c.spec_nonempty_1g_l3(spec_v2l4index(va), spec_v2l3index(va))->0.addr == pg_ptr
            &&& page_ptr_valid(pg_ptr)
            &&& old_page.ref_count == 1
            &&& old_page.state is Mapped1g
            &&& old_page.mappings().contains((pagetable, va))
            &&& old_page.owning_ctn == owner
            &&& old_page.free_list_node_storage.addr() == node_addr
            &&& pre.allc_1g_mp.dom().contains(allc_ptr)
            &&& !pre.allc_1g_mp.spec_index(allc_ptr).global_pool.view().map().dom().contains(node_addr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& old_thread.locking_thread() is Write
            &&& pre.ctn_mp.dom().contains(owner)
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().depth == depth
            &&& pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_1g == allc_ptr
            &&& depth <= old_thread.view().ctn_depth
            &&& (if depth == old_thread.view().ctn_depth { owner == old_thread.view().owning_ctn } else { old_thread.view().upper_ctn_seq.view().spec_index(depth as int) == owner })
            &&& old_counter == old_thread.view().free_quota_pending_1g_at_depth(depth)
        }),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().inv(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.spec_index(thrd_ptr).inv(),
        post.allc_1g_mp.perms_wf(),
        post.allc_1g_mp.spec_index(allc_ptr).wf(),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
    ensures
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    reveal(remove_last_nonempty_1g_mapping_to_allocator_eof_transition_framing);
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip; };
    assert(post.subsystems_inv()) by {
        reveal(page_array_wf); reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked);
        reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(allocator_objects_wf); reveal(thread_ipc_transit_wf);
        reveal(pagetable_table_stale_cpus_only_when_wlocked);
    };
    remove_last_nonempty_1g_mapping_to_allocator_eof_mapped_4k_pages(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    remove_last_nonempty_1g_mapping_to_allocator_eof_mapped_2m_pages(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    remove_last_nonempty_1g_mapping_to_allocator_eof_mapped_1g_pages(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    remove_last_nonempty_1g_mapping_to_allocator_eof_page_relations(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    remove_last_nonempty_1g_mapping_to_allocator_eof_free_1g_pages(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr, owner);
    remove_last_nonempty_1g_mapping_to_allocator_eof_page_owners(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    remove_last_nonempty_1g_mapping_to_allocator_eof_allocator_quota_wf(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr, owner);
    assert(post.memory_management_inv()) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    remove_last_nonempty_1g_mapping_to_allocator_eof_process_management_inv(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    remove_last_nonempty_1g_mapping_to_allocator_eof_cpu_caches(pre, post, pagetable, va, pg_ptr, thrd_ptr, depth, allc_ptr, old_counter, new_counter, node_addr);
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
    let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable);
    assert(new_c.to_u(LockStateU::Unlocked).mapping_1g =~= old_c.to_u(LockStateU::Unlocked).mapping_1g) by {
        broadcast use spec_va_1g_valid_index_roundtrip; pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), pagetable); old_c.higher.wf_mapping_1g_at(spec_v2l4index(va), spec_v2l3index(va));
    };
    broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive;
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post)) by {
        broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_allocator_wf); };
}
}
