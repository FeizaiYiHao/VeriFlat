//! The page partition: at an atomic-section boundary every page index has one state, and the holders that state names
//! (container, allocator list, thread temp cache, page-table and IOMMU-table leaves, kernel object or table node) are the
//! only holders of the page.
use vstd::prelude::*;
use crate::*;

verus! {
/// Page `p_i`, unless it is a merged tail, is listed by its owning container, which is live, and by no other container. A
/// merged tail is listed exactly by the owner of its region's head. An unavailable page belongs to a container without a parent.
pub proof fn kernel_inv_implies_page_owner_unique_at(k: KernelK, p_i: PageIndex, c: RwLockContainerPtr)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            &&& !page.is_merged() ==> k.ctn_mp.dom().contains(page.owning_container) && k.ctn_mp.spec_index(page.owning_container).view().owned_pages.view().contains(pg_ptr)
            &&& !page.is_merged() && k.ctn_mp.dom().contains(c) && k.ctn_mp.spec_index(c).view().owned_pages.view().contains(pg_ptr) ==> c == page.owning_container
            &&& page.state is Unavailable ==> k.ctn_mp.spec_index(page.owning_container).view_rodata().view().parent is None
        }),
        ({
            let pg_ptr = page_index2page_ptr(p_i);
            let h = spec_page_index_truncate_2m(p_i);
            let head = k.pg_arr.spec_index(h).view().view();
            k.pg_arr.spec_index(p_i).view().view().state is Merged2m ==> {
                &&& index_valid(NUM_PAGES, h) && h != p_i && page_state_2m_head_or_tail(head.state) && !head.is_merged()
                &&& k.ctn_mp.dom().contains(head.owning_container) && k.ctn_mp.spec_index(head.owning_container).view().owned_pages.view().contains(pg_ptr)
                &&& k.ctn_mp.dom().contains(c) && k.ctn_mp.spec_index(c).view().owned_pages.view().contains(pg_ptr) ==> c == head.owning_container
            }
        }),
        ({
            let pg_ptr = page_index2page_ptr(p_i);
            let h = spec_page_index_truncate_1g(p_i);
            let head = k.pg_arr.spec_index(h).view().view();
            k.pg_arr.spec_index(p_i).view().view().state is Merged1g ==> {
                &&& index_valid(NUM_PAGES, h) && h != p_i && page_state_1g_head_or_tail(head.state) && !head.is_merged()
                &&& k.ctn_mp.dom().contains(head.owning_container) && k.ctn_mp.spec_index(head.owning_container).view().owned_pages.view().contains(pg_ptr)
                &&& k.ctn_mp.dom().contains(c) && k.ctn_mp.spec_index(c).view().owned_pages.view().contains(pg_ptr) ==> c == head.owning_container
            }
        }),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    let pg_ptr = page_index2page_ptr(p_i);
    page_index_roundtrip(); page_object_owner_wf_at(k.ctn_mp, k.thrd_mp, k.pg_arr, p_i);
    if !page.is_merged() {
        container_owned_pages_wf_backward_at(k.ctn_mp, k.pg_arr, p_i);
        assert(k.ctn_mp.dom().contains(c) && k.ctn_mp.spec_index(c).view().owned_pages.view().contains(pg_ptr) ==> c == page.owning_container) by { reveal(container_owned_pages_wf); };
    } else if page.state is Merged2m {
        let h = spec_page_index_truncate_2m(p_i);
        assert(h <= p_i && p_i < h + 0x200) by (nonlinear_arith) requires h == (p_i / 512usize * 512usize) as usize, p_i < NUM_PAGES;
        assert(page_state_2m_head_or_tail(k.pg_arr.spec_index(h).view().view().state) && !k.pg_arr.spec_index(h).view().view().is_merged()) by { reveal(hugepage_2m_wf); };
        container_owned_pages_wf_backward_at(k.ctn_mp, k.pg_arr, h);
        assert(spec_page_index_merge_2m_valid(h, p_i) && k.ctn_mp.spec_index(k.pg_arr.spec_index(h).view().view().owning_container).view().owned_pages.view().contains(pg_ptr)
            && (k.ctn_mp.dom().contains(c) && k.ctn_mp.spec_index(c).view().owned_pages.view().contains(pg_ptr) ==> c == k.pg_arr.spec_index(h).view().view().owning_container))
            by { reveal(container_owned_pages_wf); };
    } else {
        let h = spec_page_index_truncate_1g(p_i);
        assert(h <= p_i && p_i < h + 0x40000) by (nonlinear_arith) requires h == (p_i / 512usize / 512usize * 512usize * 512usize) as usize, p_i < NUM_PAGES;
        assert(page_state_1g_head_or_tail(k.pg_arr.spec_index(h).view().view().state) && !k.pg_arr.spec_index(h).view().view().is_merged()) by { reveal(hugepage_1g_wf); };
        container_owned_pages_wf_backward_at(k.ctn_mp, k.pg_arr, h);
        assert(spec_page_index_merge_1g_valid(h, p_i) && k.ctn_mp.spec_index(k.pg_arr.spec_index(h).view().view().owning_container).view().owned_pages.view().contains(pg_ptr)
            && (k.ctn_mp.dom().contains(c) && k.ctn_mp.spec_index(c).view().owned_pages.view().contains(pg_ptr) ==> c == k.pg_arr.spec_index(h).view().view().owning_container))
            by { reveal(container_owned_pages_wf); };
    }
}

/// A free page `p_i` sits in exactly the global pool or CPU cache its state names, of the allocator its state names, which is its
/// owner's allocator of that size. Conversely, any allocator list `(a, cpu_id)` of any size that holds `p_i` is the one its state names.
pub proof fn kernel_inv_implies_free_page_in_named_allocator_list_at(k: KernelK, p_i: PageIndex, a: RwLockPageAllocatorPtr, cpu_id: CpuId)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let allc = page.state->Free4k_allocator_ptr.view();
            let cpu = page.state->Free4k_state->PerCpuCache_cpu_id;
            page.state is Free4k ==> {
                &&& k.allc_4k_mp.dom().contains(allc) && k.allc_4k_mp.spec_index(allc).owning_container == page.owning_container
                &&& k.ctn_mp.dom().contains(page.owning_container) && k.ctn_mp.spec_index(page.owning_container).view_rodata().view().allocator_ptr_4k == allc
                &&& page.state->Free4k_state is GlobalList ==> k.allc_4k_mp.spec_index(allc).global_pool.view().view().contains(pg_ptr)
                &&& page.state->Free4k_state is PerCpuCache ==> index_valid(NUM_CPUS, cpu) && k.allc_4k_mp.spec_index(allc).cpu_caches.spec_index(cpu).view().view().view().contains(pg_ptr)
            }
        }),
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let allc = page.state->Free2m_allocator_ptr.view();
            let cpu = page.state->Free2m_state->PerCpuCache_cpu_id;
            page.state is Free2m ==> {
                &&& k.allc_2m_mp.dom().contains(allc) && k.allc_2m_mp.spec_index(allc).owning_container == page.owning_container
                &&& k.ctn_mp.dom().contains(page.owning_container) && k.ctn_mp.spec_index(page.owning_container).view_rodata().view().allocator_ptr_2m == allc
                &&& page.state->Free2m_state is GlobalList ==> k.allc_2m_mp.spec_index(allc).global_pool.view().view().contains(pg_ptr)
                &&& page.state->Free2m_state is PerCpuCache ==> index_valid(NUM_CPUS, cpu) && k.allc_2m_mp.spec_index(allc).cpu_caches.spec_index(cpu).view().view().view().contains(pg_ptr)
            }
        }),
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let allc = page.state->Free1g_allocator_ptr.view();
            page.state is Free1g ==> {
                &&& page.state->Free1g_state is GlobalList
                &&& k.allc_1g_mp.dom().contains(allc) && k.allc_1g_mp.spec_index(allc).owning_container == page.owning_container
                &&& k.ctn_mp.dom().contains(page.owning_container) && k.ctn_mp.spec_index(page.owning_container).view_rodata().view().allocator_ptr_1g == allc
                &&& k.allc_1g_mp.spec_index(allc).global_pool.view().view().contains(page_index2page_ptr(p_i))
            }
        }),
        k.allc_4k_mp.dom().contains(a) && k.allc_4k_mp.spec_index(a).global_pool.view().view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(a), state: FreePageAllocatorState::GlobalList }),
        k.allc_4k_mp.dom().contains(a) && index_valid(NUM_CPUS, cpu_id) && k.allc_4k_mp.spec_index(a).cpu_caches.spec_index(cpu_id).view().view().view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Free4k { allocator_ptr: Ghost(a), state: FreePageAllocatorState::PerCpuCache { cpu_id } }),
        k.allc_2m_mp.dom().contains(a) && k.allc_2m_mp.spec_index(a).global_pool.view().view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Free2m { allocator_ptr: Ghost(a), state: FreePageAllocatorState::GlobalList }),
        k.allc_2m_mp.dom().contains(a) && index_valid(NUM_CPUS, cpu_id) && k.allc_2m_mp.spec_index(a).cpu_caches.spec_index(cpu_id).view().view().view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Free2m { allocator_ptr: Ghost(a), state: FreePageAllocatorState::PerCpuCache { cpu_id } }),
        k.allc_1g_mp.dom().contains(a) && k.allc_1g_mp.spec_index(a).global_pool.view().view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Free1g { allocator_ptr: Ghost(a), state: FreePageAllocatorState::GlobalList }),
        k.allc_1g_mp.dom().contains(a) && index_valid(NUM_CPUS, cpu_id) ==> !k.allc_1g_mp.spec_index(a).cpu_caches.spec_index(cpu_id).view().view().view().contains(page_index2page_ptr(p_i)),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    let pg_ptr = page_index2page_ptr(p_i);
    page_index_roundtrip(); allocator_4k_free_lists_wf_at(k.allc_4k_mp, k.pg_arr, p_i); allocator_2m_free_lists_wf_at(k.allc_2m_mp, k.pg_arr, p_i);
    if page.state is Free1g {
        let allc = page.state->Free1g_allocator_ptr.view();
        if page.state->Free1g_state is PerCpuCache {
            let cpu = page.state->Free1g_state->PerCpuCache_cpu_id;
            assert(index_valid(NUM_CPUS, cpu) && k.allc_1g_mp.dom().contains(allc) && k.allc_1g_mp.spec_index(allc).cpu_caches.spec_index(cpu).view().view().view().contains(pg_ptr))
                by { reveal(allocator_1g_free_lists_wf); reveal(allocator_cpu_cache_1g_pages_wf); };
            allocator_1g_cpu_caches_empty_wf_at(k.allc_1g_mp, allc, cpu);
        }
        assert(k.allc_1g_mp.dom().contains(allc) && k.allc_1g_mp.spec_index(allc).owning_container == page.owning_container && k.allc_1g_mp.spec_index(allc).global_pool.view().view().contains(pg_ptr))
            by { reveal(allocator_1g_free_lists_wf); reveal(allocator_global_pool_1g_pages_wf); };
    }
    assert(page.is_free() ==> k.ctn_mp.dom().contains(page.owning_container) && {
        &&& page.state is Free4k ==> k.ctn_mp.spec_index(page.owning_container).view_rodata().view().allocator_ptr_4k == page.state->Free4k_allocator_ptr.view()
        &&& page.state is Free2m ==> k.ctn_mp.spec_index(page.owning_container).view_rodata().view().allocator_ptr_2m == page.state->Free2m_allocator_ptr.view()
        &&& page.state is Free1g ==> k.ctn_mp.spec_index(page.owning_container).view_rodata().view().allocator_ptr_1g == page.state->Free1g_allocator_ptr.view()
    }) by { reveal(container_allocator_wf); };
    if k.allc_4k_mp.dom().contains(a) {
        allocator_4k_free_lists_wf_global_at(k.allc_4k_mp, k.pg_arr, a, pg_ptr);
        if index_valid(NUM_CPUS, cpu_id) { allocator_4k_free_lists_wf_cache_at(k.allc_4k_mp, k.pg_arr, a, cpu_id, pg_ptr); }
    }
    if k.allc_2m_mp.dom().contains(a) {
        allocator_2m_free_lists_wf_global_at(k.allc_2m_mp, k.pg_arr, a, pg_ptr);
        if index_valid(NUM_CPUS, cpu_id) { allocator_2m_free_lists_wf_cache_at(k.allc_2m_mp, k.pg_arr, a, cpu_id, pg_ptr); }
    }
    if k.allc_1g_mp.dom().contains(a) {
        allocator_1g_free_lists_wf_global_at(k.allc_1g_mp, k.pg_arr, a, pg_ptr);
        if index_valid(NUM_CPUS, cpu_id) { allocator_1g_cpu_caches_empty_wf_at(k.allc_1g_mp, a, cpu_id); }
    }
}

/// A staged page `p_i` sits in exactly the temp cache of the thread its state names, a live, write-locked thread, and belongs to
/// that thread's container or to a live, unmarked container write-held by the same holder. Any thread whose temp cache holds `p_i`
/// is the one its state names.
pub proof fn kernel_inv_implies_staged_page_in_named_thread_cache_at(k: KernelK, p_i: PageIndex, t: RwLockThreadPtr)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thread_ptr } else if page.state is Owned2m { page.state->Owned2m_thread_ptr } else { page.state->Owned1g_thread_ptr };
            let thread = k.thrd_mp.spec_index(thrd_ptr);
            let owner = k.ctn_mp.spec_index(page.owning_container);
            page.is_owned() ==> {
                &&& k.thrd_mp.dom().contains(thrd_ptr)
                &&& thread.locking_thread() is Write
                &&& page.state is Owned4k ==> thread.view().temp_alloc_cache_4k.view().contains(pg_ptr)
                &&& page.state is Owned2m ==> thread.view().temp_alloc_cache_2m.view().contains(pg_ptr)
                &&& page.state is Owned1g ==> thread.view().temp_alloc_cache_1g.view().contains(pg_ptr)
                &&& page.owning_container == thread.view().owning_container
                    || (owner.locking_thread() is Write && owner.locking_thread()->Write_thread_id == thread.locking_thread()->Write_thread_id && !owner.being_killed())
            }
        }),
        k.thrd_mp.dom().contains(t) && k.thrd_mp.spec_index(t).view().temp_alloc_cache_4k.view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Owned4k { thread_ptr: t }),
        k.thrd_mp.dom().contains(t) && k.thrd_mp.spec_index(t).view().temp_alloc_cache_2m.view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Owned2m { thread_ptr: t }),
        k.thrd_mp.dom().contains(t) && k.thrd_mp.spec_index(t).view().temp_alloc_cache_1g.view().contains(page_index2page_ptr(p_i))
            ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Owned1g { thread_ptr: t }),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    let pg_ptr = page_index2page_ptr(p_i);
    page_index_roundtrip(); page_object_owner_wf_at(k.ctn_mp, k.thrd_mp, k.pg_arr, p_i);
    if page.is_owned() {
        let thrd_ptr = if page.state is Owned4k { page.state->Owned4k_thread_ptr } else if page.state is Owned2m { page.state->Owned2m_thread_ptr } else { page.state->Owned1g_thread_ptr };
        let thread = k.thrd_mp.spec_index(thrd_ptr).view();
        assert({
            &&& k.thrd_mp.dom().contains(thrd_ptr)
            &&& page.state is Owned4k ==> thread.temp_alloc_cache_4k.view().contains(pg_ptr)
            &&& page.state is Owned2m ==> thread.temp_alloc_cache_2m.view().contains(pg_ptr)
            &&& page.state is Owned1g ==> thread.temp_alloc_cache_1g.view().contains(pg_ptr)
        }) by { reveal(thread_staged_4k_pages_wf); reveal(thread_staged_2m_pages_wf); reveal(thread_staged_1g_pages_wf); };
        assert(k.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write) by {
            reveal(thread_perms_wf); reveal(thread_temp_alloc_empty_unless_wlocked);
            if !(k.thrd_mp.spec_index(thrd_ptr).locking_thread() is Write) {
                thread.temp_alloc_cache_4k.view().lemma_len0_is_empty(); thread.temp_alloc_cache_2m.view().lemma_len0_is_empty(); thread.temp_alloc_cache_1g.view().lemma_len0_is_empty();
            }
        };
    }
    if k.thrd_mp.dom().contains(t) {
        thread_staged_4k_pages_wf_at(k.thrd_mp, k.pg_arr, t, pg_ptr); thread_staged_2m_pages_wf_at(k.thrd_mp, k.pg_arr, t, pg_ptr);
        assert(k.thrd_mp.spec_index(t).view().temp_alloc_cache_1g.view().contains(pg_ptr) ==> k.pg_arr.spec_index(p_i).view().view().state == (PageState::Owned1g { thread_ptr: t }))
            by { reveal(thread_staged_1g_pages_wf); };
    }
}

/// Mapped page `p_i`'s reference count is the number of its recorded CPU and IOMMU mappings and is non-zero exactly when the page
/// is mapped. A recorded CPU mapping `(pt, va)` is a non-empty RAM leaf of the size the state names, in a live table of a live
/// process whose container is the page's owner or below it; conversely every such leaf of `pt` at `va` naming the page is recorded.
pub proof fn kernel_inv_implies_mapped_page_cpu_mappings_are_table_leaves_at(k: KernelK, p_i: PageIndex, pt: RwLockPageTableRoot, va: VAddr)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        k.pg_arr.spec_index(p_i).view().view().ref_count == k.pg_arr.spec_index(p_i).view().view().mappings().len() + k.pg_arr.spec_index(p_i).view().view().iommu_mappings().len(),
        (k.pg_arr.spec_index(p_i).view().view().ref_count != 0) == k.pg_arr.spec_index(p_i).view().view().is_mapped(),
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
            let prc_ptr = k.pt_mp.spec_index(pt).view().higher.proc_ptr;
            let prc_ctn = k.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container;
            page.mappings().contains((pt, va)) ==> {
                &&& page.is_mapped() && k.pt_mp.dom().contains(pt) && k.prc_mp.dom().contains(prc_ptr) && k.ctn_mp.dom().contains(page.owning_container)
                &&& prc_ctn == page.owning_container || k.ctn_mp.spec_index(page.owning_container).view_ghost().subtree_set.view().contains(prc_ctn)
                &&& page.state is Mapped4k ==> va_4k_valid(va) && c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some && !c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io
                    && c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr == page_index2page_ptr(p_i)
                &&& page.state is Mapped2m ==> va_2m_valid(va) && c.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some && !c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io
                    && c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr == page_index2page_ptr(p_i)
                &&& page.state is Mapped1g ==> va_1g_valid(va) && c.spec_nonempty_1g_l3(l4i, l3i) is Some && c.spec_nonempty_1g_l3(l4i, l3i)->0.addr == page_index2page_ptr(p_i)
            }
        }),
        ({
            let c = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt);
            let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
            let page = k.pg_arr.spec_index(p_i).view().view();
            &&& k.pt_mp.dom().contains(pt) && va_4k_valid(va) && c.kernel_l4_end() <= l4i && c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some
                && !c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.perm.is_io && c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0.addr == page_index2page_ptr(p_i)
                ==> page.state == PageState::Mapped4k && page.mappings().contains((pt, va))
            &&& k.pt_mp.dom().contains(pt) && va_2m_valid(va) && c.kernel_l4_end() <= l4i && c.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some
                && !c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.perm.is_io && c.spec_nonempty_2m_l2(l4i, l3i, l2i)->0.addr == page_index2page_ptr(p_i)
                ==> page.state == PageState::Mapped2m && page.mappings().contains((pt, va))
            &&& k.pt_mp.dom().contains(pt) && va_1g_valid(va) && c.kernel_l4_end() <= l4i && c.spec_nonempty_1g_l3(l4i, l3i) is Some
                && c.spec_nonempty_1g_l3(l4i, l3i)->0.addr == page_index2page_ptr(p_i)
                ==> page.state == PageState::Mapped1g && page.mappings().contains((pt, va))
        }),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    page_index_roundtrip(); page_array_wf_at(k.pg_arr, p_i);
    if page.mappings().contains((pt, va)) {
        assert(page.is_mapped()) by { if !page.is_mapped() { page.mappings().lemma_len0_is_empty(); } };
        container_process_page_pagetable_wf_at(k.ctn_mp, k.prc_mp, k.pt_mp, k.pg_arr, p_i, pt, va);
        if page.state is Mapped4k { mapped_4k_page_pagetable_wf_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, p_i, pt, va); }
        if page.state is Mapped2m { mapped_2m_page_pagetable_wf_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, p_i, pt, va); }
        if page.state is Mapped1g { mapped_1g_page_pagetable_wf_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, p_i, pt, va); }
    }
    if va_4k_valid(va) {
        spec_va_4k_valid_index_roundtrip(va);
        mapped_4k_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i, l2i, l1i);
    }
    if va_2m_valid(va) {
        spec_va_2m_valid_index_roundtrip(va);
        mapped_2m_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i, l2i);
    }
    if va_1g_valid(va) {
        spec_va_1g_valid_index_roundtrip(va);
        mapped_1g_page_pagetable_wf_nonempty_leaf_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, l4i, l3i);
    }
}

/// A recorded IOMMU mapping `(it, iova)` of page `p_i` makes the page `Mapped4k`, is a 4K leaf of the live table `it` naming the
/// page, and `it` belongs to a live process whose container is the page's owner or below it; conversely every 4K leaf of `it`
/// at `iova` naming the page is recorded. A `Mapped2m` or `Mapped1g` page has no IOMMU mapping.
pub proof fn kernel_inv_implies_mapped_page_iommu_mappings_are_table_leaves_at(k: KernelK, p_i: PageIndex, it: RwLockPageTableRoot, iova: VAddr)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let prc_ptr = k.it_mp.spec_index(it).view().proc_ptr;
            let prc_ctn = k.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container;
            page.iommu_mappings().contains((it, iova)) ==> {
                &&& page.state == PageState::Mapped4k && k.it_mp.dom().contains(it) && k.prc_mp.dom().contains(prc_ptr) && k.ctn_mp.dom().contains(page.owning_container)
                &&& k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) && k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == page_index2page_ptr(p_i)
                &&& prc_ctn == page.owning_container || k.ctn_mp.spec_index(page.owning_container).view_ghost().subtree_set.view().contains(prc_ctn)
            }
        }),
        k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) && page_ptr2page_index(k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr) == p_i
            ==> k.pg_arr.spec_index(p_i).view().view().state == PageState::Mapped4k && k.pg_arr.spec_index(p_i).view().view().iommu_mappings().contains((it, iova)),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    page_array_wf_at(k.pg_arr, p_i);
    if page.iommu_mappings().contains((it, iova)) {
        assert(page.is_mapped()) by { if !page.is_mapped() { page.iommu_mappings().lemma_len0_is_empty(); } };
        page_mappings_iommu_table_wf_page_owner_at(k.ctn_mp, k.prc_mp, k.it_mp, k.pg_arr, p_i, it, iova);
        assert(page.state is Mapped4k && k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova)
            && k.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == page_index2page_ptr(p_i)) by { reveal(page_mappings_iommu_table_wf); };
    }
    if k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().mapping_4k().contains_key(iova) { page_mappings_iommu_table_wf_table_at(k.ctn_mp, k.prc_mp, k.it_mp, k.pg_arr, it, iova); }
}

/// Page `p_i` in an `Allocated` state holds exactly the live object or table node its state names, and belongs to that object's
/// container. Any object map, table closure `pt`/`it`, or root map that holds `p_i` forces the state that names it.
pub proof fn kernel_inv_implies_allocated_page_holds_named_object_at(k: KernelK, p_i: PageIndex, pt: RwLockPageTableRoot, it: RwLockPageTableRoot)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let owner = k.ctn_mp.spec_index(page.owning_container);
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsProcess }) ==> k.prc_mp.dom().contains(pg_ptr) && k.prc_mp.spec_index(pg_ptr).view_rodata().view().owning_container == page.owning_container
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> k.thrd_mp.dom().contains(pg_ptr) && owner.view_ghost().owned_threads.view().contains(pg_ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> k.ep_mp.dom().contains(pg_ptr) && owner.view_ghost().owned_endpoints.view().contains(pg_ptr)
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> k.sched_mp.dom().contains(pg_ptr) && owner.view_rodata().view().scheduler == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> k.cpu_set_mp.dom().contains(pg_ptr) && owner.view_rodata().view().cpu_set == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> k.allc_4k_mp.dom().contains(pg_ptr) && owner.view_rodata().view().allocator_ptr_4k == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> k.allc_2m_mp.dom().contains(pg_ptr) && owner.view_rodata().view().allocator_ptr_2m == pg_ptr
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> k.allc_1g_mp.dom().contains(pg_ptr) && owner.view_rodata().view().allocator_ptr_1g == pg_ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> k.ctn_mp.dom().contains(pg_ptr) && page.owning_container == pg_ptr
            &&& page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> k.pcid_allc_mp.dom().contains(pg_ptr) && owner.view_rodata().view().pcid_allocator == pg_ptr
        }),
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let root = page.state->Allocated4k_state->PageTable_pagetable_root;
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: PT_TYPE } })
                ==> k.pt_mp.dom().contains(pg_ptr) && k.prc_mp.dom().contains(k.pt_mp.spec_index(pg_ptr).view().higher.proc_ptr)
                && k.prc_mp.spec_index(k.pt_mp.spec_index(pg_ptr).view().higher.proc_ptr).view().pagetable == pg_ptr
                && page.owning_container == k.prc_mp.spec_index(k.pt_mp.spec_index(pg_ptr).view().higher.proc_ptr).view_rodata().view().owning_container
            &&& page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: IOMMU_TYPE } })
                ==> k.it_mp.dom().contains(pg_ptr) && k.prc_mp.dom().contains(k.it_mp.spec_index(pg_ptr).view().proc_ptr)
                && k.prc_mp.spec_index(k.it_mp.spec_index(pg_ptr).view().proc_ptr).view().iommu_table == Some(pg_ptr)
                && page.owning_container == k.prc_mp.spec_index(k.it_mp.spec_index(pg_ptr).view().proc_ptr).view_rodata().view().owning_container
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::PageTable { table_type: PT_TYPE, .. } })
                ==> k.pt_mp.dom().contains(root) && whole_pagetable(k.pt_mp, k.pt_lower.view(), root).page_closure().contains(pg_ptr)
                && k.prc_mp.dom().contains(k.pt_mp.spec_index(root).view().higher.proc_ptr)
                && page.owning_container == k.prc_mp.spec_index(k.pt_mp.spec_index(root).view().higher.proc_ptr).view_rodata().view().owning_container
            &&& (page.state matches PageState::Allocated4k { state: Allocated4kPageState::PageTable { table_type: IOMMU_TYPE, .. } })
                ==> k.it_mp.dom().contains(root) && k.it_mp.spec_index(root).view().page_closure().contains(pg_ptr)
                && k.prc_mp.dom().contains(k.it_mp.spec_index(root).view().proc_ptr)
                && page.owning_container == k.prc_mp.spec_index(k.it_mp.spec_index(root).view().proc_ptr).view_rodata().view().owning_container
        }),
        ({
            let state = k.pg_arr.spec_index(p_i).view().view().state;
            let pg_ptr = page_index2page_ptr(p_i);
            &&& k.prc_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsProcess })
            &&& k.thrd_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread })
            &&& k.ep_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint })
            &&& k.sched_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler })
            &&& k.cpu_set_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet })
            &&& k.allc_4k_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator })
            &&& k.allc_2m_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator })
            &&& k.allc_1g_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator })
            &&& k.ctn_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer })
            &&& k.pcid_allc_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator })
            &&& k.pt_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: PT_TYPE } })
            &&& k.it_mp.dom().contains(pg_ptr) ==> state == (PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: IOMMU_TYPE } })
            &&& k.pt_mp.dom().contains(pt) && whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).page_closure().contains(pg_ptr)
                ==> state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pagetable_root: pt, table_type: PT_TYPE } })
            &&& k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().page_closure().contains(pg_ptr)
                ==> state == (PageState::Allocated4k { state: Allocated4kPageState::PageTable { pagetable_root: it, table_type: IOMMU_TYPE } })
        }),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    let pg_ptr = page_index2page_ptr(p_i);
    let root = page.state->Allocated4k_state->PageTable_pagetable_root;
    page_index_roundtrip(); page_object_owner_wf_at(k.ctn_mp, k.thrd_mp, k.pg_arr, p_i); process_object_pages_owner_wf_at(k.prc_mp, k.pt_mp, k.it_mp, k.pg_arr, p_i);
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsProcess }) ==> k.prc_mp.dom().contains(pg_ptr)) by { reveal(process_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }) ==> k.thrd_mp.dom().contains(pg_ptr)) by { reveal(thread_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsEndpoint }) ==> k.ep_mp.dom().contains(pg_ptr)) by { reveal(endpoint_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsScheduler }) ==> k.sched_mp.dom().contains(pg_ptr)) by { reveal(scheduler_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }) ==> k.cpu_set_mp.dom().contains(pg_ptr)) by { reveal(cpu_set_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::As4kAllocator }) ==> k.allc_4k_mp.dom().contains(pg_ptr)) by { reveal(allocator_4k_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::As2mAllocator }) ==> k.allc_2m_mp.dom().contains(pg_ptr)) by { reveal(allocator_2m_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::As1gAllocator }) ==> k.allc_1g_mp.dom().contains(pg_ptr)) by { reveal(allocator_1g_pages_wf); };
    assert(page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsContainer }) ==> k.ctn_mp.dom().contains(pg_ptr)) by { reveal(container_pages_wf); };
    assert(page.state == (PageState::Allocated2m { state: Allocated2mPageState::AsPcidAllocator }) ==> k.pcid_allc_mp.dom().contains(pg_ptr)) by { reveal(pcid_allocator_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: PT_TYPE } }) ==> k.pt_mp.dom().contains(pg_ptr)) by { reveal(pagetable_pages_wf); };
    assert(page.state == (PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: IOMMU_TYPE } }) ==> k.it_mp.dom().contains(pg_ptr)) by { reveal(iommu_table_pages_wf); };
    assert((page.state matches PageState::Allocated4k { state: Allocated4kPageState::PageTable { .. } }) && page.state->Allocated4k_state->PageTable_table_type == PT_TYPE
        ==> k.pt_mp.dom().contains(root) && whole_pagetable(k.pt_mp, k.pt_lower.view(), root).page_closure().contains(pg_ptr)) by { reveal(pagetable_pages_wf); };
    assert((page.state matches PageState::Allocated4k { state: Allocated4kPageState::PageTable { .. } }) && page.state->Allocated4k_state->PageTable_table_type == IOMMU_TYPE
        ==> k.it_mp.dom().contains(root) && k.it_mp.spec_index(root).view().page_closure().contains(pg_ptr)) by { reveal(iommu_table_pages_wf); };
    process_pagetable_wf_pagetable_at(k.prc_mp, k.pt_mp, pg_ptr); process_iommu_table_wf_table_at(k.prc_mp, k.it_mp, pg_ptr);
    process_pagetable_wf_pagetable_at(k.prc_mp, k.pt_mp, root); process_iommu_table_wf_table_at(k.prc_mp, k.it_mp, root);
    if k.prc_mp.dom().contains(pg_ptr) { process_pages_wf_process_at(k.prc_mp, k.pg_arr, pg_ptr); }
    thread_pages_wf_page_at(k.thrd_mp, k.pg_arr, pg_ptr); endpoint_pages_wf_page_at(k.ep_mp, k.pg_arr, pg_ptr); scheduler_pages_wf_at(k.sched_mp, k.pg_arr, pg_ptr);
    cpu_set_pages_wf_at(k.cpu_set_mp, k.pg_arr, pg_ptr); allocator_4k_pages_wf_at(k.allc_4k_mp, k.pg_arr, pg_ptr); allocator_2m_pages_wf_at(k.allc_2m_mp, k.pg_arr, pg_ptr);
    allocator_1g_pages_wf_at(k.allc_1g_mp, k.pg_arr, pg_ptr); container_pages_wf_container_at(k.ctn_mp, k.pg_arr, pg_ptr); pcid_allocator_pages_wf_at(k.pcid_allc_mp, k.pg_arr, pg_ptr);
    if k.pt_mp.dom().contains(pg_ptr) { pagetable_pages_wf_root_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pg_ptr); }
    if k.it_mp.dom().contains(pg_ptr) { iommu_table_pages_wf_root_page_at(k.it_mp, k.pg_arr, pg_ptr); }
    if k.pt_mp.dom().contains(pt) && whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).page_closure().contains(pg_ptr) { pagetable_pages_wf_closure_page_at(k.pt_mp, k.pt_lower.view(), k.pg_arr, pt, pg_ptr); }
    if k.it_mp.dom().contains(it) && k.it_mp.spec_index(it).view().page_closure().contains(pg_ptr) { iommu_table_pages_wf_closure_page_at(k.it_mp, k.pg_arr, it, pg_ptr); }
}

/// CPU `cpu_id`'s cache of the 1G allocator `allc_ptr` holds no page.
pub proof fn allocator_1g_cpu_caches_empty_wf_at(allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId)
    requires allocator_1g_cpu_caches_empty_wf(allc_1g_mp), allc_1g_mp.dom().contains(allc_ptr), index_valid(NUM_CPUS, cpu_id),
    ensures allc_1g_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() == 0,
{ reveal(allocator_1g_cpu_caches_empty_wf); }
}
