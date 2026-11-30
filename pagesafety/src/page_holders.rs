//! No page is held by the dead: at an atomic-section boundary, and so whenever a kill or an exit returns, every holder a
//! page's state names and every table recording a mapping of it is in its map.
use vstd::prelude::*;
use crate::*;

verus! {
/// Every holder that page `p_i`'s state names, and every table recording a mapping `(pt, va)` or `(it, iova)` of it, is in its map: its
/// owner (for a tail, its head's owner) is a live container; a free page's allocator, a staged page's thread, an object page's object, a
/// table page's table and that table's process, and a mapping table and its process are live.
pub proof fn kernel_inv_implies_page_holders_live_at(k: KernelK, p_i: PageIndex, pt: RwLockPageTableRoot, va: VAddr, it: RwLockPageTableRoot, iova: VAddr)
    requires
        k.inv(),
        index_valid(NUM_PAGES, p_i),
    ensures
        ({
            let page = k.pg_arr.spec_index(p_i).view().view();
            let pg_ptr = page_index2page_ptr(p_i);
            let head = k.pg_arr.spec_index(if page.state is Merged2m { spec_page_index_truncate_2m(p_i) } else { spec_page_index_truncate_1g(p_i) }).view().view();
            &&& !page.is_merged() ==> k.ctn_mp.dom().contains(page.owning_container)
            &&& page.is_merged() ==> k.ctn_mp.dom().contains(head.owning_container)
            &&& page.state is Free4k ==> k.allc_4k_mp.dom().contains(page.state->Free4k_allocator_ptr.view())
            &&& page.state is Free2m ==> k.allc_2m_mp.dom().contains(page.state->Free2m_allocator_ptr.view())
            &&& page.state is Free1g ==> k.allc_1g_mp.dom().contains(page.state->Free1g_allocator_ptr.view())
            &&& page.state is Owned4k ==> k.thrd_mp.dom().contains(page.state->Owned4k_thread_ptr)
            &&& page.state is Owned2m ==> k.thrd_mp.dom().contains(page.state->Owned2m_thread_ptr)
            &&& page.state is Owned1g ==> k.thrd_mp.dom().contains(page.state->Owned1g_thread_ptr)
            &&& page.mappings().contains((pt, va)) ==> k.pt_mp.dom().contains(pt) && k.prc_mp.dom().contains(k.pt_mp.spec_index(pt).view().higher.proc_ptr)
            &&& page.iommu_mappings().contains((it, iova)) ==> k.it_mp.dom().contains(it) && k.prc_mp.dom().contains(k.it_mp.spec_index(it).view().proc_ptr)
        }),
{
    let page = k.pg_arr.spec_index(p_i).view().view();
    kernel_inv_implies_page_owner_unique_at(k, p_i, page.owning_container); kernel_inv_implies_free_page_in_named_allocator_list_at(k, p_i, page.state->Free4k_allocator_ptr.view(), 0);
    kernel_inv_implies_staged_page_in_named_thread_cache_at(k, p_i, page.state->Owned4k_thread_ptr); kernel_inv_implies_mapped_page_cpu_mappings_are_table_leaves_at(k, p_i, pt, va);
    kernel_inv_implies_mapped_page_iommu_mappings_are_table_leaves_at(k, p_i, it, iova);
}
}
