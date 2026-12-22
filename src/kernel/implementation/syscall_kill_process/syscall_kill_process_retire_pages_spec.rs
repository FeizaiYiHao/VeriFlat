use vstd::prelude::*;
use crate::*;

verus! {
/// The table page `pg_ptr` leaves the closure of the write-held page table `table` (the IOMMU table `table` when
/// `iommu`), every mapping staying, and returns through its free-list node at `node_addr` to shard `cpu_id` of the 4K
/// allocator `allc_ptr` of its owner, the container of the write-held killer `thrd_ptr`, whose direct pending
/// 4K refund grows by one.
#[verifier::opaque]
pub(crate) open spec fn kill_retire_table_page_eof_transition_framing(
    pre: KernelK, post: KernelK, iommu: bool, table: RwLockPageTableRoot, pg_ptr: PagePtr, thrd_ptr: RwLockThreadPtr, allc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId,
    node_addr: usize,
) -> bool {
    let pg_idx = page_ptr2page_index(pg_ptr);
    let old_page = pre.pg_arr.spec_index(pg_idx).view();
    let new_page = post.pg_arr.spec_index(pg_idx).view();
    let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    let old_allocator = pre.allc_4k_mp.spec_index(allc_ptr);
    let new_allocator = post.allc_4k_mp.spec_index(allc_ptr);
    let free_state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, it_mp: post.it_mp, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, allc_4k_mp: post.allc_4k_mp, ..pre })
    &&& if iommu {
        let old_table = pre.it_mp.spec_index(table);
        let new_table = post.it_mp.spec_index(table);
        &&& post.pt_mp == pre.pt_mp
        &&& post.pt_lower == pre.pt_lower
        &&& post.it_mp.dom() == pre.it_mp.dom()
        &&& post.it_mp.unchanged_except(&pre.it_mp, table)
        &&& new_table.locking_thread() == old_table.locking_thread()
        &&& new_table.being_killed() == old_table.being_killed()
        &&& new_table.view().page_closure() == old_table.view().page_closure().remove(pg_ptr)
        &&& new_table.view().mapping_4k() == old_table.view().mapping_4k()
        &&& new_table.view().cr3 == old_table.view().cr3
        &&& new_table.view().prc_ptr == old_table.view().prc_ptr
        &&& new_table.view().did == old_table.view().did
    } else {
        let old_table = pre.pt_mp.spec_index(table);
        let new_table = post.pt_mp.spec_index(table);
        let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table);
        let new_c = whole_pagetable(post.pt_mp, post.pt_lower.view(), table);
        &&& post.it_mp == pre.it_mp
        &&& post.pt_mp.dom() == pre.pt_mp.dom()
        &&& post.pt_mp.unchanged_except(&pre.pt_mp, table)
        &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).view().higher.cr3 == pre.pt_mp.spec_index(p).view().higher.cr3
            && post.pt_mp.spec_index(p).view().higher.pcid == pre.pt_mp.spec_index(p).view().higher.pcid && post.pt_mp.spec_index(p).view().higher.prc_ptr == pre.pt_mp.spec_index(p).view().higher.prc_ptr
        &&& post.pt_lower.view() == pre.pt_lower.view().insert(table, post.pt_lower.view().spec_index(table))
        &&& forall|r: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), r)]
            pre.pt_mp.dom().contains(r) && r != table ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), r) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), r)
        &&& new_table.locking_thread() == old_table.locking_thread()
        &&& new_table.being_killed() == old_table.being_killed()
        &&& new_table.view().lower_backup.view() == post.pt_lower.view().spec_index(table)
        &&& new_c.page_closure() == old_c.page_closure().remove(pg_ptr)
        &&& new_c.mapping_4k() == old_c.mapping_4k()
        &&& new_c.mapping_2m() == old_c.mapping_2m()
        &&& new_c.mapping_1g() == old_c.mapping_1g()
        &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index| #![trigger new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
            old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) is Some
                ==> new_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) == old_c.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)
        &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index| #![trigger new_c.spec_nonempty_2m_l2(l4i, l3i, l2i)]
            old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && new_c.spec_nonempty_2m_l2(l4i, l3i, l2i) is Some ==> new_c.spec_nonempty_2m_l2(l4i, l3i, l2i) == old_c.spec_nonempty_2m_l2(l4i, l3i, l2i)
        &&& forall|l4i: L4Index, l3i: L3Index| #![trigger new_c.spec_nonempty_1g_l3(l4i, l3i)]
            old_c.kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i) && new_c.spec_nonempty_1g_l3(l4i, l3i) is Some ==> new_c.spec_nonempty_1g_l3(l4i, l3i) == old_c.spec_nonempty_1g_l3(l4i, l3i)
        &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId| #![trigger new_c.window_locked_by_thread(l4i, l3i, l2i, thread_id)]
            old_table.view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> new_c.window_locked_by_thread(l4i, l3i, l2i, thread_id) == old_c.window_locked_by_thread(l4i, l3i, l2i, thread_id)
        &&& forall|l4i: L4Index| #![trigger new_c.spec_resolve_mapping_l4(l4i)]
            old_table.view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && old_c.spec_resolve_mapping_l4(l4i) is None ==> new_c.spec_resolve_mapping_l4(l4i) is None
        &&& new_table.view().higher.kernel_entries == old_table.view().higher.kernel_entries
        &&& new_table.view().higher.kernel_l4_end == old_table.view().higher.kernel_l4_end
        &&& new_table.view().higher.cr3 == old_table.view().higher.cr3
        &&& new_table.view().higher.pcid == old_table.view().higher.pcid
        &&& new_table.view().higher.prc_ptr == old_table.view().higher.prc_ptr
        &&& new_table.view().higher.pci == old_table.view().higher.pci
        &&& new_table.view().higher.table_stale_cpus == old_table.view().higher.table_stale_cpus
    }
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& forall|i: PageIndex| #![trigger pre.pg_arr.spec_index(i).view().view().state] #![trigger post.pg_arr.spec_index(i).view().view().state]
        index_valid(NUM_PAGES, i) ==> {
            &&& post.pg_arr.spec_index(i).view().view().state == if i == pg_idx { free_state } else { pre.pg_arr.spec_index(i).view().view().state }
            &&& post.pg_arr.spec_index(i).view().view().owning_ctn == pre.pg_arr.spec_index(i).view().view().owning_ctn
            &&& post.pg_arr.spec_index(i).view().view().mappings() == pre.pg_arr.spec_index(i).view().view().mappings()
        }
    &&& new_page.is_init() == old_page.is_init()
    &&& new_page.view_rodata() == old_page.view_rodata()
    &&& new_page.view_ghost() == old_page.view_ghost()
    &&& new_page.locking_thread() == old_page.locking_thread()
    &&& new_page.being_killed() == old_page.being_killed()
    &&& new_page.view().free_list_node_storage.addr() == node_addr
    &&& new_page.view() == (Page { state: free_state, free_list_node_storage: new_page.view().free_list_node_storage, perm_4k: new_page.view().perm_4k, ..old_page.view() })
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).view().temp_allc_cache_4k] #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_4k]
        #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_2m] #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_1g]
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
    &&& new_thread.view() == (Thread { direct_free_quota_pending_4k: new_thread.view().direct_free_quota_pending_4k, ..old_thread.view() })
    &&& new_thread.view().direct_free_quota_pending_4k.view() == old_thread.view().direct_free_quota_pending_4k.view() + 1
    &&& forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m] #![trigger post.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m]
        #![trigger thread_effective_quota_1g(pre.thrd_mp.spec_index(t))] #![trigger pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_1g] #![trigger pre.thrd_mp.spec_index(t).view().indirect_free_quota_pending_1g]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m == pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_2m
            &&& post.thrd_mp.spec_index(t).view().direct_free_quota_pending_1g == pre.thrd_mp.spec_index(t).view().direct_free_quota_pending_1g
            &&& post.thrd_mp.spec_index(t).view().indirect_free_quota_pending_2m == pre.thrd_mp.spec_index(t).view().indirect_free_quota_pending_2m
            &&& post.thrd_mp.spec_index(t).view().indirect_free_quota_pending_1g == pre.thrd_mp.spec_index(t).view().indirect_free_quota_pending_1g
        }
    &&& post.allc_4k_mp.dom() == pre.allc_4k_mp.dom()
    &&& post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, allc_ptr)
    &&& new_allocator == (PageAllocator { cpu_caches: new_allocator.cpu_caches, total_free_pgs: new_allocator.total_free_pgs, ..old_allocator })
    &&& new_allocator.total_free_pgs.view() == old_allocator.total_free_pgs.view() + 1
    &&& new_allocator.cpu_caches.spec_index(cpu_id).view().view().view() == old_allocator.cpu_caches.spec_index(cpu_id).view().view().view().insert(0, pg_ptr)
    &&& new_allocator.cpu_caches.spec_index(cpu_id).view().view().map() == old_allocator.cpu_caches.spec_index(cpu_id).view().view().map().insert(node_addr, pg_ptr)
    &&& new_allocator.cpu_caches.entries_unchanged_except(&old_allocator.cpu_caches, cpu_id)
    &&& new_allocator.cpu_caches.spec_index(cpu_id).view().locking_thread() == old_allocator.cpu_caches.spec_index(cpu_id).view().locking_thread()
}
} // verus!
