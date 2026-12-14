use vstd::prelude::*;
use crate::*;

verus! {
/// Descriptor `index` of `thrd_ptr`, the last reference to the endpoint `edp_ptr`, is cleared; the endpoint leaves the
/// endpoint map and its owner's endpoint set, its page returns through its free-list node at `node_addr` to the global pool
/// of the 4K allocator `allc_ptr` of the page's owner. The quota goes to the killer's process `killer_prc_ptr`, if any, when
/// its container owns the page, and otherwise to that allocator.
#[verifier::opaque]
pub open spec fn release_endpoint_eof_transition_framing(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx, allc_ptr: RwLockPageAllocatorPtr, node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
) -> bool {
    let to_killer_process = killer_prc_ptr is Some && pre.pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == pre.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn;
    let pg_idx = page_ptr2page_index(edp_ptr);
    let old_thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    let endpoint_owner = pre.edp_mp.spec_index(edp_ptr).view().owning_ctn;
    let pre_page = pre.pg_arr.spec_index(pg_idx).view();
    let post_page = post.pg_arr.spec_index(pg_idx).view();
    let free_state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::GlobalList };
    let pre_allocator = pre.allc_4k_mp.spec_index(allc_ptr);
    let post_allocator = post.allc_4k_mp.spec_index(allc_ptr);
    &&& post == (KernelK { prc_mp: post.prc_mp, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..pre })
    &&& if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr->Some_0;
        let old_process = pre.prc_mp.spec_index(killer_prc_ptr);
        let new_process = post.prc_mp.spec_index(killer_prc_ptr);
        &&& post.prc_mp.dom() == pre.prc_mp.dom()
        &&& post.prc_mp.unchanged_except(&pre.prc_mp, killer_prc_ptr)
        &&& new_process.is_init() == old_process.is_init()
        &&& new_process.view_lock() == old_process.view_lock()
        &&& new_process.control() == old_process.control()
        &&& new_process.is_init()
        &&& new_process.view() == (Process { quota_4k: (old_process.view().quota_4k + 1) as usize, ..old_process.view() })
        &&& new_process.view().quota_4k as int == old_process.view().quota_4k as int + 1
        &&& new_process.view_rodata() == old_process.view_rodata()
        &&& new_process.view_ghost() == old_process.view_ghost()
        &&& new_process.locking_thread() == old_process.locking_thread()
        &&& new_process.being_killed() == old_process.being_killed()
        &&& new_process.killer_info() == old_process.killer_info()
    } else { post.prc_mp == pre.prc_mp }
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& new_thread.is_init()
    &&& new_thread.locking_thread() == old_thread.locking_thread()
    &&& new_thread.being_killed() == old_thread.being_killed()
    &&& new_thread.killer_info() == old_thread.killer_info()
    &&& new_thread.view_rodata() == old_thread.view_rodata()
    &&& new_thread.view_ghost() == old_thread.view_ghost()
    &&& new_thread.view() == (Thread { edp_descriptors: new_thread.view().edp_descriptors, ..old_thread.view() })
    &&& new_thread.view().edp_descriptors.view() == old_thread.view().edp_descriptors.view().update(index as int, None)
    &&& post.edp_mp.dom() == pre.edp_mp.dom().remove(edp_ptr)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)] post.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e) == pre.edp_mp.spec_index(e)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            &&& b.view() == a.view()
            &&& b.view_rodata() == a.view_rodata()
            &&& b.locking_thread() == a.locking_thread()
            &&& b.killer_info() == a.killer_info()
            &&& b.control() == a.control()
            &&& b.view_ghost() == if c == endpoint_owner { ContainerGhost { owned_edps: Ghost(a.view_ghost().owned_edps.view().remove(edp_ptr)), ..a.view_ghost() } } else { a.view_ghost() }
        }
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& forall|i: PageIndex| #![trigger pre.pg_arr.spec_index(i).view().view().state] #![trigger post.pg_arr.spec_index(i).view().view().state]
        index_valid(NUM_PAGES, i) ==> {
            &&& post.pg_arr.spec_index(i).view().view().state == if i == pg_idx { free_state } else { pre.pg_arr.spec_index(i).view().view().state }
            &&& post.pg_arr.spec_index(i).view().view().owning_ctn == pre.pg_arr.spec_index(i).view().view().owning_ctn
            &&& post.pg_arr.spec_index(i).view().view().mappings() == pre.pg_arr.spec_index(i).view().view().mappings()
        }
    &&& post_page.is_init() == pre_page.is_init()
    &&& post_page.view_rodata() == pre_page.view_rodata()
    &&& post_page.view_ghost() == pre_page.view_ghost()
    &&& post_page.locking_thread() == pre_page.locking_thread()
    &&& post_page.being_killed() == pre_page.being_killed()
    &&& post_page.view().free_list_node_storage.addr() == node_addr
    &&& post_page.view() == (Page { state: free_state, free_list_node_storage: post_page.view().free_list_node_storage, perm_4k: post_page.view().perm_4k, ..pre_page.view() })
    &&& post.allc_4k_mp.dom() == pre.allc_4k_mp.dom()
    &&& post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, allc_ptr)
    &&& post_allocator.total_free_pgs.view() == pre_allocator.total_free_pgs.view() + 1
    &&& !pre_allocator.global_pool.view().map().dom().contains(node_addr)
    &&& post_allocator.global_pool.view().view() == pre_allocator.global_pool.view().view().insert(0, edp_ptr)
    &&& post_allocator.global_pool.view().map() == pre_allocator.global_pool.view().map().insert(node_addr, edp_ptr)
    &&& post_allocator.global_pool.is_init()
    &&& post_allocator.global_pool.lock_id() == pre_allocator.global_pool.lock_id()
    &&& post_allocator.global_pool.locking_thread() == pre_allocator.global_pool.locking_thread()
    &&& post_allocator.global_pool.being_killed() == pre_allocator.global_pool.being_killed()
    &&& post_allocator.cpu_caches == pre_allocator.cpu_caches
    &&& post_allocator.owning_ctn == pre_allocator.owning_ctn
    &&& post_allocator.quota.view().value == pre_allocator.quota.view().value + if to_killer_process { 0int } else { 1int }
    &&& post_allocator.quota.view() == (AllocatorQuota { value: post_allocator.quota.view().value, ..pre_allocator.quota.view() })
    &&& post_allocator.quota.is_init() == pre_allocator.quota.is_init()
    &&& post_allocator.quota.view_rodata() == pre_allocator.quota.view_rodata()
    &&& post_allocator.quota.view_ghost() == pre_allocator.quota.view_ghost()
    &&& post_allocator.quota.locking_thread() == pre_allocator.quota.locking_thread()
    &&& post_allocator.quota.being_killed() == pre_allocator.quota.being_killed()
}
} // verus!
