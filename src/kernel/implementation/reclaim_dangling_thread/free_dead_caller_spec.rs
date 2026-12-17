use vstd::prelude::*;
use crate::*;

verus! {
/// The held thread `holder_ptr` drops its dead caller `dangling_ptr` and its call depth; the dead thread leaves the thread map and its
/// containers' thread sets, and its page returns to the owner's CPU cache through `cache_node_addr`. The killer's process gains the
/// page's 4K quota when its container owns the page; otherwise the owner's allocator does.
#[verifier::opaque]
pub open spec fn free_dead_caller_commit_eof_transition_framing(
    pre: KernelK, post: KernelK, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    cache_node_addr: usize, killer_prc_ptr: Option<RwLockProcessPtr>,
) -> bool {
    let to_killer_process = killer_prc_ptr matches Some(p) && pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner;
    let pg_idx = page_ptr2page_index(dangling_ptr);
    let dangling = pre.thrd_mp.spec_index(dangling_ptr).view();
    let pre_page = pre.pg_arr.spec_index(pg_idx).view();
    let post_page = post.pg_arr.spec_index(pg_idx).view();
    let free_state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    let pre_allocator = pre.allc_4k_mp.spec_index(allc_ptr);
    let post_allocator = post.allc_4k_mp.spec_index(allc_ptr);
    let pre_cache = pre_allocator.cpu_caches.spec_index(cpu_id).view();
    let post_cache = post_allocator.cpu_caches.spec_index(cpu_id).view();
    let ctn_ptr = dangling.owning_ctn;
    let uppers = pre.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view();
    &&& post == (KernelK { prc_mp: post.prc_mp, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..pre })
    &&& if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr->Some_0;
        let before = pre.prc_mp.spec_index(killer_prc_ptr);
        let after = post.prc_mp.spec_index(killer_prc_ptr);
        &&& post.prc_mp.dom() == pre.prc_mp.dom()
        &&& post.prc_mp.unchanged_except(&pre.prc_mp, killer_prc_ptr)
        &&& after.view() == (Process { quota_4k: (before.view().quota_4k + 1) as usize, ..before.view() })
        &&& before.view().quota_4k + 1 <= usize::MAX
        &&& after.view_lock() == before.view_lock()
        &&& after.control() == before.control()
        &&& after.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.being_killed() == before.being_killed()
        &&& after.killer_info() == before.killer_info()
    } else { post.prc_mp == pre.prc_mp }
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let before = pre.ctn_mp.spec_index(c);
            let after = post.ctn_mp.spec_index(c);
            &&& after.view() == before.view()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.killer_info() == before.killer_info()
            &&& after.control() == before.control()
            &&& after.view_ghost() == (ContainerGhost {
                owned_thrds: if c == ctn_ptr { Ghost(before.view_ghost().owned_thrds.view().remove(dangling_ptr)) } else { before.view_ghost().owned_thrds },
                owned_indirect_thrds: if uppers.to_set().contains(c) { Ghost(before.view_ghost().owned_indirect_thrds.view().remove(dangling_ptr)) }
                    else { before.view_ghost().owned_indirect_thrds },
                ..before.view_ghost()
            })
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom().remove(dangling_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] post.thrd_mp.dom().contains(t) && t != holder_ptr ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    &&& {
        let before = pre.thrd_mp.spec_index(holder_ptr);
        let after = post.thrd_mp.spec_index(holder_ptr);
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.killer_info() == before.killer_info()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.view() == (Thread { caller: None, call_depth: Ghost(0), ..before.view() })
    }
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t).view().temp_allc_cache_2m]
        post.thrd_mp.dom().contains(t) ==> post.thrd_mp.spec_index(t).view().temp_allc_cache_2m == pre.thrd_mp.spec_index(t).view().temp_allc_cache_2m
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
    &&& post_page.view().free_list_node_storage.addr() == cache_node_addr
    &&& post_page.view() == (Page { state: free_state, free_list_node_storage: post_page.view().free_list_node_storage, perm_4k: post_page.view().perm_4k, ..pre_page.view() })
    &&& post.allc_4k_mp.dom() == pre.allc_4k_mp.dom()
    &&& post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, allc_ptr)
    &&& post_allocator.total_free_pgs.view() == pre_allocator.total_free_pgs.view() + 1
    &&& post_cache.view().view() == pre_cache.view().view().insert(0, dangling_ptr)
    &&& post_cache.view().map() == pre_cache.view().map().insert(cache_node_addr, dangling_ptr)
    &&& post_allocator.cpu_caches.entries_unchanged_except(&pre_allocator.cpu_caches, cpu_id)
    &&& post_cache.locking_thread() == pre_cache.locking_thread()
    &&& post_allocator.global_pool == pre_allocator.global_pool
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
