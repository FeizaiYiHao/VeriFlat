use vstd::prelude::*;
use crate::*;

verus! {
/// The exiting thread `thrd_ptr` leaves the kernel from `cpu_id`, which goes idle on the default page table and empties
/// its trap-frame slot: its process drops it through the process-list node at `proc_node_addr`, absorbs its quotas, and
/// becomes a zombie without threads; a zombie root process (`root`) makes the container a zombie; the container and its upper containers drop the thread;
/// and the thread's page returns through its free-list node at `cache_node_addr` to shard `cpu_id` of the 4K allocator
/// of its owner `owner`, whose quota grows by one; a zombie releases its PCID to its container's PCID allocator.
#[verifier::opaque]
pub(super) open spec fn thread_exit_destroy_eof_transition_framing(
    pre: KernelK, post: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, root: bool, proc_node_addr: usize, cache_node_addr: usize,
) -> bool {
    let pg_idx = page_ptr2page_index(thrd_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
    let uppers = pre.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view();
    let pre_process = pre.prc_mp.spec_index(prc_ptr);
    let post_process = post.prc_mp.spec_index(prc_ptr);
    let zombie = post_process.view().owned_thrds.view().len() == 0;
    let pre_cpu = pre.cpu_arr.spec_index(cpu_id).view();
    let post_cpu = post.cpu_arr.spec_index(cpu_id).view();
    let pre_needflush = pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID);
    let post_needflush = post.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID);
    let flushed = pre_needflush.view().needflush;
    let empty_tlb = SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() };
    let pre_page = pre.pg_arr.spec_index(pg_idx).view();
    let post_page = post.pg_arr.spec_index(pg_idx).view();
    let free_state = PageState::Free4k { allc_ptr: Ghost(allc_ptr), state: FreePageAllocatorState::PerCpuCache { cpu_id } };
    let pre_allocator = pre.allc_4k_mp.spec_index(allc_ptr);
    let post_allocator = post.allc_4k_mp.spec_index(allc_ptr);
    let pre_cache = pre_allocator.cpu_caches.spec_index(cpu_id).view();
    let post_cache = post_allocator.cpu_caches.spec_index(cpu_id).view();
    let pcid_allc_ptr = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr;
    let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
    let pcid = pre_process.view().pcid;
    let pre_counter = pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
    let post_counter = post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
    let pre_pcid_allocator = pre.pcid_allc_mp.spec_index(pcid_allc_ptr);
    let post_pcid_allocator = post.pcid_allc_mp.spec_index(pcid_allc_ptr);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, cpu_trap_frame: post.cpu_trap_frame,
        ctn_mp: post.ctn_mp, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, pcid_allc_mp: post.pcid_allc_mp, pcid_counters_mp: post.pcid_counters_mp,
        cpu_fp: post.cpu_fp, ..pre
    })
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_fp.view().view() == if pre_cpu.view().view().fp_on { pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state()) } else { pre.cpu_fp.view().view() }
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id)
    &&& post_cpu.locking_thread() == pre_cpu.locking_thread()
    &&& post_cpu.being_killed() == pre_cpu.being_killed()
    &&& post_cpu.killer_info() == pre_cpu.killer_info()
    &&& post_cpu.view_rodata() == pre_cpu.view_rodata()
    &&& post_cpu.view_ghost() == pre_cpu.view_ghost()
    &&& post_cpu.view().kernel_call_perm() == pre_cpu.view().kernel_call_perm()
    &&& post_cpu.view().view() == (CpuView {
        state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None, current_cr3: pre.dflt_pt.view().cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false,
        ..pre_cpu.view().view()
    })
    &&& post.cpu_tlb.view() == if flushed { pre.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), empty_tlb) } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flushed {
        pre.cpu_tlb.structure_caches().insert((cpu_id, KERNEL_DEFAULT_PCID), post.cpu_tlb.structure_cache((cpu_id, KERNEL_DEFAULT_PCID)))
    } else { pre.cpu_tlb.structure_caches() }
    &&& forall|c: CpuId, p: Pcid| #![trigger post.cpu_tlb.spec_index((c, p))]
        index_valid(NUM_CPUS, c) && pcid_valid(p) ==> post.cpu_tlb.spec_index((c, p)) == if flushed && c == cpu_id && p == KERNEL_DEFAULT_PCID { empty_tlb } else { pre.cpu_tlb.spec_index((c, p)) }
    &&& post_needflush.view() == (PcidNeedFlush { needflush: false, ..pre_needflush.view() })
    &&& post_needflush.is_init()
    &&& post_needflush.locking_thread() == pre_needflush.locking_thread()
    &&& post_needflush.view_ghost() == pre_needflush.view_ghost()
    &&& post_needflush.view_rodata() == pre_needflush.view_rodata()
    &&& post_needflush.being_killed() == pre_needflush.being_killed()
    &&& forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != KERNEL_DEFAULT_PCID) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p)
    &&& post.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre.dflt_pt.view().cr3, KERNEL_DEFAULT_PCID)
    &&& post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == pre.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu()
    &&& forall|c: CpuId| #![trigger post.cpu_hw_cr3_pcid[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid[c as int] == pre.cpu_hw_cr3_pcid[c as int]
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let before = pre.ctn_mp.spec_index(c);
            let after = post.ctn_mp.spec_index(c);
            &&& after.is_init() == before.is_init()
            &&& after.view() == if c == ctn_ptr { Container { zombie: before.view().zombie || (zombie && root), ..before.view() } } else { before.view() }
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.being_killed() == before.being_killed()
            &&& after.killer_info() == before.killer_info()
            &&& after.control() == before.control()
            &&& after.view_ghost() == (ContainerGhost {
                owned_thrds: if c == ctn_ptr { Ghost(before.view_ghost().owned_thrds.view().remove(thrd_ptr)) } else { before.view_ghost().owned_thrds },
                owned_indirect_thrds: if uppers.to_set().contains(c) { Ghost(before.view_ghost().owned_indirect_thrds.view().remove(thrd_ptr)) }
                    else { before.view_ghost().owned_indirect_thrds },
                ..before.view_ghost()
            })
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p).view_ghost()]
        post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).view_ghost() == pre.prc_mp.spec_index(p).view_ghost()
    &&& post_process.view() == (Process {
        zombie, state: if zombie { Ghost(ProcessState::Zombie) } else { pre_process.view().state }, quota_4k: (pre_process.view().quota_4k + thread.quota_4k) as usize,
        quota_2m: (pre_process.view().quota_2m + thread.quota_2m) as usize, quota_1g: (pre_process.view().quota_1g + thread.quota_1g) as usize,
        owned_thrds: post_process.view().owned_thrds, ..pre_process.view()
    })
    &&& post_process.view().owned_thrds.view() == pre_process.view().owned_thrds.view().remove_value(thrd_ptr)
    &&& post_process.view().owned_thrds.view().len() == pre_process.view().owned_thrds.view().len() - 1
    &&& post_process.view().owned_thrds.dom() == pre_process.view().owned_thrds.dom().remove(proc_node_addr)
    &&& post_process.view().owned_thrds.map() == pre_process.view().owned_thrds.map().remove(proc_node_addr)
    &&& post_process.view_rodata() == pre_process.view_rodata()
    &&& post_process.view_ghost() == pre_process.view_ghost()
    &&& post_process.locking_thread() == pre_process.locking_thread()
    &&& post_process.being_killed() == pre_process.being_killed()
    &&& post_process.killer_info() == pre_process.killer_info()
    &&& zombie ==> pre_process.view().state.view() is TablesEmptied
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom().remove(thrd_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] post.thrd_mp.dom().contains(t) ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& forall|i: PageIndex| #![trigger pre.pg_arr.spec_index(i).view().view().state] #![trigger post.pg_arr.spec_index(i).view().view().state]
        index_valid(NUM_PAGES, i) ==> {
            &&& post.pg_arr.spec_index(i).view().view().state == if i == pg_idx { free_state } else { pre.pg_arr.spec_index(i).view().view().state }
            &&& post.pg_arr.spec_index(i).view().view().owning_ctn == pre.pg_arr.spec_index(i).view().view().owning_ctn
            &&& post.pg_arr.spec_index(i).view().view().mappings() == pre.pg_arr.spec_index(i).view().view().mappings()
        }
    &&& post_page.view_rodata() == pre_page.view_rodata()
    &&& post_page.view_ghost() == pre_page.view_ghost()
    &&& post_page.locking_thread() == pre_page.locking_thread()
    &&& post_page.being_killed() == pre_page.being_killed()
    &&& post_page.view().free_list_node_storage.addr() == cache_node_addr
    &&& post_page.view() == (Page { state: free_state, free_list_node_storage: post_page.view().free_list_node_storage, perm_4k: post_page.view().perm_4k, ..pre_page.view() })
    &&& post.allc_4k_mp.dom() == pre.allc_4k_mp.dom()
    &&& post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, allc_ptr)
    &&& post_allocator.total_free_pgs.view() == pre_allocator.total_free_pgs.view() + 1
    &&& post_cache.view().view() == pre_cache.view().view().insert(0, thrd_ptr)
    &&& post_cache.view().map() == pre_cache.view().map().insert(cache_node_addr, thrd_ptr)
    &&& post_allocator.cpu_caches.entries_unchanged_except(&pre_allocator.cpu_caches, cpu_id)
    &&& post_cache.locking_thread() == pre_cache.locking_thread()
    &&& post_allocator.global_pool == pre_allocator.global_pool
    &&& post_allocator.owning_ctn == pre_allocator.owning_ctn
    &&& post_allocator.quota.view().value == pre_allocator.quota.view().value + 1
    &&& post_allocator.quota.view() == (AllocatorQuota { value: post_allocator.quota.view().value, ..pre_allocator.quota.view() })
    &&& post_allocator.quota.is_init() == pre_allocator.quota.is_init()
    &&& post_allocator.quota.view_rodata() == pre_allocator.quota.view_rodata()
    &&& post_allocator.quota.view_ghost() == pre_allocator.quota.view_ghost()
    &&& post_allocator.quota.locking_thread() == pre_allocator.quota.locking_thread()
    &&& post_allocator.quota.being_killed() == pre_allocator.quota.being_killed()
    &&& if zombie {
        &&& post.pcid_counters_mp.dom() == pre.pcid_counters_mp.dom()
        &&& forall|other: RwLockPcidCountersPtr| #![trigger post.pcid_counters_mp.spec_index(other)]
            pre.pcid_counters_mp.dom().contains(other) && other != pcid_counters_table_ptr ==> post.pcid_counters_mp.spec_index(other) == pre.pcid_counters_mp.spec_index(other)
        &&& post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).owning_ctn
        &&& post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).ctn_depth
        &&& post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator() == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).backing_allocator()
        &&& forall|other: Pcid| #![trigger post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other)]
            pcid_valid(other) && other != pcid ==> post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other) == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(other)
        &&& forall|table: RwLockPcidCountersPtr, c: Pcid, p: RwLockProcessPtr| #![trigger post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)]
            pre.pcid_counters_mp.dom().contains(table) && pcid_valid(c) && !(table == pcid_counters_table_ptr && c == pcid)
                ==> post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)
                    == pre.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)
        &&& post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread() == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread()
        &&& post_counter.index == pre_counter.index
        &&& pre_counter.holders.view().contains(prc_ptr)
        &&& post_counter.holders.view() == pre_counter.holders.view().remove(prc_ptr)
        &&& post_counter.count + 1 == pre_counter.count
    } else { post.pcid_counters_mp == pre.pcid_counters_mp }
    &&& post.pcid_allc_mp.dom() == pre.pcid_allc_mp.dom()
    &&& if zombie && pre_counter.count == 1 {
        &&& post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, pcid_allc_ptr)
        &&& pcid_valid(pre_process.view().pcid)
        &&& post_pcid_allocator.view_ghost().reserved == pre_pcid_allocator.view_ghost().reserved.remove(pcid)
        &&& post_pcid_allocator.view().owning_ctn == pre_pcid_allocator.view().owning_ctn
        &&& post_pcid_allocator.view().ctn_depth == pre_pcid_allocator.view().ctn_depth
        &&& post_pcid_allocator.view().free_stack.view() == pre_pcid_allocator.view().free_stack.view().push(pre_process.view().pcid)
        &&& post_pcid_allocator.locking_thread() == pre_pcid_allocator.locking_thread()
        &&& post_pcid_allocator.being_killed() == pre_pcid_allocator.being_killed()
    } else { post.pcid_allc_mp == pre.pcid_allc_mp }
}

} // verus!
