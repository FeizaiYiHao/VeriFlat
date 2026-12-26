use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_walk_spec::{KillScope, kill_chain_state};

verus! {
/// The killer at `stage` on `chain` in `scope`, as in `kill_chain_state`, reclaims the empty live target, the last
/// process of the chain. Besides its cpu, its process, itself, the chain, and the containers of `scope`, it write-holds
/// exactly the target's page table `pagetable` with `pagetable_perm` and, when `iommu_perm` is some, the target's IOMMU
/// table `iommu_table` with it.
pub open spec fn kill_reclaim_state(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, scope: KillScope, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, chain: Seq<RwLockProcessPtr>,
    stage: KillStage, cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, chain_perms: Map<RwLockProcessPtr, LockPerm>, pagetable: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, pagetable_perm: LockPerm, iommu_perm: Option<LockPerm>,
) -> bool {
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    let target = k.prc_mp.spec_index(chain[chain.len() - 1]);
    &&& 0 < chain.len()
    &&& kill_chain_state(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms)
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& forall|c: CpuId| #![trigger lctx.cpu_lock_map().dom().contains(c)] lctx.cpu_lock_map().dom().contains(c) <==> c == cpu_id
    &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write)
    &&& forall|t: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(t)] lctx.thread_lock_map().dom().contains(t) <==> t == thrd_ptr
    &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write)
    &&& lctx.page_lock_map().dom().is_empty()
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& lctx.endpoint_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& lctx.cpu_set_lock_map().dom().is_empty()
    &&& lctx.iommu_root_table_lock_map().dom().is_empty()
    &&& lctx.allocator_quota_4k_lock_map().dom().is_empty()
    &&& lctx.allocator_cache_4k_lock_map().dom().is_empty()
    &&& lctx.allocator_global_pool_4k_lock_map().dom().is_empty()
    &&& lctx.allocator_quota_2m_lock_map().dom().is_empty()
    &&& lctx.allocator_cache_2m_lock_map().dom().is_empty()
    &&& lctx.allocator_global_pool_2m_lock_map().dom().is_empty()
    &&& lctx.allocator_quota_1g_lock_map().dom().is_empty()
    &&& lctx.allocator_cache_1g_lock_map().dom().is_empty()
    &&& lctx.allocator_global_pool_1g_lock_map().dom().is_empty()
    &&& lctx.pagetable_lock_map().dom() =~= set![pagetable]
    &&& lctx.pagetable_window_lock_map().dom().is_empty()
    &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write)
    &&& lctx.iommu_table_lock_map().dom() =~= match iommu_perm { Some(_) => set![iommu_table->Some_0], None => Set::empty() }
    &&& iommu_perm is Some ==> typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), iommu_table->Some_0, TypedLockMode::Write)
    &&& !target.view().zombie
    &&& target.view().pt_ptr == pagetable
    &&& target.view().it_ptr == iommu_table
    &&& target.view().children.view().len() == 0
    &&& target.view().owned_thrds.view().len() == 0
    &&& k.pt_mp.dom().contains(pagetable)
    &&& k.pt_mp.spec_index(pagetable).view().higher.prc_ptr == chain[chain.len() - 1]
    &&& pagetable_perm.state() is WriteLock
    &&& pagetable_perm.thread_id() == lctx.thread_id()
    &&& pagetable_perm.token() == k.pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id
    &&& iommu_perm is Some ==> iommu_table is Some
    &&& iommu_perm is Some ==> {
        let it = k.it_mp.spec_index(iommu_table->Some_0);
        &&& k.it_mp.dom().contains(iommu_table->Some_0)
        &&& it.view().prc_ptr == chain[chain.len() - 1]
        &&& iommu_perm->Some_0.state() is WriteLock
        &&& iommu_perm->Some_0.thread_id() == lctx.thread_id()
        &&& iommu_perm->Some_0.token() == it.locking_thread()->Write_lock_id
    }
}

/// Detaching every PCI function in the array of the target's write-held page table `pagetable` under the root-table lock and
/// the write lock of the target's IOMMU table `iommu_table`: each such function loses its context entry, owners untouched,
/// and the table drops its DID, whose IOTLB domain alone is emptied and whose context-cache entries stay only where still
/// present. Lock owners, lock ids, and every other object stay.
#[verifier::opaque]
pub(crate) open spec fn kill_unown_detach_eof_transition_framing(pre: KernelK, post: KernelK, pagetable: RwLockPageTableRoot, iommu_table: RwLockPageTableRoot) -> bool {
    let empty_tlb = SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() };
    let pci = pre.pt_mp.spec_index(pagetable).view().higher.pci;
    let table = pre.it_mp.spec_index(iommu_table);
    &&& post == (KernelK { irt: post.irt, iommu_tlb: post.iommu_tlb, it_mp: post.it_mp, ..pre })
    &&& post.irt.locking_thread() == pre.irt.locking_thread()
    &&& post.irt.view().table_base() == pre.irt.view().table_base()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& forall|b: usize, d: usize, f: usize| #![trigger post.irt.view().spec_index_owner(b, d, f)] #![trigger post.irt.view().spec_index_iommu_root(b, d, f)]
        #![trigger post.irt.view().spec_index_iommu_did(b, d, f)] pci_bdf_valid(b, d, f) ==> {
        let detached = pci.view().dom().contains((b, d, f));
        &&& post.irt.view().spec_index_owner(b, d, f) == pre.irt.view().spec_index_owner(b, d, f)
        &&& post.irt.view().spec_index_iommu_root(b, d, f) == if detached { None } else { pre.irt.view().spec_index_iommu_root(b, d, f) }
        &&& post.irt.view().spec_index_iommu_did(b, d, f) == if detached { None } else { pre.irt.view().spec_index_iommu_did(b, d, f) }
    }
    &&& post.it_mp.unchanged_except(&pre.it_mp, iommu_table)
    &&& post.it_mp.spec_index(iommu_table).locking_thread() == table.locking_thread()
    &&& post.it_mp.spec_index(iommu_table).being_killed() == table.being_killed()
    &&& post.it_mp.spec_index(iommu_table).view() == (IommuTable { did: None, ..table.view() })
    &&& post.it_mp.spec_index(iommu_table).view().page_closure() == table.view().page_closure()
    &&& post.it_mp.spec_index(iommu_table).view().mapping_4k() == table.view().mapping_4k()
    &&& table.view().did matches Some(did) ==> {
        &&& post.iommu_tlb.view() == pre.iommu_tlb.view().insert(did, empty_tlb)
        &&& forall|x: VtdDomainId| #![trigger post.iommu_tlb.spec_index(x)] x != did ==> post.iommu_tlb.spec_index(x) == pre.iommu_tlb.spec_index(x)
        &&& post.iommu_tlb.structure_caches() == pre.iommu_tlb.structure_caches().insert(did, post.iommu_tlb.structure_cache(did))
        &&& post.iommu_tlb.structure_cache(did).is_empty()
        &&& Map::new(post.iommu_tlb.context_cache().dom().filter(|bdf: PciBdf| post.iommu_tlb.context_cache()[bdf].1 != did), |bdf: PciBdf| post.iommu_tlb.context_cache()[bdf])
            == Map::new(pre.iommu_tlb.context_cache().dom().filter(|bdf: PciBdf| pre.iommu_tlb.context_cache()[bdf].1 != did), |bdf: PciBdf| pre.iommu_tlb.context_cache()[bdf])
        &&& forall|bdf: PciBdf| #![trigger post.iommu_tlb.context_cache().dom().contains(bdf)] post.iommu_tlb.context_cache().dom().contains(bdf) && post.iommu_tlb.context_cache()[bdf].1 == did
            ==> iommu_context_entry_matches(post, bdf, post.iommu_tlb.context_cache()[bdf])
        &&& post.iommu_tlb.pending_dma() =~= pre.iommu_tlb.pending_dma().filter(|r: PendingDma| r.did != did)
    }
    &&& table.view().did is None ==> post.iommu_tlb == pre.iommu_tlb
}

/// The write-held allocator `allc_ptr` regains `returned` quota; nothing else in its map changes.
pub(crate) open spec fn kill_quota_eof_allocator_returned<const SIZE: usize>(pre_allocators: PageAllocatorUnLockedMap<SIZE>, post_allocators: PageAllocatorUnLockedMap<SIZE>, allc_ptr: RwLockPageAllocatorPtr, returned: int) -> bool {
    let allocator = pre_allocators.spec_index(allc_ptr);
    &&& post_allocators.unchanged_except(&pre_allocators, allc_ptr)
    &&& post_allocators.spec_index(allc_ptr).quota.view() == (AllocatorQuota { value: (allocator.quota.view().value + returned) as usize, ..allocator.quota.view() })
    &&& post_allocators.spec_index(allc_ptr).quota.is_init()
    &&& post_allocators.spec_index(allc_ptr).quota.view_rodata() == allocator.quota.view_rodata()
    &&& post_allocators.spec_index(allc_ptr).quota.view_ghost() == allocator.quota.view_ghost()
    &&& post_allocators.spec_index(allc_ptr).quota.locking_thread() == allocator.quota.locking_thread()
    &&& post_allocators.spec_index(allc_ptr).quota.being_killed() == allocator.quota.being_killed()
    &&& post_allocators.spec_index(allc_ptr) == (PageAllocator { quota: post_allocators.spec_index(allc_ptr).quota, ..allocator })
}

/// The target's selected quota goes to the killer's process when both are in the same container, or else to the target
/// container's allocator. The target loses that quota; every other field and lock owner stays unchanged.
#[verifier::opaque]
pub(crate) open spec fn kill_quota_eof_transition_framing(pre: KernelK, post: KernelK, killer_prc_ptr: RwLockProcessPtr, prc_ptr: RwLockProcessPtr, allc_ptr: RwLockPageAllocatorPtr, size: PageSize) -> bool {
    let same = pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn;
    let process = pre.prc_mp.spec_index(prc_ptr);
    let returned = match size { PageSize::SZ4k => process.view().quota_4k, PageSize::SZ2m => process.view().quota_2m, PageSize::SZ1g => process.view().quota_1g };
    &&& post == (KernelK { prc_mp: post.prc_mp, allc_4k_mp: post.allc_4k_mp, allc_2m_mp: post.allc_2m_mp, allc_1g_mp: post.allc_1g_mp, ..pre })
    &&& (same || !(size is SZ4k)) ==> post.allc_4k_mp == pre.allc_4k_mp
    &&& (same || !(size is SZ2m)) ==> post.allc_2m_mp == pre.allc_2m_mp
    &&& (same || !(size is SZ1g)) ==> post.allc_1g_mp == pre.allc_1g_mp
    &&& !same && size is SZ4k ==> kill_quota_eof_allocator_returned(pre.allc_4k_mp, post.allc_4k_mp, allc_ptr, returned as int)
    &&& !same && size is SZ2m ==> kill_quota_eof_allocator_returned(pre.allc_2m_mp, post.allc_2m_mp, allc_ptr, returned as int)
    &&& !same && size is SZ1g ==> kill_quota_eof_allocator_returned(pre.allc_1g_mp, post.allc_1g_mp, allc_ptr, returned as int)
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) && p != prc_ptr && (!same || p != killer_prc_ptr) ==> post.prc_mp.spec_index(p) == pre.prc_mp.spec_index(p)
    &&& same ==> {
        let old_killer_process = pre.prc_mp.spec_index(killer_prc_ptr);
        let new_killer_process = post.prc_mp.spec_index(killer_prc_ptr);
        &&& new_killer_process.is_init()
        &&& new_killer_process.view() == match size {
            PageSize::SZ4k => Process { quota_4k: (old_killer_process.view().quota_4k + returned) as usize, ..old_killer_process.view() },
            PageSize::SZ2m => Process { quota_2m: (old_killer_process.view().quota_2m + returned) as usize, ..old_killer_process.view() },
            PageSize::SZ1g => Process { quota_1g: (old_killer_process.view().quota_1g + returned) as usize, ..old_killer_process.view() },
        }
        &&& new_killer_process.view_rodata() == old_killer_process.view_rodata()
        &&& new_killer_process.view_ghost() == old_killer_process.view_ghost()
        &&& new_killer_process.locking_thread() == old_killer_process.locking_thread()
        &&& new_killer_process.control() == old_killer_process.control()
        &&& new_killer_process.view_lock() == old_killer_process.view_lock()
        &&& new_killer_process.being_killed() == old_killer_process.being_killed()
        &&& new_killer_process.killer_info() == old_killer_process.killer_info()
    }
    &&& post.prc_mp.spec_index(prc_ptr).is_init()
    &&& post.prc_mp.spec_index(prc_ptr).view() == match size {
        PageSize::SZ4k => Process { quota_4k: 0, ..process.view() },
        PageSize::SZ2m => Process { quota_2m: 0, ..process.view() },
        PageSize::SZ1g => Process { quota_1g: 0, ..process.view() },
    }
    &&& post.prc_mp.spec_index(prc_ptr).view_rodata() == process.view_rodata()
    &&& post.prc_mp.spec_index(prc_ptr).view_ghost() == process.view_ghost()
    &&& post.prc_mp.spec_index(prc_ptr).locking_thread() == process.locking_thread()
    &&& post.prc_mp.spec_index(prc_ptr).control() == process.control()
    &&& post.prc_mp.spec_index(prc_ptr).view_lock() == process.view_lock()
    &&& post.prc_mp.spec_index(prc_ptr).being_killed() == process.being_killed()
    &&& post.prc_mp.spec_index(prc_ptr).killer_info() == process.killer_info()
    &&& forall|a: RwLockPageAllocatorPtr, c: CpuId| #![trigger post.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c)]
        post.allc_1g_mp.dom().contains(a) ==> pre.allc_1g_mp.dom().contains(a) && post.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c) == pre.allc_1g_mp.spec_index(a).cpu_caches.spec_index(c)
}

/// Marking the reclaimed target `prc_ptr`, whose tables map nothing and which owns no thread, as having emptied its
/// tables while it and its tables are still write-held. Lock owners, lock ids, and every other object stay.
#[verifier::opaque]
pub(crate) open spec fn kill_tables_emptied_eof_transition_framing(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr) -> bool {
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& post == (KernelK { prc_mp: post.prc_mp, ..pre })
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& post.prc_mp.perms_wf()
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& post.prc_mp.spec_index(prc_ptr).is_init()
    &&& post.prc_mp.spec_index(prc_ptr).view() == (Process { state: Ghost(ProcessState::TablesEmptied), ..process.view() })
    &&& post.prc_mp.spec_index(prc_ptr).view_rodata() == process.view_rodata()
    &&& post.prc_mp.spec_index(prc_ptr).view_ghost() == process.view_ghost()
    &&& post.prc_mp.spec_index(prc_ptr).locking_thread() == process.locking_thread()
    &&& post.prc_mp.spec_index(prc_ptr).being_killed() == process.being_killed()
    &&& post.prc_mp.spec_index(prc_ptr).killer_info() == process.killer_info()
}

/// Making the reclaimed target `prc_ptr` a zombie: it keeps every field but becomes a zombie, and the write-held PCID
/// allocator `pcid_allc_ptr` of its container releases its PCID. Lock owners, lock ids, and every other object stay.
#[verifier::opaque]
pub(crate) open spec fn kill_zombify_eof_transition_framing(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr) -> bool {
    let process = pre.prc_mp.spec_index(prc_ptr);
    let pcid = process.view().pcid;
    let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
    let pre_counter = pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
    let post_counter = post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
    let pre_allocator = pre.pcid_allc_mp.spec_index(pcid_allc_ptr);
    let post_allocator = post.pcid_allc_mp.spec_index(pcid_allc_ptr);
    &&& post == (KernelK { prc_mp: post.prc_mp, pcid_allc_mp: post.pcid_allc_mp, pcid_counters_mp: post.pcid_counters_mp, ..pre })
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& post.prc_mp.perms_wf()
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& post.prc_mp.spec_index(prc_ptr).is_init()
    &&& post.prc_mp.spec_index(prc_ptr).view() == (Process { zombie: true, state: Ghost(ProcessState::Zombie), ..process.view() })
    &&& post.prc_mp.spec_index(prc_ptr).view_rodata() == process.view_rodata()
    &&& post.prc_mp.spec_index(prc_ptr).view_ghost() == process.view_ghost()
    &&& post.prc_mp.spec_index(prc_ptr).locking_thread() == process.locking_thread()
    &&& post.prc_mp.spec_index(prc_ptr).being_killed() == process.being_killed()
    &&& post.prc_mp.spec_index(prc_ptr).killer_info() == process.killer_info()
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
            ==> post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p) == pre.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)
    &&& post.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread() == pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread()
    &&& post_counter.index == pre_counter.index
    &&& pre_counter.holders.view().contains(prc_ptr)
    &&& post_counter.holders.view() == pre_counter.holders.view().remove(prc_ptr)
    &&& post_counter.count + 1 == pre_counter.count
    &&& if pre_counter.count == 1 {
        &&& post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, pcid_allc_ptr)
        &&& post_allocator.view().owning_ctn == pre_allocator.view().owning_ctn
        &&& post_allocator.view().ctn_depth == pre_allocator.view().ctn_depth
        &&& post_allocator.view().free_stack.view() == pre_allocator.view().free_stack.view().push(pcid)
        &&& forall|q: Pcid| #![trigger post_allocator.view().free_stack.view().contains(q)]
            post_allocator.view().free_stack.view().contains(q) <==> q == pcid || pre_allocator.view().free_stack.view().contains(q)
        &&& post_allocator.view_ghost().reserved == pre_allocator.view_ghost().reserved.remove(pcid)
        &&& post_allocator.locking_thread() == pre_allocator.locking_thread()
        &&& post_allocator.being_killed() == pre_allocator.being_killed()
    } else { post.pcid_allc_mp == pre.pcid_allc_mp }
}
} // verus!
