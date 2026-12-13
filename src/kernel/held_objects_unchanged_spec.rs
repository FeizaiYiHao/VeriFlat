use vstd::prelude::*;
use crate::*;

verus! {
/// Every container this context holds stays present with its payload, rodata, lock state, initialization flag, locking thread and
/// control word unchanged. Its ghost value (`view_ghost`) is not covered.
pub open spec fn held_containers_unchanged(pre: ContainerLockedMap, post: ContainerLockedMap, lctx: &LocalContext) -> bool {
    forall|c: RwLockContainerPtr|
        #![trigger lctx.container_lock_map().dom().contains(c)]
        #![trigger pre.spec_index(c)]
        #![trigger post.spec_index(c)]
        lctx.container_lock_map().dom().contains(c) ==> {
            &&& post.dom().contains(c)
            &&& post.spec_index(c).view_lock() == pre.spec_index(c).view_lock()
            &&& post.spec_index(c).is_init() == pre.spec_index(c).is_init()
            &&& post.spec_index(c).view() == pre.spec_index(c).view()
            &&& post.spec_index(c).view_rodata() == pre.spec_index(c).view_rodata()
            &&& post.spec_index(c).locking_thread() == pre.spec_index(c).locking_thread()
            &&& post.spec_index(c).control() == pre.spec_index(c).control()
        }
}

/// Every process this context holds stays present with its payload, rodata, lock state, initialization flag, locking thread and
/// control word unchanged. Its ghost value (`view_ghost`) is not covered.
pub open spec fn held_processes_unchanged(pre: ProcessLockedMap, post: ProcessLockedMap, lctx: &LocalContext) -> bool {
    forall|p: RwLockProcessPtr|
        #![trigger lctx.process_lock_map().dom().contains(p)]
        #![trigger pre.spec_index(p)]
        #![trigger post.spec_index(p)]
        lctx.process_lock_map().dom().contains(p) ==> {
            &&& post.dom().contains(p)
            &&& post.spec_index(p).view_lock() == pre.spec_index(p).view_lock()
            &&& post.spec_index(p).is_init() == pre.spec_index(p).is_init()
            &&& post.spec_index(p).view() == pre.spec_index(p).view()
            &&& post.spec_index(p).view_rodata() == pre.spec_index(p).view_rodata()
            &&& post.spec_index(p).locking_thread() == pre.spec_index(p).locking_thread()
            &&& post.spec_index(p).control() == pre.spec_index(p).control()
        }
}

/// Owners of what this context holds cannot be freed between its sections, so their pointers are not reused: the owner
/// container of a held thread, process, or page, every container on a held thread's upper-container chain, the process of
/// a held thread that has not left it, and the process whose page table this context holds all stay present with their
/// rodata unchanged.
pub open spec fn held_owner_rodata_unchanged(pre: KernelK, post: KernelK, lctx: LocalContext) -> bool {
    &&& forall|t: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(t)] lctx.thread_lock_map().dom().contains(t) ==> {
        let thread = pre.thrd_mp.spec_index(t).view();
        let uppers = thread.upper_container_seq.view();
        &&& post.ctn_mp.dom().contains(thread.owning_container)
        &&& post.ctn_mp.spec_index(thread.owning_container).view_rodata() == pre.ctn_mp.spec_index(thread.owning_container).view_rodata()
        &&& forall|i: int| #![trigger uppers.spec_index(i)] 0 <= i < uppers.len() ==> post.ctn_mp.dom().contains(uppers.spec_index(i)) && post.ctn_mp.spec_index(uppers.spec_index(i)).view_rodata() == pre.ctn_mp.spec_index(uppers.spec_index(i)).view_rodata()
        &&& !thread_is_dangling(pre.thrd_mp.spec_index(t)) ==> post.prc_mp.dom().contains(thread.owning_proc)
        &&& !thread_is_dangling(pre.thrd_mp.spec_index(t)) ==> post.prc_mp.spec_index(thread.owning_proc).view_rodata() == pre.prc_mp.spec_index(thread.owning_proc).view_rodata()
    }
    &&& forall|p: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(p)] lctx.process_lock_map().dom().contains(p) ==> {
        let owner_ctn_ptr = pre.prc_mp.spec_index(p).view_rodata().view().owning_container;
        &&& post.ctn_mp.dom().contains(owner_ctn_ptr)
        &&& post.ctn_mp.spec_index(owner_ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(owner_ctn_ptr).view_rodata()
    }
    &&& forall|p_i: PageIndex| #![trigger lctx.page_lock_map().dom().contains(p_i)] lctx.page_lock_map().dom().contains(p_i) && !pre.pg_arr.spec_index(p_i).view().view().is_merged() ==> {
        let owner_ctn_ptr = pre.pg_arr.spec_index(p_i).view().view().owning_container;
        &&& post.ctn_mp.dom().contains(owner_ctn_ptr)
        &&& post.ctn_mp.spec_index(owner_ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(owner_ctn_ptr).view_rodata()
    }
    &&& forall|p: RwLockProcessPtr| #![trigger pre.prc_mp.spec_index(p).view_rodata()]
        pre.prc_mp.dom().contains(p) && lctx.pagetable_lock_map().dom().contains(pre.prc_mp.spec_index(p).view_rodata().view().pagetable) ==> {
            &&& post.prc_mp.dom().contains(p)
            &&& post.prc_mp.spec_index(p).view_rodata() == pre.prc_mp.spec_index(p).view_rodata()
        }
}

pub open spec fn held_threads_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap, lctx: &LocalContext) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        #![trigger pre.spec_index(t)]
        #![trigger post.spec_index(t)]
        lctx.thread_lock_map().dom().contains(t) ==> {
            &&& post.dom().contains(t)
            &&& post.spec_index(t).view_lock() == pre.spec_index(t).view_lock()
            &&& post.spec_index(t).is_init() == pre.spec_index(t).is_init()
            &&& post.spec_index(t).view() == pre.spec_index(t).view()
            &&& post.spec_index(t).view_rodata() == pre.spec_index(t).view_rodata()
            &&& post.spec_index(t).locking_thread() == pre.spec_index(t).locking_thread()
            &&& post.spec_index(t).control() == pre.spec_index(t).control()
        }
}

pub open spec fn held_threads_unchanged_except(pre: ThreadLockedMap, post: ThreadLockedMap, lctx: &LocalContext, exceptions: Set<RwLockThreadPtr>) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        #![trigger pre.spec_index(t)]
        #![trigger post.spec_index(t)]
        lctx.thread_lock_map().dom().contains(t) && !exceptions.contains(t) ==> {
            &&& post.dom().contains(t)
            &&& post.spec_index(t).view_lock() == pre.spec_index(t).view_lock()
            &&& post.spec_index(t).is_init() == pre.spec_index(t).is_init()
            &&& post.spec_index(t).view() == pre.spec_index(t).view()
            &&& post.spec_index(t).view_rodata() == pre.spec_index(t).view_rodata()
            &&& post.spec_index(t).locking_thread() == pre.spec_index(t).locking_thread()
            &&& post.spec_index(t).control() == pre.spec_index(t).control()
        }
}

pub open spec fn held_endpoints_unchanged(pre: EndpointLockedMap, post: EndpointLockedMap, lctx: &LocalContext) -> bool {
    forall|e: RwLockEndpointPtr|
        #![trigger lctx.endpoint_lock_map().dom().contains(e)]
        #![trigger pre.spec_index(e)]
        #![trigger post.spec_index(e)]
        lctx.endpoint_lock_map().dom().contains(e) ==> {
            &&& post.dom().contains(e)
            &&& post.spec_index(e) == pre.spec_index(e)
        }
}

pub open spec fn held_schedulers_unchanged(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, lctx: &LocalContext) -> bool {
    forall|s: RwLockSchedulerPtr, cpu_id: CpuId|
        #![trigger lctx.scheduler_lock_map().dom().contains((s, cpu_id))]
        #![trigger pre.spec_index(s).shards.spec_index(cpu_id)]
        #![trigger post.spec_index(s).shards.spec_index(cpu_id)]
        lctx.scheduler_lock_map().dom().contains((s, cpu_id)) ==> {
            &&& post.dom().contains(s)
            &&& post.spec_index(s).shards.spec_index(cpu_id) == pre.spec_index(s).shards.spec_index(cpu_id)
        }
}

pub open spec fn held_pcid_allocators_unchanged(pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, lctx: &LocalContext) -> bool {
    forall|pa: RwLockPcidAllocatorPtr|
        #![trigger lctx.pcid_allocator_lock_map().dom().contains(pa)]
        #![trigger pre.spec_index(pa)]
        #![trigger post.spec_index(pa)]
        lctx.pcid_allocator_lock_map().dom().contains(pa) ==> {
            &&& post.dom().contains(pa)
            &&& post.spec_index(pa) == pre.spec_index(pa)
        }
}

/// A write-held cpu set keeps its whole entry; a read-held one keeps its payload, this thread's read hold and reader
/// token, and its kill mark, while other readers may come and go.
pub open spec fn held_cpu_sets_unchanged(pre: CpuSetLockedMap, post: CpuSetLockedMap, lctx: &LocalContext) -> bool {
    forall|cpu_set_ptr: RwLockCpuSetPtr|
        #![trigger lctx.cpu_set_lock_map().dom().contains(cpu_set_ptr)]
        #![trigger pre.spec_index(cpu_set_ptr)]
        #![trigger post.spec_index(cpu_set_ptr)]
        lctx.cpu_set_lock_map().dom().contains(cpu_set_ptr) ==> {
            &&& post.dom().contains(cpu_set_ptr)
            &&& typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Write) ==> post.spec_index(cpu_set_ptr) == pre.spec_index(cpu_set_ptr)
            &&& typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Read) ==> {
                &&& post.spec_index(cpu_set_ptr).view() == pre.spec_index(cpu_set_ptr).view()
                &&& post.spec_index(cpu_set_ptr).rlocked_by_thread(lctx.thread_id())
                &&& post.spec_index(cpu_set_ptr).being_killed() == pre.spec_index(cpu_set_ptr).being_killed()
                &&& post.spec_index(cpu_set_ptr).locking_thread()->Read_reader_map.spec_index(lctx.thread_id()) == pre.spec_index(cpu_set_ptr).locking_thread()->Read_reader_map.spec_index(lctx.thread_id())
            }
        }
}

/// A write-held page table keeps its whole big-lock entry; a read-held one keeps its payload, this thread's read hold and reader token, and kill mark, while other readers and window updates proceed.
pub open spec fn held_pagetables_unchanged(pre: PageTableLockedMap, post: PageTableLockedMap, lctx: &LocalContext) -> bool {
    forall|pt: RwLockPageTableRoot|
        #![trigger lctx.pagetable_lock_map().dom().contains(pt)]
        #![trigger pre.spec_index(pt)]
        #![trigger post.spec_index(pt)]
        lctx.pagetable_lock_map().dom().contains(pt) ==> {
            &&& post.dom().contains(pt)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Write) ==> post.spec_index(pt) == pre.spec_index(pt)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Read) ==> {
                &&& post.spec_index(pt).view() == pre.spec_index(pt).view()
                &&& post.spec_index(pt).rlocked_by_thread(lctx.thread_id())
                &&& post.spec_index(pt).being_killed() == pre.spec_index(pt).being_killed()
                &&& post.spec_index(pt).locking_thread()->Read_reader_map.spec_index(lctx.thread_id()) == pre.spec_index(pt).locking_thread()->Read_reader_map.spec_index(lctx.thread_id())
            }
        }
}

pub open spec fn held_pagetables_unchanged_except(pre: PageTableLockedMap, post: PageTableLockedMap, lctx: &LocalContext, exceptions: Set<RwLockPageTableRoot>) -> bool {
    forall|pt: RwLockPageTableRoot|
        #![trigger lctx.pagetable_lock_map().dom().contains(pt)]
        #![trigger pre.spec_index(pt)]
        #![trigger post.spec_index(pt)]
        lctx.pagetable_lock_map().dom().contains(pt) && !exceptions.contains(pt) ==> {
            &&& post.dom().contains(pt)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Write) ==> post.spec_index(pt) == pre.spec_index(pt)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Read) ==> {
                &&& post.spec_index(pt).view() == pre.spec_index(pt).view()
                &&& post.spec_index(pt).rlocked_by_thread(lctx.thread_id())
                &&& post.spec_index(pt).being_killed() == pre.spec_index(pt).being_killed()
                &&& post.spec_index(pt).locking_thread()->Read_reader_map.spec_index(lctx.thread_id()) == pre.spec_index(pt).locking_thread()->Read_reader_map.spec_index(lctx.thread_id())
            }
        }
}

/// Each held 2M window `(pt, w)` keeps its window record (L2 page and entry, lock state, L1 table, stale CPUs),
/// every 4K leaf inside the window, and the 2M leaf at `w`.
pub open spec fn held_pagetable_windows_unchanged(pre_pt_mp: PageTableLockedMap, pre_pt_lower: PageTableLowerMap, post_pt_mp: PageTableLockedMap, post_pt_lower: PageTableLowerMap, lctx: &LocalContext) -> bool {
    forall|pt: RwLockPageTableRoot, w: WindowVa|
        #![trigger lctx.pagetable_window_lock_map().dom().contains((pt, w))]
        lctx.pagetable_window_lock_map().dom().contains((pt, w)) ==> {
            let pre = whole_pagetable(pre_pt_mp, pre_pt_lower, pt);
            let post = whole_pagetable(post_pt_mp, post_pt_lower, pt);
            &&& post.window_view(w) == pre.window_view(w)
            &&& forall|va: VAddr|
                #![trigger whole_pagetable(post_pt_mp, post_pt_lower, pt).mapping_4k().dom().contains(va)]
                #![trigger whole_pagetable(pre_pt_mp, pre_pt_lower, pt).mapping_4k().dom().contains(va)]
                spec_v2l4index(va) == spec_v2l4index(w.va) && spec_v2l3index(va) == spec_v2l3index(w.va) && spec_v2l2index(va) == spec_v2l2index(w.va) ==> {
                    &&& whole_pagetable(post_pt_mp, post_pt_lower, pt).mapping_4k().dom().contains(va) == whole_pagetable(pre_pt_mp, pre_pt_lower, pt).mapping_4k().dom().contains(va)
                    &&& whole_pagetable(pre_pt_mp, pre_pt_lower, pt).mapping_4k().dom().contains(va)
                        ==> whole_pagetable(post_pt_mp, post_pt_lower, pt).mapping_4k().spec_index(va) == whole_pagetable(pre_pt_mp, pre_pt_lower, pt).mapping_4k().spec_index(va)
                }
            &&& post.mapping_2m().dom().contains(w.va) == pre.mapping_2m().dom().contains(w.va)
            &&& pre.mapping_2m().dom().contains(w.va) ==> post.mapping_2m().spec_index(w.va) == pre.mapping_2m().spec_index(w.va)
        }
}

/// The 4K leaf `va` inside the held window `(pt, w)` is unchanged.
pub proof fn held_pagetable_window_mapping_4k_unchanged_at(
    pre_pt_mp: PageTableLockedMap, pre_lower: PageTableLowerMap, post_pt_mp: PageTableLockedMap, post_lower: PageTableLowerMap, lctx: &LocalContext, pt: RwLockPageTableRoot, w: WindowVa, va: VAddr,
)
    requires
        held_pagetable_windows_unchanged(pre_pt_mp, pre_lower, post_pt_mp, post_lower, lctx),
        lctx.pagetable_window_lock_map().dom().contains((pt, w)),
        spec_v2l4index(va) == spec_v2l4index(w.va) && spec_v2l3index(va) == spec_v2l3index(w.va) && spec_v2l2index(va) == spec_v2l2index(w.va),
    ensures
        whole_pagetable(post_pt_mp, post_lower, pt).mapping_4k().dom().contains(va) == whole_pagetable(pre_pt_mp, pre_lower, pt).mapping_4k().dom().contains(va),
        whole_pagetable(pre_pt_mp, pre_lower, pt).mapping_4k().dom().contains(va) ==> whole_pagetable(post_pt_mp, post_lower, pt).mapping_4k().spec_index(va) == whole_pagetable(pre_pt_mp, pre_lower, pt).mapping_4k().spec_index(va),
{}

pub open spec fn held_iommu_tables_unchanged(pre: IommuTableLockedMap, post: IommuTableLockedMap, lctx: &LocalContext) -> bool {
    forall|it: RwLockPageTableRoot|
        #![trigger lctx.iommu_table_lock_map().dom().contains(it)]
        #![trigger pre.spec_index(it)]
        #![trigger post.spec_index(it)]
        lctx.iommu_table_lock_map().dom().contains(it) ==> {
            &&& post.dom().contains(it)
            &&& post.spec_index(it) == pre.spec_index(it)
        }
}

/// Holding the one root-table lock pins the whole table.
pub open spec fn held_iommu_root_table_unchanged(pre: IommuRootTableLock, post: IommuRootTableLock, lctx: &LocalContext) -> bool {
    forall|table_base: PAddr| #![trigger lctx.iommu_root_table_lock_map().dom().contains(table_base)] lctx.iommu_root_table_lock_map().dom().contains(table_base) ==> post == pre
}

pub open spec fn held_pages_unchanged(pre: PageLockedArray, post: PageLockedArray, lctx: &LocalContext) -> bool {
    forall|p_i: PageIndex|
        #![trigger lctx.page_lock_map().dom().contains(p_i)]
        lctx.page_lock_map().dom().contains(p_i) ==> {
            &&& index_valid(NUM_PAGES, p_i)
            &&& post.spec_index(p_i).view() == pre.spec_index(p_i).view()
        }
}

pub open spec fn held_pages_unchanged_except(pre: PageLockedArray, post: PageLockedArray, lctx: &LocalContext, exceptions: Set<PageIndex>) -> bool {
    forall|p_i: PageIndex|
        #![trigger lctx.page_lock_map().dom().contains(p_i)]
        #![trigger pre.spec_index(p_i)]
        #![trigger post.spec_index(p_i)]
        lctx.page_lock_map().dom().contains(p_i) && !exceptions.contains(p_i) ==> {
            &&& index_valid(NUM_PAGES, p_i)
            &&& post.spec_index(p_i).view() == pre.spec_index(p_i).view()
        }
}

pub open spec fn held_cpus_unchanged(pre: CpuLockedArray, post: CpuLockedArray, lctx: &LocalContext) -> bool {
    forall|cpu_id: CpuId|
        #![trigger lctx.cpu_lock_map().dom().contains(cpu_id)]
        #![trigger pre.spec_index(cpu_id)]
        #![trigger post.spec_index(cpu_id)]
        lctx.cpu_lock_map().dom().contains(cpu_id) ==> {
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& post.spec_index(cpu_id).view().view_lock() == pre.spec_index(cpu_id).view().view_lock()
            &&& post.spec_index(cpu_id).view().is_init() == pre.spec_index(cpu_id).view().is_init()
            &&& post.spec_index(cpu_id).view().view() == pre.spec_index(cpu_id).view().view()
            &&& post.spec_index(cpu_id).view().view_rodata() == pre.spec_index(cpu_id).view().view_rodata()
            &&& post.spec_index(cpu_id).view().locking_thread() == pre.spec_index(cpu_id).view().locking_thread()
            &&& post.spec_index(cpu_id).view().control() == pre.spec_index(cpu_id).view().control()
        }
}

pub open spec fn held_allocator_objects_unchanged<const SIZE: usize>(pre: PageAllocatorUnLockedMap<SIZE>, post: PageAllocatorUnLockedMap<SIZE>, lctx: &LocalContext, page_size: PageSize) -> bool {
    let quota_lock_map = match page_size {
        PageSize::SZ4k => lctx.allocator_quota_4k_lock_map(),
        PageSize::SZ2m => lctx.allocator_quota_2m_lock_map(),
        PageSize::SZ1g => lctx.allocator_quota_1g_lock_map(),
    };
    let cache_lock_map = match page_size {
        PageSize::SZ4k => lctx.allocator_cache_4k_lock_map(),
        PageSize::SZ2m => lctx.allocator_cache_2m_lock_map(),
        PageSize::SZ1g => lctx.allocator_cache_1g_lock_map(),
    };
    let global_pool_lock_map = match page_size {
        PageSize::SZ4k => lctx.allocator_global_pool_4k_lock_map(),
        PageSize::SZ2m => lctx.allocator_global_pool_2m_lock_map(),
        PageSize::SZ1g => lctx.allocator_global_pool_1g_lock_map(),
    };
    &&& (forall|a: RwLockPageAllocatorPtr|
        #![trigger pre.spec_index(a)]
        #![trigger post.spec_index(a)]
        quota_lock_map.dom().contains(a) ==> {
            &&& post.dom().contains(a)
            &&& post.spec_index(a).quota == pre.spec_index(a).quota
        })
    &&& (forall|a: RwLockPageAllocatorPtr|
        #![trigger pre.spec_index(a)]
        #![trigger post.spec_index(a)]
        global_pool_lock_map.dom().contains(a) ==> {
            &&& post.dom().contains(a)
            &&& post.spec_index(a).global_pool == pre.spec_index(a).global_pool
        })
    &&& (forall|a: RwLockPageAllocatorPtr, cpu_id: CpuId|
        #![trigger pre.spec_index(a).cpu_caches.spec_index(cpu_id)]
        #![trigger post.spec_index(a).cpu_caches.spec_index(cpu_id)]
        cache_lock_map.dom().contains((a, cpu_id)) ==> {
            &&& post.dom().contains(a)
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& post.spec_index(a).cpu_caches.spec_index(cpu_id).view() == pre.spec_index(a).cpu_caches.spec_index(cpu_id).view()
        })
}
}
