use vstd::prelude::*;
use crate::*;

verus! {
impl KernelK {
    /// The thread of `lctx` holds no lock of any kernel object: no needflush cell, cpu, offline flag, page, container, process,
    /// thread, endpoint, page table, IOMMU table, the IOMMU root table, scheduler shard, cpu set, PCID allocator, or allocator
    /// pool, quota or cpu cache. Other threads may hold locks.
    #[verifier::opaque]
    pub open spec fn all_objects_unlocked(&self, lctx: &LocalContext) -> bool {
        &&& forall|cpu_id: CpuId, pcid: Pcid|
            #![trigger self.pcid_needflush.spec_index(cpu_id, pcid).locked_by_thread(lctx.thread_id())]
            index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) ==> !self.pcid_needflush.spec_index(cpu_id, pcid).locked_by_thread(lctx.thread_id())
        &&& forall|cpu_id: CpuId|
            #![trigger self.cpu_arr.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id()), index_valid(NUM_CPUS, cpu_id)]
            index_valid(NUM_CPUS, cpu_id) ==> !self.cpu_arr.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id())
        &&& forall|flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId|
            #![trigger self.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id), index_valid(NUM_CPUS, cpu_id)]
            self.cpu_offline_mp.dom().contains(flags_ptr) && index_valid(NUM_CPUS, cpu_id) ==> !self.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id())
        &&& forall|p_i: PageIndex| #![trigger self.pg_arr.spec_index(p_i), index_valid(NUM_PAGES, p_i)] index_valid(NUM_PAGES, p_i) ==> !self.pg_arr.spec_index(p_i).view().locked_by_thread(lctx.thread_id())
        &&& forall|c: RwLockContainerPtr| #![trigger self.ctn_mp.dom().contains(c)] self.ctn_mp.dom().contains(c) ==> !self.ctn_mp.spec_index(c).locked_by_thread(lctx.thread_id())
        &&& forall|p: RwLockProcessPtr| #![trigger self.prc_mp.dom().contains(p)] self.prc_mp.dom().contains(p) ==> !self.prc_mp.spec_index(p).locked_by_thread(lctx.thread_id())
        &&& forall|t: RwLockThreadPtr| #![trigger self.thrd_mp.spec_index(t)] self.thrd_mp.dom().contains(t) ==> !self.thrd_mp.spec_index(t).locked_by_thread(lctx.thread_id())
        &&& forall|e: RwLockEndpointPtr| #![trigger self.edp_mp.spec_index(e)] self.edp_mp.dom().contains(e) ==> !self.edp_mp.spec_index(e).locked_by_thread(lctx.thread_id())
        &&& forall|pt: RwLockPageTableRoot| #![trigger self.pt_mp.spec_index(pt).locked_by_thread(lctx.thread_id())] self.pt_mp.dom().contains(pt) ==> !self.pt_mp.spec_index(pt).locked_by_thread(lctx.thread_id())
        &&& forall|it: RwLockPageTableRoot|
            #![trigger self.it_mp.spec_index(it).locked_by_thread(lctx.thread_id())]
            self.it_mp.dom().contains(it) ==> !self.it_mp.spec_index(it).locked_by_thread(lctx.thread_id())
        &&& !self.irt.locked_by_thread(lctx.thread_id())
        &&& forall|s: RwLockSchedulerPtr, cpu_id: CpuId|
            #![trigger self.sched_mp.spec_index(s).shards.spec_index(cpu_id), index_valid(NUM_CPUS, cpu_id)]
            self.sched_mp.dom().contains(s) && index_valid(NUM_CPUS, cpu_id) ==> !self.sched_mp.spec_index(s).shards.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id())
        &&& forall|cpu_set_ptr: RwLockCpuSetPtr|
            #![trigger self.cpu_set_mp.spec_index(cpu_set_ptr).locked_by_thread(lctx.thread_id())]
            self.cpu_set_mp.dom().contains(cpu_set_ptr) ==> !self.cpu_set_mp.spec_index(cpu_set_ptr).locked_by_thread(lctx.thread_id())
        &&& forall|table_ptr: RwLockPcidCountersPtr, pcid: Pcid|
            #![trigger self.pcid_counters_mp.spec_index(table_ptr).cells.spec_index(pcid).view().locked_by_thread(lctx.thread_id())]
            self.pcid_counters_mp.dom().contains(table_ptr) && pcid_valid(pcid) ==> !self.pcid_counters_mp.spec_index(table_ptr).cells.spec_index(pcid).view().locked_by_thread(lctx.thread_id())
        &&& forall|pa: RwLockPcidAllocatorPtr|
            #![trigger self.pcid_allc_mp.spec_index(pa).locked_by_thread(lctx.thread_id())]
            self.pcid_allc_mp.dom().contains(pa) ==> !self.pcid_allc_mp.spec_index(pa).locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr|
            #![trigger self.allc_4k_mp.spec_index(a).global_pool]
            self.allc_4k_mp.dom().contains(a) ==> !self.allc_4k_mp.spec_index(a).global_pool.locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr|
            #![trigger self.allc_4k_mp.spec_index(a).quota]
            self.allc_4k_mp.dom().contains(a) ==> !self.allc_4k_mp.spec_index(a).quota.locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr, cpu_id: CpuId|
            #![trigger self.allc_4k_mp.spec_index(a).cpu_caches.spec_index(cpu_id), index_valid(NUM_CPUS, cpu_id)]
            self.allc_4k_mp.dom().contains(a) && index_valid(NUM_CPUS, cpu_id) ==> !self.allc_4k_mp.spec_index(a).cpu_caches.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr|
            #![trigger self.allc_2m_mp.spec_index(a).global_pool]
            self.allc_2m_mp.dom().contains(a) ==> !self.allc_2m_mp.spec_index(a).global_pool.locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr|
            #![trigger self.allc_2m_mp.spec_index(a).quota]
            self.allc_2m_mp.dom().contains(a) ==> !self.allc_2m_mp.spec_index(a).quota.locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr, cpu_id: CpuId|
            #![trigger self.allc_2m_mp.spec_index(a).cpu_caches.spec_index(cpu_id), index_valid(NUM_CPUS, cpu_id)]
            self.allc_2m_mp.dom().contains(a) && index_valid(NUM_CPUS, cpu_id) ==> !self.allc_2m_mp.spec_index(a).cpu_caches.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr|
            #![trigger self.allc_1g_mp.spec_index(a).global_pool]
            self.allc_1g_mp.dom().contains(a) ==> !self.allc_1g_mp.spec_index(a).global_pool.locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr|
            #![trigger self.allc_1g_mp.spec_index(a).quota]
            self.allc_1g_mp.dom().contains(a) ==> !self.allc_1g_mp.spec_index(a).quota.locked_by_thread(lctx.thread_id())
        &&& forall|a: RwLockPageAllocatorPtr, cpu_id: CpuId|
            #![trigger self.allc_1g_mp.spec_index(a).cpu_caches.spec_index(cpu_id), index_valid(NUM_CPUS, cpu_id)]
            self.allc_1g_mp.dom().contains(a) && index_valid(NUM_CPUS, cpu_id) ==> !self.allc_1g_mp.spec_index(a).cpu_caches.spec_index(cpu_id).view().locked_by_thread(lctx.thread_id())
    }
}
}
