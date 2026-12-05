use vstd::prelude::*;
use vstd::assert_sets_equal;
use crate::*;

verus! {
pub tracked enum LCtxtLockState {
    Acquire,
    Release,
}

pub tracked struct LCtxtState {
    pub kernel_view_locking_state: LCtxtLockState,
}

pub ghost enum TypedLockMode {
    Read,
    Write,
}

pub ghost struct TypedHeldLock {
    pub lock_id: LockId,
    pub mode: TypedLockMode,
}

pub ghost struct AllocatorLockMaps {
    pub quota: Map<RwLockPageAllocatorPtr, TypedHeldLock>,
    pub cache: Map<(RwLockPageAllocatorPtr, CpuId), TypedHeldLock>,
    pub global_pool: Map<RwLockPageAllocatorPtr, TypedHeldLock>,
}

pub open spec fn typed_lock_map_contains_mode<K>(map: Map<K, TypedHeldLock>, key: K, mode: TypedLockMode) -> bool {
    map.dom().contains(key) && map.index(key).mode == mode
}

/// Per-thread record of held locks, one typed map per kernel object kind.
///
/// Every entry records the exact ordering id and mode used by the physical
/// lock; deadlock freedom is checked directly on these maps by
/// `lock_id_acyclic`. If a held object's dynamic ordering id changes during
/// Release, the entry is replaced explicitly by `update_lock_id`.
pub tracked struct LocalContext {
    ghost cpu_id: CpuId,
    ghost page_lock_map: Map<PageIndex, TypedHeldLock>,
    ghost cpu_lock_map: Map<CpuId, TypedHeldLock>,
    ghost pcid_needflush_lock_map: Map<(CpuId, Pcid), TypedHeldLock>,
    ghost cpu_offline_flag_lock_map: Map<(RwLockCpuOfflineFlagsPtr, CpuId), TypedHeldLock>,
    ghost container_lock_map: Map<RwLockContainerPtr, TypedHeldLock>,
    ghost process_lock_map: Map<RwLockProcessPtr, TypedHeldLock>,
    ghost thread_lock_map: Map<RwLockThreadPtr, TypedHeldLock>,
    ghost endpoint_lock_map: Map<RwLockEndpointPtr, TypedHeldLock>,
    ghost scheduler_lock_map: Map<(RwLockSchedulerPtr, CpuId), TypedHeldLock>,
    ghost pcid_counter_lock_map: Map<(RwLockPcidCountersPtr, Pcid), TypedHeldLock>,
    ghost pcid_allocator_lock_map: Map<RwLockPcidAllocatorPtr, TypedHeldLock>,
    ghost cpu_set_lock_map: Map<RwLockCpuSetPtr, TypedHeldLock>,
    ghost pagetable_lock_map: Map<RwLockPageTableRoot, TypedHeldLock>,
    ghost pagetable_window_lock_map: Map<(RwLockPageTableRoot, WindowVa), TypedHeldLock>,
    ghost iommu_table_lock_map: Map<RwLockPageTableRoot, TypedHeldLock>,
    ghost iommu_root_table_lock_map: Map<PAddr, TypedHeldLock>,
    ghost allocator_4k_lock_maps: AllocatorLockMaps,
    ghost allocator_2m_lock_maps: AllocatorLockMaps,
    ghost allocator_1g_lock_maps: AllocatorLockMaps,
    state: LCtxtState,
    /// This cpu's kernel-call permission while its thread is inside a kernel step; moved in by `KernelK::wlock_own_cpu` and
    /// back to the cpu object by `KernelK::wunlock_own_cpu`.
    kernel_call_perm: Option<KernelCallPerm>,
}

impl LocalContext {
    pub proof fn new_bootstrap(cpu_id: CpuId) -> (tracked ret: Self)
        requires
            index_valid(NUM_CPUS, cpu_id),
        ensures
            ret.cpu_id() == cpu_id,
            ret.kernel_view_locking_state() is Acquire,
            ret.no_locks_held(),
            ret.pagetable_window_lock_map().dom().is_empty(),
            ret.kernel_call_perm() is None,
    {
        let tracked state = LCtxtState { kernel_view_locking_state: LCtxtLockState::Acquire };
        let tracked ret = LocalContext {
            cpu_id, page_lock_map: Map::empty(), cpu_lock_map: Map::empty(), pcid_needflush_lock_map: Map::empty(), cpu_offline_flag_lock_map: Map::empty(),
            container_lock_map: Map::empty(), process_lock_map: Map::empty(), thread_lock_map: Map::empty(), endpoint_lock_map: Map::empty(), scheduler_lock_map: Map::empty(),
            pcid_counter_lock_map: Map::empty(), pcid_allocator_lock_map: Map::empty(), cpu_set_lock_map: Map::empty(), pagetable_lock_map: Map::empty(), pagetable_window_lock_map: Map::empty(), iommu_table_lock_map: Map::empty(),
            iommu_root_table_lock_map: Map::empty(),
            allocator_4k_lock_maps: AllocatorLockMaps { quota: Map::empty(), cache: Map::empty(), global_pool: Map::empty() },
            allocator_2m_lock_maps: AllocatorLockMaps { quota: Map::empty(), cache: Map::empty(), global_pool: Map::empty() },
            allocator_1g_lock_maps: AllocatorLockMaps { quota: Map::empty(), cache: Map::empty(), global_pool: Map::empty() },
            state, kernel_call_perm: None,
        };
        ret
    }

    /// The executing CPU, fixed for this kernel execution; must be bound at entry.
    pub closed spec fn cpu_id(&self) -> CpuId { self.cpu_id }
    /// The lock-holder id of this execution: its cpu.
    pub open spec fn thread_id(&self) -> LockThreadId { self.cpu_id() }
    pub closed spec fn page_lock_map(&self) -> Map<PageIndex, TypedHeldLock> { self.page_lock_map }
    pub closed spec fn cpu_lock_map(&self) -> Map<CpuId, TypedHeldLock> { self.cpu_lock_map }
    pub closed spec fn pcid_needflush_lock_map(&self) -> Map<(CpuId, Pcid), TypedHeldLock> { self.pcid_needflush_lock_map }
    pub closed spec fn cpu_offline_flag_lock_map(&self) -> Map<(RwLockCpuOfflineFlagsPtr, CpuId), TypedHeldLock> { self.cpu_offline_flag_lock_map }
    pub closed spec fn container_lock_map(&self) -> Map<RwLockContainerPtr, TypedHeldLock> { self.container_lock_map }
    pub closed spec fn process_lock_map(&self) -> Map<RwLockProcessPtr, TypedHeldLock> { self.process_lock_map }
    pub closed spec fn thread_lock_map(&self) -> Map<RwLockThreadPtr, TypedHeldLock> { self.thread_lock_map }
    pub closed spec fn endpoint_lock_map(&self) -> Map<RwLockEndpointPtr, TypedHeldLock> { self.endpoint_lock_map }
    pub closed spec fn scheduler_lock_map(&self) -> Map<(RwLockSchedulerPtr, CpuId), TypedHeldLock> { self.scheduler_lock_map }
    pub closed spec fn pcid_counter_lock_map(&self) -> Map<(RwLockPcidCountersPtr, Pcid), TypedHeldLock> { self.pcid_counter_lock_map }
    pub closed spec fn pcid_allocator_lock_map(&self) -> Map<RwLockPcidAllocatorPtr, TypedHeldLock> { self.pcid_allocator_lock_map }
    pub closed spec fn cpu_set_lock_map(&self) -> Map<RwLockCpuSetPtr, TypedHeldLock> { self.cpu_set_lock_map }
    pub closed spec fn pagetable_lock_map(&self) -> Map<RwLockPageTableRoot, TypedHeldLock> { self.pagetable_lock_map }
    pub closed spec fn pagetable_window_lock_map(&self) -> Map<(RwLockPageTableRoot, WindowVa), TypedHeldLock> { self.pagetable_window_lock_map }
    pub closed spec fn iommu_table_lock_map(&self) -> Map<RwLockPageTableRoot, TypedHeldLock> { self.iommu_table_lock_map }
    pub closed spec fn iommu_root_table_lock_map(&self) -> Map<PAddr, TypedHeldLock> { self.iommu_root_table_lock_map }
    pub closed spec fn allocator_4k_lock_maps(&self) -> AllocatorLockMaps { self.allocator_4k_lock_maps }
    pub closed spec fn allocator_2m_lock_maps(&self) -> AllocatorLockMaps { self.allocator_2m_lock_maps }
    pub closed spec fn allocator_1g_lock_maps(&self) -> AllocatorLockMaps { self.allocator_1g_lock_maps }
    pub open spec fn allocator_quota_4k_lock_map(&self) -> Map<RwLockPageAllocatorPtr, TypedHeldLock> { self.allocator_4k_lock_maps().quota }
    pub open spec fn allocator_quota_2m_lock_map(&self) -> Map<RwLockPageAllocatorPtr, TypedHeldLock> { self.allocator_2m_lock_maps().quota }
    pub open spec fn allocator_quota_1g_lock_map(&self) -> Map<RwLockPageAllocatorPtr, TypedHeldLock> { self.allocator_1g_lock_maps().quota }
    pub open spec fn allocator_cache_4k_lock_map(&self) -> Map<(RwLockPageAllocatorPtr, CpuId), TypedHeldLock> { self.allocator_4k_lock_maps().cache }
    pub open spec fn allocator_cache_2m_lock_map(&self) -> Map<(RwLockPageAllocatorPtr, CpuId), TypedHeldLock> { self.allocator_2m_lock_maps().cache }
    pub open spec fn allocator_cache_1g_lock_map(&self) -> Map<(RwLockPageAllocatorPtr, CpuId), TypedHeldLock> { self.allocator_1g_lock_maps().cache }
    pub open spec fn allocator_global_pool_4k_lock_map(&self) -> Map<RwLockPageAllocatorPtr, TypedHeldLock> { self.allocator_4k_lock_maps().global_pool }
    pub open spec fn allocator_global_pool_2m_lock_map(&self) -> Map<RwLockPageAllocatorPtr, TypedHeldLock> { self.allocator_2m_lock_maps().global_pool }
    pub open spec fn allocator_global_pool_1g_lock_map(&self) -> Map<RwLockPageAllocatorPtr, TypedHeldLock> { self.allocator_1g_lock_maps().global_pool }
    pub closed spec fn kernel_view_locking_state(&self) -> LCtxtLockState { self.state.kernel_view_locking_state }
    /// The cpu whose kernel-call permission this context holds; `Some` only inside a kernel step of the own cpu.
    pub closed spec fn kernel_call_perm(&self) -> Option<CpuId> { match self.kernel_call_perm { Some(perm) => Some(perm.cpu_id()), None => None } }

    /// Type invariant: a held kernel-call permission is the one of this context's own cpu.
    #[verifier::type_invariant]
    pub open spec fn kernel_call_perm_wf(&self) -> bool { self.kernel_call_perm() is Some ==> self.kernel_call_perm() == Some(self.cpu_id()) }

    /// Remove the kernel-call permission slot, leaving it empty.
    pub proof fn take_kernel_call_perm(tracked &mut self) -> (tracked ret: Option<KernelCallPerm>)
        ensures
            ret is Some ==> ret->Some_0.cpu_id() == old(self).cpu_id(),
            old(self).kernel_call_perm() == (if ret is Some { Some(ret->Some_0.cpu_id()) } else { None::<CpuId> }),
            final(self).kernel_call_perm() is None,
            final(self).cpu_id() == old(self).cpu_id(),
            final(self).thread_id() == old(self).thread_id(),
            final(self).kernel_view_locking_state() == old(self).kernel_view_locking_state(),
            typed_lock_maps_unchanged(old(self), final(self)),
    {
        use_type_invariant(&*self);
        let tracked mut slot = None;
        vstd::modes::tracked_swap(&mut self.kernel_call_perm, &mut slot);
        slot
    }

    /// Fill the kernel-call permission slot with `perm`, which belongs to this cpu.
    pub proof fn put_kernel_call_perm(tracked &mut self, tracked perm: Option<KernelCallPerm>)
        requires
            perm is Some ==> perm->Some_0.cpu_id() == old(self).cpu_id(),
        ensures
            final(self).kernel_call_perm() == (if perm is Some { Some(perm->Some_0.cpu_id()) } else { None::<CpuId> }),
            final(self).cpu_id() == old(self).cpu_id(),
            final(self).thread_id() == old(self).thread_id(),
            final(self).kernel_view_locking_state() == old(self).kernel_view_locking_state(),
            typed_lock_maps_unchanged(old(self), final(self)),
    {
        self.kernel_call_perm = perm;
    }

    pub open spec fn typed_lock_entry(&self, obj_id: KernelObjId) -> Option<TypedHeldLock> {
        match obj_id {
            KernelObjId::Page(index) => if self.page_lock_map().dom().contains(index) { Some(self.page_lock_map().index(index)) } else { None },
            KernelObjId::Cpu(cpu_id) => if self.cpu_lock_map().dom().contains(cpu_id) { Some(self.cpu_lock_map().index(cpu_id)) } else { None },
            KernelObjId::PcidNeedFlush(cpu_id, pcid) => if self.pcid_needflush_lock_map().dom().contains((cpu_id, pcid)) { Some(self.pcid_needflush_lock_map().index((cpu_id, pcid))) } else { None },
            KernelObjId::CpuOfflineFlag(ptr, cpu_id) => if self.cpu_offline_flag_lock_map().dom().contains((ptr, cpu_id)) { Some(self.cpu_offline_flag_lock_map().index((ptr, cpu_id))) } else { None },
            KernelObjId::Container(ptr) => if self.container_lock_map().dom().contains(ptr) { Some(self.container_lock_map().index(ptr)) } else { None },
            KernelObjId::Process(ptr) => if self.process_lock_map().dom().contains(ptr) { Some(self.process_lock_map().index(ptr)) } else { None },
            KernelObjId::Thread(ptr) => if self.thread_lock_map().dom().contains(ptr) { Some(self.thread_lock_map().index(ptr)) } else { None },
            KernelObjId::Endpoint(ptr) => if self.endpoint_lock_map().dom().contains(ptr) { Some(self.endpoint_lock_map().index(ptr)) } else { None },
            KernelObjId::SchedulerShard(ptr, cpu_id) => if self.scheduler_lock_map().dom().contains((ptr, cpu_id)) { Some(self.scheduler_lock_map().index((ptr, cpu_id))) } else { None },
            KernelObjId::PcidCounter(ptr, pcid) => if self.pcid_counter_lock_map().dom().contains((ptr, pcid)) { Some(self.pcid_counter_lock_map().index((ptr, pcid))) } else { None },
            KernelObjId::PcidAllocator(ptr) => if self.pcid_allocator_lock_map().dom().contains(ptr) { Some(self.pcid_allocator_lock_map().index(ptr)) } else { None },
            KernelObjId::CpuSet(ptr) => if self.cpu_set_lock_map().dom().contains(ptr) { Some(self.cpu_set_lock_map().index(ptr)) } else { None },
            KernelObjId::PageTable(ptr) => if self.pagetable_lock_map().dom().contains(ptr) { Some(self.pagetable_lock_map().index(ptr)) } else { None },
            KernelObjId::PageTableWindow(ptr, w) => if self.pagetable_window_lock_map().dom().contains((ptr, w)) { Some(self.pagetable_window_lock_map().index((ptr, w))) } else { None },
            KernelObjId::IommuTable(ptr) => if self.iommu_table_lock_map().dom().contains(ptr) { Some(self.iommu_table_lock_map().index(ptr)) } else { None },
            KernelObjId::IommuRootTable(table_base) => if self.iommu_root_table_lock_map().dom().contains(table_base) { Some(self.iommu_root_table_lock_map().index(table_base)) } else { None },
            KernelObjId::AllocatorQuota(PageSize::SZ4k, ptr) => if self.allocator_quota_4k_lock_map().dom().contains(ptr) { Some(self.allocator_quota_4k_lock_map().index(ptr)) } else { None },
            KernelObjId::AllocatorQuota(PageSize::SZ2m, ptr) => if self.allocator_quota_2m_lock_map().dom().contains(ptr) { Some(self.allocator_quota_2m_lock_map().index(ptr)) } else { None },
            KernelObjId::AllocatorQuota(PageSize::SZ1g, ptr) => if self.allocator_quota_1g_lock_map().dom().contains(ptr) { Some(self.allocator_quota_1g_lock_map().index(ptr)) } else { None },
            KernelObjId::AllocatorCache(PageSize::SZ4k, ptr, cpu_id) => if self.allocator_cache_4k_lock_map().dom().contains((ptr, cpu_id)) { Some(self.allocator_cache_4k_lock_map().index((ptr, cpu_id))) } else { None },
            KernelObjId::AllocatorCache(PageSize::SZ2m, ptr, cpu_id) => if self.allocator_cache_2m_lock_map().dom().contains((ptr, cpu_id)) { Some(self.allocator_cache_2m_lock_map().index((ptr, cpu_id))) } else { None },
            KernelObjId::AllocatorCache(PageSize::SZ1g, ptr, cpu_id) => if self.allocator_cache_1g_lock_map().dom().contains((ptr, cpu_id)) { Some(self.allocator_cache_1g_lock_map().index((ptr, cpu_id))) } else { None },
            KernelObjId::AllocatorGlobalPool(PageSize::SZ4k, ptr) => if self.allocator_global_pool_4k_lock_map().dom().contains(ptr) { Some(self.allocator_global_pool_4k_lock_map().index(ptr)) } else { None },
            KernelObjId::AllocatorGlobalPool(PageSize::SZ2m, ptr) => if self.allocator_global_pool_2m_lock_map().dom().contains(ptr) { Some(self.allocator_global_pool_2m_lock_map().index(ptr)) } else { None },
            KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, ptr) => if self.allocator_global_pool_1g_lock_map().dom().contains(ptr) { Some(self.allocator_global_pool_1g_lock_map().index(ptr)) } else { None },
        }
    }

    pub open spec fn lock_entry_contains(&self, lock_id: LockId, obj_id: KernelObjId) -> bool {
        match self.typed_lock_entry(obj_id) {
            Some(entry) => entry.lock_id == lock_id,
            None => false,
        }
    }

    pub open spec fn no_locks_held(&self) -> bool {
        &&& self.page_lock_map().dom().is_empty()
        &&& self.cpu_lock_map().dom().is_empty()
        &&& self.pcid_needflush_lock_map().dom().is_empty()
        &&& self.cpu_offline_flag_lock_map().dom().is_empty()
        &&& self.container_lock_map().dom().is_empty()
        &&& self.process_lock_map().dom().is_empty()
        &&& self.thread_lock_map().dom().is_empty()
        &&& self.endpoint_lock_map().dom().is_empty()
        &&& self.scheduler_lock_map().dom().is_empty()
        &&& self.pcid_counter_lock_map().dom().is_empty()
        &&& self.pcid_allocator_lock_map().dom().is_empty()
        &&& self.cpu_set_lock_map().dom().is_empty()
        &&& self.pagetable_lock_map().dom().is_empty()
        &&& self.pagetable_window_lock_map().dom().is_empty()
        &&& self.iommu_table_lock_map().dom().is_empty()
        &&& self.iommu_root_table_lock_map().dom().is_empty()
        &&& self.allocator_quota_4k_lock_map().dom().is_empty()
        &&& self.allocator_cache_4k_lock_map().dom().is_empty()
        &&& self.allocator_global_pool_4k_lock_map().dom().is_empty()
        &&& self.allocator_quota_2m_lock_map().dom().is_empty()
        &&& self.allocator_cache_2m_lock_map().dom().is_empty()
        &&& self.allocator_global_pool_2m_lock_map().dom().is_empty()
        &&& self.allocator_quota_1g_lock_map().dom().is_empty()
        &&& self.allocator_cache_1g_lock_map().dom().is_empty()
        &&& self.allocator_global_pool_1g_lock_map().dom().is_empty()
    }

    /// `lock_id` is strictly greater than every held id.
    #[verifier::opaque]
    pub open spec fn lock_id_acyclic(&self, lock_id: LockId) -> bool {
        &&& typed_lock_map_ids_lt(self.page_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.cpu_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.pcid_needflush_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.cpu_offline_flag_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.container_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.process_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.thread_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.endpoint_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.scheduler_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.pcid_counter_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.pcid_allocator_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.cpu_set_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.pagetable_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.pagetable_window_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.iommu_table_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.iommu_root_table_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.allocator_quota_4k_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.allocator_cache_4k_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.allocator_global_pool_4k_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.allocator_quota_2m_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.allocator_cache_2m_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.allocator_global_pool_2m_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.allocator_quota_1g_lock_map(), lock_id)
        &&& typed_lock_map_2d_ids_lt(self.allocator_cache_1g_lock_map(), lock_id)
        &&& typed_lock_map_ids_lt(self.allocator_global_pool_1g_lock_map(), lock_id)
    }

    /// Every held lock has a major strictly below `major`.
    pub open spec fn held_lock_majors_lt(&self, major: LockMajorId) -> bool {
        &&& typed_lock_map_majors_lt(self.page_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.cpu_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.pcid_needflush_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.cpu_offline_flag_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.container_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.process_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.thread_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.endpoint_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.scheduler_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.pcid_counter_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.pcid_allocator_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.cpu_set_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.pagetable_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.pagetable_window_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.iommu_table_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.iommu_root_table_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.allocator_quota_4k_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.allocator_cache_4k_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.allocator_global_pool_4k_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.allocator_quota_2m_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.allocator_cache_2m_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.allocator_global_pool_2m_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.allocator_quota_1g_lock_map(), major)
        &&& typed_lock_map_2d_majors_lt(self.allocator_cache_1g_lock_map(), major)
        &&& typed_lock_map_majors_lt(self.allocator_global_pool_1g_lock_map(), major)
    }

    pub open spec fn holds_no_allocator_locks(&self, page_size: PageSize) -> bool {
        match page_size {
            PageSize::SZ4k => {
                &&& self.allocator_quota_4k_lock_map().dom().is_empty()
                &&& self.allocator_cache_4k_lock_map().dom().is_empty()
                &&& self.allocator_global_pool_4k_lock_map().dom().is_empty()
            },
            PageSize::SZ2m => {
                &&& self.allocator_quota_2m_lock_map().dom().is_empty()
                &&& self.allocator_cache_2m_lock_map().dom().is_empty()
                &&& self.allocator_global_pool_2m_lock_map().dom().is_empty()
            },
            PageSize::SZ1g => {
                &&& self.allocator_quota_1g_lock_map().dom().is_empty()
                &&& self.allocator_cache_1g_lock_map().dom().is_empty()
                &&& self.allocator_global_pool_1g_lock_map().dom().is_empty()
            },
        }
    }

    /// TCB: close the Acquire phase without changing either held-lock representation.
    #[verifier::external_body]
    pub proof fn enter_kernel_view_release(tracked &mut self)
        requires
            old(self).kernel_view_locking_state() is Acquire,
        ensures
            final(self).cpu_id() == old(self).cpu_id(),
            final(self).thread_id() == old(self).thread_id(),
            final(self).kernel_view_locking_state() is Release,
            typed_lock_maps_unchanged(old(self), final(self)),
    {
        unimplemented!()
    }

    /// TCB: replace one held object's dynamic id during Release.
    #[verifier::external_body]
    pub proof fn update_lock_id(tracked &mut self, obj_id: KernelObjId, old_lock_id: LockId, new_lock_id: LockId)
        requires
            old(self).kernel_view_locking_state() is Release,
            old(self).lock_entry_contains(old_lock_id, obj_id),
        ensures
            final(self).cpu_id() == old(self).cpu_id(),
            typed_lock_maps_inserted(old(self), final(self), obj_id, TypedHeldLock { lock_id: new_lock_id, mode: match old(self).typed_lock_entry(obj_id) { Some(entry) => entry.mode, None => TypedLockMode::Write } }),
            final(self).thread_lock_map() == match obj_id {
                KernelObjId::Thread(ptr) => old(self).thread_lock_map().insert(ptr, TypedHeldLock { lock_id: new_lock_id, mode: match old(self).typed_lock_entry(obj_id) { Some(entry) => entry.mode, None => TypedLockMode::Write } }),
                _ => old(self).thread_lock_map(),
            },
            final(self).typed_lock_entry(obj_id) == Some(TypedHeldLock { lock_id: new_lock_id, mode: match old(self).typed_lock_entry(obj_id) { Some(entry) => entry.mode, None => TypedLockMode::Write } }),
            final(self).lock_entry_contains(new_lock_id, obj_id),
            final(self).thread_id() == old(self).thread_id(),
            old_lock_id != new_lock_id ==> !final(self).lock_entry_contains(old_lock_id, obj_id),
            final(self).kernel_view_locking_state() == old(self).kernel_view_locking_state(),
    {
        unimplemented!()
    }
}

/// Every entry of one typed lock map has a lock major strictly below `major`.
pub open spec fn typed_lock_map_majors_lt<K>(held_locks: Map<K, TypedHeldLock>, major: LockMajorId) -> bool {
    forall|key: K| #![trigger held_locks.dom().contains(key)] held_locks.dom().contains(key) ==> held_locks.index(key).lock_id.major < major
}

/// Two-key variant of `typed_lock_map_majors_lt`.
pub open spec fn typed_lock_map_2d_majors_lt<K1, K2>(held_locks: Map<(K1, K2), TypedHeldLock>, major: LockMajorId) -> bool {
    forall|k1: K1, k2: K2| #![trigger held_locks.dom().contains((k1, k2))] held_locks.dom().contains((k1, k2)) ==> held_locks.index((k1, k2)).lock_id.major < major
}

/// Every entry of one typed lock map has a lock id strictly below `lock_id`.
pub open spec fn typed_lock_map_ids_lt<K>(held_locks: Map<K, TypedHeldLock>, lock_id: LockId) -> bool {
    forall|key: K| #![trigger held_locks.dom().contains(key)] held_locks.dom().contains(key) ==> lock_id.spec_gt(held_locks.index(key).lock_id)
}

/// Two-key variant of `typed_lock_map_ids_lt`, triggered on the tuple key like the tuple-keyed alignment predicates.
pub open spec fn typed_lock_map_2d_ids_lt<K1, K2>(held_locks: Map<(K1, K2), TypedHeldLock>, lock_id: LockId) -> bool {
    forall|k1: K1, k2: K2| #![trigger held_locks.dom().contains((k1, k2))] held_locks.dom().contains((k1, k2)) ==> lock_id.spec_gt(held_locks.index((k1, k2)).lock_id)
}

pub open spec fn typed_lock_maps_unchanged(old: &LocalContext, new: &LocalContext) -> bool {
    &&& new.page_lock_map() == old.page_lock_map()
    &&& new.cpu_lock_map() == old.cpu_lock_map()
    &&& new.pcid_needflush_lock_map() == old.pcid_needflush_lock_map()
    &&& new.cpu_offline_flag_lock_map() == old.cpu_offline_flag_lock_map()
    &&& new.container_lock_map() == old.container_lock_map()
    &&& new.process_lock_map() == old.process_lock_map()
    &&& new.thread_lock_map() == old.thread_lock_map()
    &&& new.endpoint_lock_map() == old.endpoint_lock_map()
    &&& new.scheduler_lock_map() == old.scheduler_lock_map()
    &&& new.pcid_counter_lock_map() == old.pcid_counter_lock_map()
    &&& new.pcid_allocator_lock_map() == old.pcid_allocator_lock_map()
    &&& new.cpu_set_lock_map() == old.cpu_set_lock_map()
    &&& new.pagetable_lock_map() == old.pagetable_lock_map()
    &&& new.pagetable_window_lock_map() == old.pagetable_window_lock_map()
    &&& new.iommu_table_lock_map() == old.iommu_table_lock_map()
    &&& new.iommu_root_table_lock_map() == old.iommu_root_table_lock_map()
    &&& new.allocator_quota_4k_lock_map() == old.allocator_quota_4k_lock_map()
    &&& new.allocator_cache_4k_lock_map() == old.allocator_cache_4k_lock_map()
    &&& new.allocator_global_pool_4k_lock_map() == old.allocator_global_pool_4k_lock_map()
    &&& new.allocator_2m_lock_maps() == old.allocator_2m_lock_maps()
    &&& new.allocator_1g_lock_maps() == old.allocator_1g_lock_maps()
}

/// A typed lock map that gains an absent entry and loses it again is restored; a matched lock/unlock pair keeps the map.
pub broadcast proof fn typed_lock_map_insert_absent_then_remove_implies_unchanged<K>(held_locks: Map<K, TypedHeldLock>, key: K, entry: TypedHeldLock)
    requires !held_locks.dom().contains(key),
    ensures #[trigger] held_locks.insert(key, entry).remove(key) == held_locks,
{}

/// Every typed lock map other than the 2M-window map is unchanged.
pub open spec fn nonwindow_typed_lock_maps_unchanged(old: &LocalContext, new: &LocalContext) -> bool {
    &&& new.page_lock_map() == old.page_lock_map()
    &&& new.cpu_lock_map() == old.cpu_lock_map()
    &&& new.pcid_needflush_lock_map() == old.pcid_needflush_lock_map()
    &&& new.cpu_offline_flag_lock_map() == old.cpu_offline_flag_lock_map()
    &&& new.container_lock_map() == old.container_lock_map()
    &&& new.process_lock_map() == old.process_lock_map()
    &&& new.thread_lock_map() == old.thread_lock_map()
    &&& new.endpoint_lock_map() == old.endpoint_lock_map()
    &&& new.scheduler_lock_map() == old.scheduler_lock_map()
    &&& new.pcid_counter_lock_map() == old.pcid_counter_lock_map()
    &&& new.pcid_allocator_lock_map() == old.pcid_allocator_lock_map()
    &&& new.cpu_set_lock_map() == old.cpu_set_lock_map()
    &&& new.pagetable_lock_map() == old.pagetable_lock_map()
    &&& new.iommu_table_lock_map() == old.iommu_table_lock_map()
    &&& new.iommu_root_table_lock_map() == old.iommu_root_table_lock_map()
    &&& new.allocator_quota_4k_lock_map() == old.allocator_quota_4k_lock_map()
    &&& new.allocator_cache_4k_lock_map() == old.allocator_cache_4k_lock_map()
    &&& new.allocator_global_pool_4k_lock_map() == old.allocator_global_pool_4k_lock_map()
    &&& new.allocator_2m_lock_maps() == old.allocator_2m_lock_maps()
    &&& new.allocator_1g_lock_maps() == old.allocator_1g_lock_maps()
}

pub open spec fn typed_lock_maps_inserted(old: &LocalContext, new: &LocalContext, obj_id: KernelObjId, entry: TypedHeldLock) -> bool {
    &&& new.page_lock_map() == match obj_id {
        KernelObjId::Page(index) => old.page_lock_map().insert(index, entry),
        _ => old.page_lock_map(),
    }
    &&& new.cpu_lock_map() == match obj_id {
        KernelObjId::Cpu(cpu_id) => old.cpu_lock_map().insert(cpu_id, entry),
        _ => old.cpu_lock_map(),
    }
    &&& new.pcid_needflush_lock_map() == match obj_id {
        KernelObjId::PcidNeedFlush(cpu_id, pcid) => old.pcid_needflush_lock_map().insert((cpu_id, pcid), entry),
        _ => old.pcid_needflush_lock_map(),
    }
    &&& new.cpu_offline_flag_lock_map() == match obj_id {
        KernelObjId::CpuOfflineFlag(ptr, cpu_id) => old.cpu_offline_flag_lock_map().insert((ptr, cpu_id), entry),
        _ => old.cpu_offline_flag_lock_map(),
    }
    &&& new.container_lock_map() == match obj_id {
        KernelObjId::Container(ptr) => old.container_lock_map().insert(ptr, entry),
        _ => old.container_lock_map(),
    }
    &&& new.process_lock_map() == match obj_id {
        KernelObjId::Process(ptr) => old.process_lock_map().insert(ptr, entry),
        _ => old.process_lock_map(),
    }
    &&& new.thread_lock_map() == match obj_id {
        KernelObjId::Thread(ptr) => old.thread_lock_map().insert(ptr, entry),
        _ => old.thread_lock_map(),
    }
    &&& new.endpoint_lock_map() == match obj_id {
        KernelObjId::Endpoint(ptr) => old.endpoint_lock_map().insert(ptr, entry),
        _ => old.endpoint_lock_map(),
    }
    &&& new.scheduler_lock_map() == match obj_id {
        KernelObjId::SchedulerShard(ptr, cpu_id) => old.scheduler_lock_map().insert((ptr, cpu_id), entry),
        _ => old.scheduler_lock_map(),
    }
    &&& new.pcid_counter_lock_map() == match obj_id {
        KernelObjId::PcidCounter(ptr, pcid) => old.pcid_counter_lock_map().insert((ptr, pcid), entry),
        _ => old.pcid_counter_lock_map(),
    }
    &&& new.pcid_allocator_lock_map() == match obj_id {
        KernelObjId::PcidAllocator(ptr) => old.pcid_allocator_lock_map().insert(ptr, entry),
        _ => old.pcid_allocator_lock_map(),
    }
    &&& new.cpu_set_lock_map() == match obj_id {
        KernelObjId::CpuSet(ptr) => old.cpu_set_lock_map().insert(ptr, entry),
        _ => old.cpu_set_lock_map(),
    }
    &&& new.pagetable_lock_map() == match obj_id {
        KernelObjId::PageTable(ptr) => old.pagetable_lock_map().insert(ptr, entry),
        _ => old.pagetable_lock_map(),
    }
    &&& new.pagetable_window_lock_map() == match obj_id {
        KernelObjId::PageTableWindow(ptr, w) => old.pagetable_window_lock_map().insert((ptr, w), entry),
        _ => old.pagetable_window_lock_map(),
    }
    &&& new.iommu_table_lock_map() == match obj_id {
        KernelObjId::IommuTable(ptr) => old.iommu_table_lock_map().insert(ptr, entry),
        _ => old.iommu_table_lock_map(),
    }
    &&& new.iommu_root_table_lock_map() == match obj_id {
        KernelObjId::IommuRootTable(table_base) => old.iommu_root_table_lock_map().insert(table_base, entry),
        _ => old.iommu_root_table_lock_map(),
    }
    &&& new.allocator_quota_4k_lock_map() == match obj_id {
        KernelObjId::AllocatorQuota(PageSize::SZ4k, ptr) => old.allocator_quota_4k_lock_map().insert(ptr, entry),
        _ => old.allocator_quota_4k_lock_map(),
    }
    &&& new.allocator_cache_4k_lock_map() == match obj_id {
        KernelObjId::AllocatorCache(PageSize::SZ4k, ptr, cpu_id) => old.allocator_cache_4k_lock_map().insert((ptr, cpu_id), entry),
        _ => old.allocator_cache_4k_lock_map(),
    }
    &&& new.allocator_global_pool_4k_lock_map() == match obj_id {
        KernelObjId::AllocatorGlobalPool(PageSize::SZ4k, ptr) => old.allocator_global_pool_4k_lock_map().insert(ptr, entry),
        _ => old.allocator_global_pool_4k_lock_map(),
    }
    &&& new.allocator_2m_lock_maps() == match obj_id {
        KernelObjId::AllocatorQuota(PageSize::SZ2m, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_2m_lock_map().insert(ptr, entry), cache: old.allocator_cache_2m_lock_map(), global_pool: old.allocator_global_pool_2m_lock_map() },
        KernelObjId::AllocatorCache(PageSize::SZ2m, ptr, cpu_id) => AllocatorLockMaps {
            quota: old.allocator_quota_2m_lock_map(), cache: old.allocator_cache_2m_lock_map().insert((ptr, cpu_id), entry), global_pool: old.allocator_global_pool_2m_lock_map() },
        KernelObjId::AllocatorGlobalPool(PageSize::SZ2m, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_2m_lock_map(), cache: old.allocator_cache_2m_lock_map(), global_pool: old.allocator_global_pool_2m_lock_map().insert(ptr, entry) },
        _ => old.allocator_2m_lock_maps(),
    }
    &&& new.allocator_1g_lock_maps() == match obj_id {
        KernelObjId::AllocatorQuota(PageSize::SZ1g, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_1g_lock_map().insert(ptr, entry), cache: old.allocator_cache_1g_lock_map(), global_pool: old.allocator_global_pool_1g_lock_map() },
        KernelObjId::AllocatorCache(PageSize::SZ1g, ptr, cpu_id) => AllocatorLockMaps {
            quota: old.allocator_quota_1g_lock_map(), cache: old.allocator_cache_1g_lock_map().insert((ptr, cpu_id), entry), global_pool: old.allocator_global_pool_1g_lock_map() },
        KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_1g_lock_map(), cache: old.allocator_cache_1g_lock_map(), global_pool: old.allocator_global_pool_1g_lock_map().insert(ptr, entry) },
        _ => old.allocator_1g_lock_maps(),
    }
}

pub open spec fn typed_lock_maps_removed(old: &LocalContext, new: &LocalContext, obj_id: KernelObjId) -> bool {
    &&& new.page_lock_map() == match obj_id {
        KernelObjId::Page(index) => old.page_lock_map().remove(index),
        _ => old.page_lock_map(),
    }
    &&& new.cpu_lock_map() == match obj_id {
        KernelObjId::Cpu(cpu_id) => old.cpu_lock_map().remove(cpu_id),
        _ => old.cpu_lock_map(),
    }
    &&& new.pcid_needflush_lock_map() == match obj_id {
        KernelObjId::PcidNeedFlush(cpu_id, pcid) => old.pcid_needflush_lock_map().remove((cpu_id, pcid)),
        _ => old.pcid_needflush_lock_map(),
    }
    &&& new.cpu_offline_flag_lock_map() == match obj_id {
        KernelObjId::CpuOfflineFlag(ptr, cpu_id) => old.cpu_offline_flag_lock_map().remove((ptr, cpu_id)),
        _ => old.cpu_offline_flag_lock_map(),
    }
    &&& new.container_lock_map() == match obj_id {
        KernelObjId::Container(ptr) => old.container_lock_map().remove(ptr),
        _ => old.container_lock_map(),
    }
    &&& new.process_lock_map() == match obj_id {
        KernelObjId::Process(ptr) => old.process_lock_map().remove(ptr),
        _ => old.process_lock_map(),
    }
    &&& new.thread_lock_map() == match obj_id {
        KernelObjId::Thread(ptr) => old.thread_lock_map().remove(ptr),
        _ => old.thread_lock_map(),
    }
    &&& new.endpoint_lock_map() == match obj_id {
        KernelObjId::Endpoint(ptr) => old.endpoint_lock_map().remove(ptr),
        _ => old.endpoint_lock_map(),
    }
    &&& new.scheduler_lock_map() == match obj_id {
        KernelObjId::SchedulerShard(ptr, cpu_id) => old.scheduler_lock_map().remove((ptr, cpu_id)),
        _ => old.scheduler_lock_map(),
    }
    &&& new.pcid_counter_lock_map() == match obj_id {
        KernelObjId::PcidCounter(ptr, pcid) => old.pcid_counter_lock_map().remove((ptr, pcid)),
        _ => old.pcid_counter_lock_map(),
    }
    &&& new.pcid_allocator_lock_map() == match obj_id {
        KernelObjId::PcidAllocator(ptr) => old.pcid_allocator_lock_map().remove(ptr),
        _ => old.pcid_allocator_lock_map(),
    }
    &&& new.cpu_set_lock_map() == match obj_id {
        KernelObjId::CpuSet(ptr) => old.cpu_set_lock_map().remove(ptr),
        _ => old.cpu_set_lock_map(),
    }
    &&& new.pagetable_lock_map() == match obj_id {
        KernelObjId::PageTable(ptr) => old.pagetable_lock_map().remove(ptr),
        _ => old.pagetable_lock_map(),
    }
    &&& new.pagetable_window_lock_map() == match obj_id {
        KernelObjId::PageTableWindow(ptr, w) => old.pagetable_window_lock_map().remove((ptr, w)),
        _ => old.pagetable_window_lock_map(),
    }
    &&& new.iommu_table_lock_map() == match obj_id {
        KernelObjId::IommuTable(ptr) => old.iommu_table_lock_map().remove(ptr),
        _ => old.iommu_table_lock_map(),
    }
    &&& new.iommu_root_table_lock_map() == match obj_id {
        KernelObjId::IommuRootTable(table_base) => old.iommu_root_table_lock_map().remove(table_base),
        _ => old.iommu_root_table_lock_map(),
    }
    &&& new.allocator_quota_4k_lock_map() == match obj_id {
        KernelObjId::AllocatorQuota(PageSize::SZ4k, ptr) => old.allocator_quota_4k_lock_map().remove(ptr),
        _ => old.allocator_quota_4k_lock_map(),
    }
    &&& new.allocator_cache_4k_lock_map() == match obj_id {
        KernelObjId::AllocatorCache(PageSize::SZ4k, ptr, cpu_id) => old.allocator_cache_4k_lock_map().remove((ptr, cpu_id)),
        _ => old.allocator_cache_4k_lock_map(),
    }
    &&& new.allocator_global_pool_4k_lock_map() == match obj_id {
        KernelObjId::AllocatorGlobalPool(PageSize::SZ4k, ptr) => old.allocator_global_pool_4k_lock_map().remove(ptr),
        _ => old.allocator_global_pool_4k_lock_map(),
    }
    &&& new.allocator_2m_lock_maps() == match obj_id {
        KernelObjId::AllocatorQuota(PageSize::SZ2m, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_2m_lock_map().remove(ptr), cache: old.allocator_cache_2m_lock_map(), global_pool: old.allocator_global_pool_2m_lock_map() },
        KernelObjId::AllocatorCache(PageSize::SZ2m, ptr, cpu_id) => AllocatorLockMaps {
            quota: old.allocator_quota_2m_lock_map(), cache: old.allocator_cache_2m_lock_map().remove((ptr, cpu_id)), global_pool: old.allocator_global_pool_2m_lock_map() },
        KernelObjId::AllocatorGlobalPool(PageSize::SZ2m, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_2m_lock_map(), cache: old.allocator_cache_2m_lock_map(), global_pool: old.allocator_global_pool_2m_lock_map().remove(ptr) },
        _ => old.allocator_2m_lock_maps(),
    }
    &&& new.allocator_1g_lock_maps() == match obj_id {
        KernelObjId::AllocatorQuota(PageSize::SZ1g, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_1g_lock_map().remove(ptr), cache: old.allocator_cache_1g_lock_map(), global_pool: old.allocator_global_pool_1g_lock_map() },
        KernelObjId::AllocatorCache(PageSize::SZ1g, ptr, cpu_id) => AllocatorLockMaps {
            quota: old.allocator_quota_1g_lock_map(), cache: old.allocator_cache_1g_lock_map().remove((ptr, cpu_id)), global_pool: old.allocator_global_pool_1g_lock_map() },
        KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, ptr) => AllocatorLockMaps {
            quota: old.allocator_quota_1g_lock_map(), cache: old.allocator_cache_1g_lock_map(), global_pool: old.allocator_global_pool_1g_lock_map().remove(ptr) },
        _ => old.allocator_1g_lock_maps(),
    }
}

pub open spec fn lock_ensures(old: &LocalContext, new: &LocalContext, lock_id: LockId, obj_id: KernelObjId) -> bool {
    &&& new.cpu_id() == old.cpu_id()
    &&& new.thread_id() == old.thread_id()
    &&& new.kernel_view_locking_state() is Acquire
    &&& typed_lock_maps_inserted(old, new, obj_id, TypedHeldLock { lock_id, mode: TypedLockMode::Write })
}

pub open spec fn rlock_lctx_ensures(old: &LocalContext, new: &LocalContext, lock_id: LockId, obj_id: KernelObjId) -> bool {
    &&& new.cpu_id() == old.cpu_id()
    &&& new.thread_id() == old.thread_id()
    &&& new.kernel_view_locking_state() is Acquire
    &&& typed_lock_maps_inserted(old, new, obj_id, TypedHeldLock { lock_id, mode: TypedLockMode::Read })
}

/// A downgrade keeps the held entry and its ordering id and turns its mode to Read; the locking phase stays.
pub open spec fn downgrade_lctx_ensures(old: &LocalContext, new: &LocalContext, lock_id: LockId, obj_id: KernelObjId) -> bool {
    &&& new.cpu_id() == old.cpu_id()
    &&& new.thread_id() == old.thread_id()
    &&& new.kernel_view_locking_state() == old.kernel_view_locking_state()
    &&& typed_lock_maps_inserted(old, new, obj_id, TypedHeldLock { lock_id, mode: TypedLockMode::Read })
}

pub open spec fn unlock_ensures(old: &LocalContext, new: &LocalContext, obj_id: KernelObjId, lock_id: LockId) -> bool {
    &&& new.cpu_id() == old.cpu_id()
    &&& new.thread_id() == old.thread_id()
    &&& old.kernel_view_locking_state() is Acquire ==> new.kernel_view_locking_state() is Release
    &&& old.kernel_view_locking_state() is Release ==> new.kernel_view_locking_state() is Release
    &&& typed_lock_maps_removed(old, new, obj_id)
}
}
