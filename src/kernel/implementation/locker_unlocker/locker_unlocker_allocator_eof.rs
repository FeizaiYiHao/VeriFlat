use vstd::prelude::*;
use crate::*;

verus! {
/// A thread that meets an allocator lock's acquire conditions holds only locks below that lock's id `lock_id` (no owners, a major above
/// the scheduler lock's): its held cpus are not off, its held pages neither free nor merged, it holds no PCID lock, its held threads are
/// not scheduled unless `lock_id`'s major is above the scheduled-thread major, and every held allocator lock whose kind has a major not
/// below `lock_id`'s is below `lock_id`.
pub(super) proof fn allocator_acquire_conditions_implies_lock_id_acyclic(k: KernelK, lctx: LocalContext, lock_id: LockId)
    requires
        typed_lock_maps_aligned(&k, &lctx),
        lock_id.ctn_owner == LockOwnerId::None,
        lock_id.prc_owner == LockOwnerId::None,
        SCHEDULER_LOCK_MAJOR < lock_id.major,
        lctx.pcid_counter_lock_map().dom().is_empty(),
        lctx.pcid_allocator_lock_map().dom().is_empty(),
        lctx.pcid_needflush_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger lctx.cpu_lock_map().dom().contains(held_cpu_id)] lctx.cpu_lock_map().dom().contains(held_cpu_id) ==> !(k.cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger lctx.page_lock_map().dom().contains(held_page)] lctx.page_lock_map().dom().contains(held_page) ==> k.pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        THREAD_SCHEDULED_LOCK_MAJOR < lock_id.major
            || forall|held_thread: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(held_thread)] lctx.thread_lock_map().dom().contains(held_thread) ==> !(k.thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        ALLOCATOR_CACHE_4K_MAJOR < lock_id.major || typed_lock_map_2d_ids_lt(lctx.allocator_cache_4k_lock_map(), lock_id),
        ALLOCATOR_CACHE_2M_MAJOR < lock_id.major || typed_lock_map_2d_ids_lt(lctx.allocator_cache_2m_lock_map(), lock_id),
        ALLOCATOR_CACHE_1G_MAJOR < lock_id.major || typed_lock_map_2d_ids_lt(lctx.allocator_cache_1g_lock_map(), lock_id),
        ALLOCATOR_GLOBAL_POOL_4K_MAJOR < lock_id.major || typed_lock_map_ids_lt(lctx.allocator_global_pool_4k_lock_map(), lock_id),
        ALLOCATOR_GLOBAL_POOL_2M_MAJOR < lock_id.major || typed_lock_map_ids_lt(lctx.allocator_global_pool_2m_lock_map(), lock_id),
        ALLOCATOR_GLOBAL_POOL_1G_MAJOR < lock_id.major || typed_lock_map_ids_lt(lctx.allocator_global_pool_1g_lock_map(), lock_id),
        QUOTA_4K_MAJOR < lock_id.major || typed_lock_map_ids_lt(lctx.allocator_quota_4k_lock_map(), lock_id),
        QUOTA_2M_MAJOR < lock_id.major || typed_lock_map_ids_lt(lctx.allocator_quota_2m_lock_map(), lock_id),
        QUOTA_1G_MAJOR < lock_id.major || typed_lock_map_ids_lt(lctx.allocator_quota_1g_lock_map(), lock_id),
    ensures
        lctx.lock_id_acyclic(lock_id),
{
    assert(typed_lock_map_ids_lt(lctx.page_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.cpu_lock_map(), lock_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
    assert(typed_lock_map_ids_lt(lctx.container_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.process_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.thread_lock_map(), lock_id)
        && typed_lock_map_ids_lt(lctx.endpoint_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.cpu_set_lock_map(), lock_id)
        && typed_lock_map_ids_lt(lctx.pagetable_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.iommu_table_lock_map(), lock_id)) by { reveal(LockedMap::typed_lock_map_aligned); };
    assert(typed_lock_map_2d_ids_lt(lctx.cpu_offline_flag_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
    assert(typed_lock_map_2d_ids_lt(lctx.scheduler_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_shard_lock_map_aligned); };
    assert(typed_lock_map_2d_ids_lt(lctx.pagetable_window_lock_map(), lock_id)) by { reveal(pagetable_window_typed_lock_map_aligned); };
    assert(typed_lock_map_ids_lt(lctx.iommu_root_table_lock_map(), lock_id)) by { reveal(iommu_root_table_typed_lock_map_aligned); };
    assert(typed_lock_map_2d_ids_lt(lctx.allocator_cache_4k_lock_map(), lock_id) && typed_lock_map_2d_ids_lt(lctx.allocator_cache_2m_lock_map(), lock_id)
        && typed_lock_map_2d_ids_lt(lctx.allocator_cache_1g_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
    assert(typed_lock_map_ids_lt(lctx.allocator_global_pool_4k_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.allocator_global_pool_2m_lock_map(), lock_id)
        && typed_lock_map_ids_lt(lctx.allocator_global_pool_1g_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
    assert(typed_lock_map_ids_lt(lctx.allocator_quota_4k_lock_map(), lock_id) && typed_lock_map_ids_lt(lctx.allocator_quota_2m_lock_map(), lock_id)
        && typed_lock_map_ids_lt(lctx.allocator_quota_1g_lock_map(), lock_id)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
    reveal(LocalContext::lock_id_acyclic);
}

/// Closes `inv()` after a 4K allocator quota, cache, or global-pool lock operation: only that sub-lock's state moved.
pub(super) proof fn allocator_4k_lock_op_eof(pre: KernelK, post: KernelK, alloc_ptr: RwLockPageAllocatorPtr)
    requires
        pre.inv(),
        post == (KernelK { allc_4k_mp: post.allc_4k_mp, ..pre }),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.unchanged_except(&pre.allc_4k_mp, alloc_ptr),
        post.allc_4k_mp.spec_index(alloc_ptr).inv(),
        allocator_invariant_fields_unchanged(pre.allc_4k_mp, post.allc_4k_mp),
    ensures
        post.inv(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    assert(allocator_objects_wf(post.allc_4k_mp)) by { reveal(allocator_objects_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(post.memory_management_inv()) by {
        allocator_pages_wf_preserved_for_allocator_fields_except_quota();
        reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_wf);
        global_pool_and_cpu_caches_unchanged_implies_allocator_free_page_ptrs_wf_preserved_forall::<ALLOCATOR_SIZE_4K>();
        lock_op_implies_allocator_4k_free_lists_wf_preserved(pre, post);
    };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_allocator_wf); };
}

/// Closes `inv()` after a 2M allocator quota, cache, or global-pool lock operation: only that sub-lock's state moved.
pub(super) proof fn allocator_2m_lock_op_eof(pre: KernelK, post: KernelK, alloc_ptr: RwLockPageAllocatorPtr)
    requires
        pre.inv(),
        post == (KernelK { allc_2m_mp: post.allc_2m_mp, ..pre }),
        post.allc_2m_mp.perms_wf(),
        post.allc_2m_mp.unchanged_except(&pre.allc_2m_mp, alloc_ptr),
        post.allc_2m_mp.spec_index(alloc_ptr).inv(),
        allocator_invariant_fields_unchanged(pre.allc_2m_mp, post.allc_2m_mp),
    ensures
        post.inv(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    assert(allocator_objects_wf(post.allc_2m_mp)) by { reveal(allocator_objects_wf); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by { allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_free_page_ptrs_wf(post.allc_2m_mp)) by { global_pool_and_cpu_caches_unchanged_implies_allocator_free_page_ptrs_wf_preserved_forall::<ALLOCATOR_SIZE_2M>(); };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { lock_op_implies_allocator_2m_free_lists_wf_preserved(pre, post); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(post.memory_management_inv()) by { reveal(container_allocator_quota_sum_2m_wf); reveal(container_allocator_wf); };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_allocator_wf); };
}

/// Closes `inv()` after a 1G allocator quota lock operation: only the quota lock's state moved.
pub(super) proof fn allocator_1g_lock_op_eof(pre: KernelK, post: KernelK, alloc_ptr: RwLockPageAllocatorPtr)
    requires
        pre.inv(),
        post == (KernelK { allc_1g_mp: post.allc_1g_mp, ..pre }),
        post.allc_1g_mp.perms_wf(),
        post.allc_1g_mp.unchanged_except(&pre.allc_1g_mp, alloc_ptr),
        post.allc_1g_mp.spec_index(alloc_ptr).inv(),
        allocator_invariant_fields_unchanged(pre.allc_1g_mp, post.allc_1g_mp),
    ensures
        post.inv(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    assert(allocator_objects_wf(post.allc_1g_mp)) by { reveal(allocator_objects_wf); };
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by { allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr); };
    assert(allocator_free_page_ptrs_wf(post.allc_1g_mp)) by { global_pool_and_cpu_caches_unchanged_implies_allocator_free_page_ptrs_wf_preserved_forall::<ALLOCATOR_SIZE_1G>(); };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { lock_op_implies_allocator_1g_free_lists_wf_preserved(pre, post); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(allocator_1g_cpu_caches_empty_wf(post.allc_1g_mp)) by { reveal(allocator_1g_cpu_caches_empty_wf); };
    assert(post.memory_management_inv()) by { reveal(container_allocator_quota_sum_1g_wf); reveal(container_allocator_wf); };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_allocator_wf); };
}
} // verus!
