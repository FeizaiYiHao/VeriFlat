use veriflat_kernel_core::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn insert_scheduler_preserves_observer_cell(
    map: &mut SchedulerUnLockedMap, key: RwLockSchedulerPtr, peer_key: RwLockSchedulerPtr, cpu: CpuId,
    Tracked(perm): Tracked<PointsTo<Scheduler>>, Tracked(observer): Tracked<&LocalContext>,
)
    requires
        old(map).perms_wf(),
        index_valid(NUM_CPUS, cpu),
        old(map).typed_shard_lock_map_aligned(observer.scheduler_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.scheduler_lock_map(), (peer_key, cpu), TypedLockMode::Write),
        !old(map).dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        final(map).dom().contains(key),
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).shards.spec_index(cpu) == old(map).spec_index(peer_key).shards.spec_index(cpu),
        final(map).spec_index(peer_key).shards.lock_id_by_index(cpu) == old(map).spec_index(peer_key).shards.lock_id_by_index(cpu),
{
    assert(old(map).dom().contains(peer_key) && peer_key != key) by { reveal(UnLockedMap::typed_shard_lock_map_aligned); };
    map.insert_with_perm(key, Tracked(perm));
}

pub fn remove_scheduler_preserves_observer_cell(
    map: &mut SchedulerUnLockedMap, key: RwLockSchedulerPtr, peer_key: RwLockSchedulerPtr, cpu: CpuId,
    Tracked(actor): Tracked<&LocalContext>, Tracked(observer): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<Scheduler>>)
    requires
        old(map).perms_wf(),
        index_valid(NUM_CPUS, cpu),
        old(map).typed_shard_lock_map_aligned(observer.scheduler_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.scheduler_lock_map(), (peer_key, cpu), TypedLockMode::Write),
        old(map).dom().contains(key),
        actor.thread_id() != observer.thread_id(),
        old(map).spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())),
    ensures
        !final(map).dom().contains(key),
        ret.view().is_init() && ret.view().addr() == key,
        ret.view().value() == old(map).spec_index(key),
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).shards.spec_index(cpu) == old(map).spec_index(peer_key).shards.spec_index(cpu),
        final(map).spec_index(peer_key).shards.lock_id_by_index(cpu) == old(map).spec_index(peer_key).shards.lock_id_by_index(cpu),
{
    assert(old(map).dom().contains(peer_key) && peer_key != key) by { reveal(UnLockedMap::typed_shard_lock_map_aligned); };
    map.remove_with_perm(key, Tracked(actor))
}

pub proof fn foreign_scheduler_cell_write_implies_remove_guard_is_false(
    map: &SchedulerUnLockedMap, key: RwLockSchedulerPtr, cpu: CpuId, actor: &LocalContext, observer: &LocalContext,
)
    requires
        index_valid(NUM_CPUS, cpu),
        actor.thread_id() != observer.thread_id(),
        map.typed_shard_lock_map_aligned(observer.scheduler_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.scheduler_lock_map(), (key, cpu), TypedLockMode::Write),
    ensures
        map.dom().contains(key),
        !map.spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())),
{
    assert(map.dom().contains(key) && !map.spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())))
        by { reveal(UnLockedMap::typed_shard_lock_map_aligned); };
}

pub fn insert_allocator_4k_preserves_observer_cell(
    map: &mut PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, key: RwLockPageAllocatorPtr, peer_key: RwLockPageAllocatorPtr, cpu: CpuId,
    Tracked(perm): Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_4K>>>, Tracked(observer): Tracked<&LocalContext>,
)
    requires
        old(map).perms_wf(),
        index_valid(NUM_CPUS, cpu),
        old(map).typed_cache_lock_map_aligned(observer.allocator_cache_4k_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.allocator_cache_4k_lock_map(), (peer_key, cpu), TypedLockMode::Write),
        !old(map).dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        final(map).dom().contains(key),
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).cpu_caches.spec_index(cpu) == old(map).spec_index(peer_key).cpu_caches.spec_index(cpu),
        final(map).spec_index(peer_key).cpu_caches.lock_id_by_index(cpu) == old(map).spec_index(peer_key).cpu_caches.lock_id_by_index(cpu),
{
    assert(old(map).dom().contains(peer_key) && peer_key != key) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
    map.insert_with_perm(key, Tracked(perm));
}

pub fn remove_allocator_4k_preserves_observer_cell(
    map: &mut PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, key: RwLockPageAllocatorPtr, peer_key: RwLockPageAllocatorPtr, cpu: CpuId,
    Tracked(actor): Tracked<&LocalContext>, Tracked(observer): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<PageAllocator<ALLOCATOR_SIZE_4K>>>)
    requires
        old(map).perms_wf(),
        index_valid(NUM_CPUS, cpu),
        old(map).typed_cache_lock_map_aligned(observer.allocator_cache_4k_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.allocator_cache_4k_lock_map(), (peer_key, cpu), TypedLockMode::Write),
        old(map).dom().contains(key),
        actor.thread_id() != observer.thread_id(),
        old(map).spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())),
    ensures
        !final(map).dom().contains(key),
        ret.view().is_init() && ret.view().addr() == key,
        ret.view().value() == old(map).spec_index(key),
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).cpu_caches.spec_index(cpu) == old(map).spec_index(peer_key).cpu_caches.spec_index(cpu),
        final(map).spec_index(peer_key).cpu_caches.lock_id_by_index(cpu) == old(map).spec_index(peer_key).cpu_caches.lock_id_by_index(cpu),
{
    assert(old(map).dom().contains(peer_key) && peer_key != key) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
    map.remove_with_perm(key, Tracked(actor))
}

pub proof fn foreign_allocator_4k_cell_write_implies_remove_guard_is_false(
    map: &PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, key: RwLockPageAllocatorPtr, cpu: CpuId, actor: &LocalContext, observer: &LocalContext,
)
    requires
        index_valid(NUM_CPUS, cpu),
        actor.thread_id() != observer.thread_id(),
        map.typed_cache_lock_map_aligned(observer.allocator_cache_4k_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.allocator_cache_4k_lock_map(), (key, cpu), TypedLockMode::Write),
    ensures
        map.dom().contains(key),
        !map.spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())),
{
    assert(map.dom().contains(key) && !map.spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())))
        by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
}

pub fn insert_offline_flags_preserves_observer_cell(
    map: &mut CpuOfflineFlagsUnLockedMap, key: RwLockCpuOfflineFlagsPtr, peer_key: RwLockCpuOfflineFlagsPtr, cpu: CpuId,
    Tracked(perm): Tracked<PointsTo<CpuOfflineFlags>>, Tracked(observer): Tracked<&LocalContext>,
)
    requires
        old(map).perms_wf(),
        index_valid(NUM_CPUS, cpu),
        old(map).typed_flag_lock_map_aligned(observer.cpu_offline_flag_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.cpu_offline_flag_lock_map(), (peer_key, cpu), TypedLockMode::Write),
        !old(map).dom().contains(key),
        perm.is_init(),
        perm.addr() == key,
        perm.value().nested_locks_free_or_write_held_by(None),
    ensures
        final(map).dom().contains(key),
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).flags.spec_index(cpu) == old(map).spec_index(peer_key).flags.spec_index(cpu),
        final(map).spec_index(peer_key).flags.lock_id_by_index(cpu) == old(map).spec_index(peer_key).flags.lock_id_by_index(cpu),
{
    assert(old(map).dom().contains(peer_key) && peer_key != key) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
    map.insert_with_perm(key, Tracked(perm));
}

pub fn remove_offline_flags_preserves_observer_cell(
    map: &mut CpuOfflineFlagsUnLockedMap, key: RwLockCpuOfflineFlagsPtr, peer_key: RwLockCpuOfflineFlagsPtr, cpu: CpuId,
    Tracked(actor): Tracked<&LocalContext>, Tracked(observer): Tracked<&LocalContext>,
) -> (ret: Tracked<PointsTo<CpuOfflineFlags>>)
    requires
        old(map).perms_wf(),
        index_valid(NUM_CPUS, cpu),
        old(map).typed_flag_lock_map_aligned(observer.cpu_offline_flag_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.cpu_offline_flag_lock_map(), (peer_key, cpu), TypedLockMode::Write),
        old(map).dom().contains(key),
        actor.thread_id() != observer.thread_id(),
        old(map).spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())),
    ensures
        !final(map).dom().contains(key),
        ret.view().is_init() && ret.view().addr() == key,
        ret.view().value() == old(map).spec_index(key),
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).flags.spec_index(cpu) == old(map).spec_index(peer_key).flags.spec_index(cpu),
        final(map).spec_index(peer_key).flags.lock_id_by_index(cpu) == old(map).spec_index(peer_key).flags.lock_id_by_index(cpu),
{
    assert(old(map).dom().contains(peer_key) && peer_key != key) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
    map.remove_with_perm(key, Tracked(actor))
}

pub proof fn foreign_offline_flags_cell_write_implies_remove_guard_is_false(
    map: &CpuOfflineFlagsUnLockedMap, key: RwLockCpuOfflineFlagsPtr, cpu: CpuId, actor: &LocalContext, observer: &LocalContext,
)
    requires
        index_valid(NUM_CPUS, cpu),
        actor.thread_id() != observer.thread_id(),
        map.typed_flag_lock_map_aligned(observer.cpu_offline_flag_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.cpu_offline_flag_lock_map(), (key, cpu), TypedLockMode::Write),
    ensures
        map.dom().contains(key),
        !map.spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())),
{
    assert(map.dom().contains(key) && !map.spec_index(key).nested_locks_free_or_write_held_by(Some(actor.thread_id())))
        by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
}

}
