use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;
use crate::*;
use super::super::syscall_kill_process::syscall_kill_process_spec::*;
use super::syscall_kill_container_retire_commit::kill_container_retire_commit;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::{kill_container_progress, kill_container_table_count, kill_container_page_move_count, kill_container_own_count, kill_container_other_count, kill_container_ctn_retire_count};
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_spec::*;

verus! {
/// In a released view, retire the scheduler `sched_ptr`, whose run queues are empty and whose every shard the caller
/// write-holds through `shard_perms`: it leaves its map and its shard locks leave `lctx`.
pub(crate) fn kill_container_retire_scheduler_object(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, sched_ptr: RwLockSchedulerPtr, Tracked(shard_perms): Tracked<Map<CpuId, LockPerm>>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        forall|i: CpuId| #![trigger shard_perms.dom().contains(i)] #![trigger old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(i)] index_valid(NUM_CPUS, i) ==> {
            &&& shard_perms.dom().contains(i)
            &&& shard_perms[i].state() is WriteLock
            &&& shard_perms[i].thread_id() == old(lctx).thread_id()
            &&& old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(i).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: shard_perms[i].token() })
            &&& old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(i).view().view().queue.view().len() == 0
            &&& typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, i), TypedLockMode::Write)
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map().remove_keys(old(lctx).scheduler_lock_map().dom().filter(|k: (RwLockSchedulerPtr, CpuId)| k.0 == sched_ptr)),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { sched_mp: final(krnl).sched_mp, ..*old(krnl) }),
        final(krnl).sched_mp.perms_wf(),
        final(krnl).sched_mp.dom() =~= old(krnl).sched_mp.dom().remove(sched_ptr),
        forall|s: RwLockSchedulerPtr| #![trigger final(krnl).sched_mp.spec_index(s)] final(krnl).sched_mp.dom().contains(s) ==> final(krnl).sched_mp.spec_index(s) == old(krnl).sched_mp.spec_index(s),
        ret.view().is_init(),
        ret.view().addr() == sched_ptr,
{
    proof { reveal(UnLockedMap::typed_shard_lock_map_aligned); }
    let Tracked(scheduler_perm) = krnl.sched_mp.remove_with_perm(sched_ptr, Tracked(&*lctx));
    let ret = retype_scheduler_to_4k_page_perm(sched_ptr, Tracked(scheduler_perm), Tracked(shard_perms), Tracked(&mut *lctx));
    ret
}

/// In a released view, retire the marked cpu set `cpu_set_ptr`, write-held through `lock_perm`: it leaves its map and
/// its lock leaves `lctx`.
pub(crate) fn kill_container_retire_cpu_set_object(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_set_ptr: RwLockCpuSetPtr, Tracked(lock_perm): Tracked<LockPerm>) -> (ret: Tracked<PagePerm4k>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.dom().contains(cpu_set_ptr),
        old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).is_init(),
        old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Write),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        lock_perm.token() == old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::CpuSet(cpu_set_ptr)),
        *final(krnl) == (KernelK { cpu_set_mp: final(krnl).cpu_set_mp, ..*old(krnl) }),
        final(krnl).cpu_set_mp.perms_wf(),
        final(krnl).cpu_set_mp.dom() =~= old(krnl).cpu_set_mp.dom().remove(cpu_set_ptr),
        forall|s: RwLockCpuSetPtr| #![trigger final(krnl).cpu_set_mp.spec_index(s)] final(krnl).cpu_set_mp.dom().contains(s) ==> final(krnl).cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
        forall|s: RwLockCpuSetPtr| #![trigger final(krnl).cpu_set_mp.lock_id_by_key(s)] final(krnl).cpu_set_mp.dom().contains(s) ==> final(krnl).cpu_set_mp.lock_id_by_key(s) == old(krnl).cpu_set_mp.lock_id_by_key(s),
        ret.view().is_init(),
        ret.view().addr() == cpu_set_ptr,
{
    proof { krnl.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), cpu_set_ptr); }
    let Tracked(cpu_set_perm) = krnl.cpu_set_mp.remove_with_perm(cpu_set_ptr, Tracked(&*lctx));
    let ret = retype_cpu_set_rwlock_to_4k_page_perm(cpu_set_ptr, Tracked(cpu_set_perm), Tracked(lock_perm), Tracked(&mut *lctx));
    proof { assert(typed_lock_maps_aligned(krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); }; }
    ret
}

/// In a released view, remove the write-held PCID allocator and every write-held counter cell before reclaiming their shared 2M page.
pub(crate) fn kill_container_retire_pcid_allocator_object(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, allc_ptr: RwLockPcidAllocatorPtr, Tracked(lock_perm): Tracked<LockPerm>,
    Tracked(counter_perms): Tracked<Map<Pcid, LockPerm>>,
) -> (ret: Tracked<PagePerm2m>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        page_ptr_2m_valid(allc_ptr),
        old(krnl).pcid_allc_mp.perms_wf(),
        old(krnl).pcid_allc_mp.dom().contains(allc_ptr),
        old(krnl).pcid_allc_mp.spec_index(allc_ptr).is_init(),
        typed_lock_map_contains_mode(old(lctx).pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
        pcid_counters_objects_wf(old(krnl).pcid_counters_mp),
        old(krnl).pcid_counters_mp.dom().contains(pcid_counters_ptr(allc_ptr)),
        old(krnl).pcid_counters_mp.spec_index(pcid_counters_ptr(allc_ptr)).backing_allocator() == allc_ptr,
        counter_perms.dom() == Set::range(0usize, PCID_MAX),
        forall|i: Pcid| #![trigger counter_perms.dom().contains(i)] #![trigger counter_perms[i]]
            #![trigger old(krnl).pcid_counters_mp.spec_index(pcid_counters_ptr(allc_ptr)).cells.spec_index(i)] pcid_valid(i) ==> {
            let pcid_counters_table_ptr = pcid_counters_ptr(allc_ptr);
            &&& counter_perms.dom().contains(i)
            &&& counter_perms[i].state() is WriteLock && counter_perms[i].thread_id() == old(lctx).thread_id()
            &&& old(krnl).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(i).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: counter_perms[i].token() })
            &&& typed_lock_map_contains_mode(old(lctx).pcid_counter_lock_map(), (pcid_counters_table_ptr, i), TypedLockMode::Write)
        },
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        lock_perm.token() == old(krnl).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map().remove(allc_ptr),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map().remove_keys(
            old(lctx).pcid_counter_lock_map().dom().filter(|k: (RwLockPcidCountersPtr, Pcid)| k.0 == pcid_counters_ptr(allc_ptr))),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { pcid_allc_mp: final(krnl).pcid_allc_mp, pcid_counters_mp: final(krnl).pcid_counters_mp, ..*old(krnl) }),
        final(krnl).pcid_allc_mp.perms_wf(),
        final(krnl).pcid_allc_mp.dom() =~= old(krnl).pcid_allc_mp.dom().remove(allc_ptr),
        forall|a: RwLockPcidAllocatorPtr| #![trigger final(krnl).pcid_allc_mp.spec_index(a)]
            final(krnl).pcid_allc_mp.dom().contains(a) ==> final(krnl).pcid_allc_mp.spec_index(a) == old(krnl).pcid_allc_mp.spec_index(a),
        pcid_counters_objects_wf(final(krnl).pcid_counters_mp),
        final(krnl).pcid_counters_mp.dom() == old(krnl).pcid_counters_mp.dom().remove(pcid_counters_ptr(allc_ptr)),
        forall|a: RwLockPcidCountersPtr| #![trigger final(krnl).pcid_counters_mp.spec_index(a)]
            final(krnl).pcid_counters_mp.dom().contains(a) ==> final(krnl).pcid_counters_mp.spec_index(a) == old(krnl).pcid_counters_mp.spec_index(a),
        ret.view().is_init(),
        ret.view().addr() == allc_ptr,
{
    proof { krnl.pcid_allc_mp.typed_lock_map_aligned_write_at(lctx.pcid_allocator_lock_map(), lctx.thread_id(), allc_ptr); }
    let Tracked(allocator_perm) = krnl.pcid_allc_mp.remove_with_perm(allc_ptr, Tracked(&*lctx));
    let pcid_counters_table_ptr = pcid_counters_ptr_exec(allc_ptr);
    let Tracked(counter_table) = krnl.pcid_counters_mp.remove_with_perm(pcid_counters_table_ptr, Tracked(&*lctx));
    let ret = retype_pcid_allocator_rwlock_to_2m_page_perm(allc_ptr, Tracked(allocator_perm), Tracked(counter_table), Tracked(lock_perm),
        Tracked(counter_perms), Tracked(&mut *lctx));
    proof { assert(typed_lock_maps_aligned(krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); }; }
    ret
}

/// In a released view, retire the 4K allocator `allc_ptr`, whose caches and global pool are empty and whose every
/// cache shard, pool, and quota the caller write-holds: it leaves its map and its locks leave `lctx`.
pub(crate) fn kill_container_retire_allocator_4k_object(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, allc_ptr: RwLockPageAllocatorPtr, Tracked(cache_perms): Tracked<Map<CpuId, LockPerm>>,
    Tracked(pool_perm): Tracked<LockPerm>, Tracked(quota_perm): Tracked<LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        forall|i: CpuId| #![trigger cache_perms.dom().contains(i)] #![trigger old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i) ==> {
            &&& cache_perms.dom().contains(i)
            &&& cache_perms[i].state() is WriteLock
            &&& cache_perms[i].thread_id() == old(lctx).thread_id()
            &&& old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(i).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cache_perms[i].token() })
            &&& old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, i), TypedLockMode::Write)
        },
        old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.view().view().len() == 0,
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_4k_lock_map(), allc_ptr, TypedLockMode::Write),
        pool_perm.state() is WriteLock,
        pool_perm.thread_id() == old(lctx).thread_id(),
        pool_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write),
        quota_perm.state() is WriteLock,
        quota_perm.thread_id() == old(lctx).thread_id(),
        quota_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(lctx).allocator_4k_lock_maps() == (AllocatorLockMaps { quota: old(lctx).allocator_quota_4k_lock_map().remove(allc_ptr),
            cache: old(lctx).allocator_cache_4k_lock_map().remove_keys(old(lctx).allocator_cache_4k_lock_map().dom().filter(|k: (RwLockPageAllocatorPtr, CpuId)| k.0 == allc_ptr)),
            global_pool: old(lctx).allocator_global_pool_4k_lock_map().remove(allc_ptr) }),
        *final(krnl) == (KernelK { allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).allc_4k_mp.perms_wf(),
        final(krnl).allc_4k_mp.dom() =~= old(krnl).allc_4k_mp.dom().remove(allc_ptr),
        forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(a)]
            final(krnl).allc_4k_mp.dom().contains(a) ==> final(krnl).allc_4k_mp.spec_index(a) == old(krnl).allc_4k_mp.spec_index(a),
        ret.view().is_init(),
        ret.view().addr() == allc_ptr,
{
    proof { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); }
    let Tracked(allocator_perm) = krnl.allc_4k_mp.remove_with_perm(allc_ptr, Tracked(&*lctx));
    let ret = retype_allocator_to_4k_page_perm::<ALLOCATOR_SIZE_4K>(PageSize::SZ4k, allc_ptr, Tracked(allocator_perm), Tracked(cache_perms), Tracked(pool_perm), Tracked(quota_perm),
        Tracked(&mut *lctx));
    ret
}

/// In a released view, retire the 2M allocator `allc_ptr`, whose caches and global pool are empty and whose every
/// cache shard, pool, and quota the caller write-holds: it leaves its map and its locks leave `lctx`.
pub(crate) fn kill_container_retire_allocator_2m_object(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, allc_ptr: RwLockPageAllocatorPtr, Tracked(cache_perms): Tracked<Map<CpuId, LockPerm>>,
    Tracked(pool_perm): Tracked<LockPerm>, Tracked(quota_perm): Tracked<LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(allc_ptr),
        forall|i: CpuId| #![trigger cache_perms.dom().contains(i)] #![trigger old(krnl).allc_2m_mp.spec_index(allc_ptr).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i) ==> {
            &&& cache_perms.dom().contains(i)
            &&& cache_perms[i].state() is WriteLock
            &&& cache_perms[i].thread_id() == old(lctx).thread_id()
            &&& old(krnl).allc_2m_mp.spec_index(allc_ptr).cpu_caches.spec_index(i).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cache_perms[i].token() })
            &&& old(krnl).allc_2m_mp.spec_index(allc_ptr).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_2m_lock_map(), (allc_ptr, i), TypedLockMode::Write)
        },
        old(krnl).allc_2m_mp.spec_index(allc_ptr).global_pool.view().view().len() == 0,
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_2m_lock_map(), allc_ptr, TypedLockMode::Write),
        pool_perm.state() is WriteLock,
        pool_perm.thread_id() == old(lctx).thread_id(),
        pool_perm.token() == old(krnl).allc_2m_mp.spec_index(allc_ptr).global_pool.locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).allocator_quota_2m_lock_map(), allc_ptr, TypedLockMode::Write),
        quota_perm.state() is WriteLock,
        quota_perm.thread_id() == old(lctx).thread_id(),
        quota_perm.token() == old(krnl).allc_2m_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == (AllocatorLockMaps { quota: old(lctx).allocator_quota_2m_lock_map().remove(allc_ptr),
            cache: old(lctx).allocator_cache_2m_lock_map().remove_keys(old(lctx).allocator_cache_2m_lock_map().dom().filter(|k: (RwLockPageAllocatorPtr, CpuId)| k.0 == allc_ptr)),
            global_pool: old(lctx).allocator_global_pool_2m_lock_map().remove(allc_ptr) }),
        *final(krnl) == (KernelK { allc_2m_mp: final(krnl).allc_2m_mp, ..*old(krnl) }),
        final(krnl).allc_2m_mp.perms_wf(),
        final(krnl).allc_2m_mp.dom() =~= old(krnl).allc_2m_mp.dom().remove(allc_ptr),
        forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_2m_mp.spec_index(a)]
            final(krnl).allc_2m_mp.dom().contains(a) ==> final(krnl).allc_2m_mp.spec_index(a) == old(krnl).allc_2m_mp.spec_index(a),
        ret.view().is_init(),
        ret.view().addr() == allc_ptr,
{
    proof { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); }
    let Tracked(allocator_perm) = krnl.allc_2m_mp.remove_with_perm(allc_ptr, Tracked(&*lctx));
    let ret = retype_allocator_to_4k_page_perm::<ALLOCATOR_SIZE_2M>(PageSize::SZ2m, allc_ptr, Tracked(allocator_perm), Tracked(cache_perms), Tracked(pool_perm), Tracked(quota_perm),
        Tracked(&mut *lctx));
    ret
}

/// In a released view, retire the 1G allocator `allc_ptr`, whose caches and global pool are empty and whose every
/// cache shard, pool, and quota the caller write-holds: it leaves its map and its locks leave `lctx`.
pub(crate) fn kill_container_retire_allocator_1g_object(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, allc_ptr: RwLockPageAllocatorPtr, Tracked(cache_perms): Tracked<Map<CpuId, LockPerm>>,
    Tracked(pool_perm): Tracked<LockPerm>, Tracked(quota_perm): Tracked<LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(allc_ptr),
        forall|i: CpuId| #![trigger cache_perms.dom().contains(i)] #![trigger old(krnl).allc_1g_mp.spec_index(allc_ptr).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i) ==> {
            &&& cache_perms.dom().contains(i)
            &&& cache_perms[i].state() is WriteLock
            &&& cache_perms[i].thread_id() == old(lctx).thread_id()
            &&& old(krnl).allc_1g_mp.spec_index(allc_ptr).cpu_caches.spec_index(i).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cache_perms[i].token() })
            &&& old(krnl).allc_1g_mp.spec_index(allc_ptr).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_1g_lock_map(), (allc_ptr, i), TypedLockMode::Write)
        },
        old(krnl).allc_1g_mp.spec_index(allc_ptr).global_pool.view().view().len() == 0,
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_1g_lock_map(), allc_ptr, TypedLockMode::Write),
        pool_perm.state() is WriteLock,
        pool_perm.thread_id() == old(lctx).thread_id(),
        pool_perm.token() == old(krnl).allc_1g_mp.spec_index(allc_ptr).global_pool.locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).allocator_quota_1g_lock_map(), allc_ptr, TypedLockMode::Write),
        quota_perm.state() is WriteLock,
        quota_perm.thread_id() == old(lctx).thread_id(),
        quota_perm.token() == old(krnl).allc_1g_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == (AllocatorLockMaps { quota: old(lctx).allocator_quota_1g_lock_map().remove(allc_ptr),
            cache: old(lctx).allocator_cache_1g_lock_map().remove_keys(old(lctx).allocator_cache_1g_lock_map().dom().filter(|k: (RwLockPageAllocatorPtr, CpuId)| k.0 == allc_ptr)),
            global_pool: old(lctx).allocator_global_pool_1g_lock_map().remove(allc_ptr) }),
        *final(krnl) == (KernelK { allc_1g_mp: final(krnl).allc_1g_mp, ..*old(krnl) }),
        final(krnl).allc_1g_mp.perms_wf(),
        final(krnl).allc_1g_mp.dom() =~= old(krnl).allc_1g_mp.dom().remove(allc_ptr),
        forall|a: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_1g_mp.spec_index(a)]
            final(krnl).allc_1g_mp.dom().contains(a) ==> final(krnl).allc_1g_mp.spec_index(a) == old(krnl).allc_1g_mp.spec_index(a),
        ret.view().is_init(),
        ret.view().addr() == allc_ptr,
{
    proof { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); }
    let Tracked(allocator_perm) = krnl.allc_1g_mp.remove_with_perm(allc_ptr, Tracked(&*lctx));
    let ret = retype_allocator_to_4k_page_perm::<ALLOCATOR_SIZE_1G>(PageSize::SZ1g, allc_ptr, Tracked(allocator_perm), Tracked(cache_perms), Tracked(pool_perm), Tracked(quota_perm),
        Tracked(&mut *lctx));
    ret
}

/// In a released view, retire the marked childless container `ctn_ptr` with its offline request table, whose
/// parent list node `parent_node_perm` its parent returned and whose lock and every request cell the caller write-holds:
/// both leave their maps and their locks leave `lctx`.
pub(crate) fn kill_container_retire_container_object(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, ctn_ptr: RwLockContainerPtr, Tracked(parent_node_perm): Tracked<PointsTo<Node<RwLockContainerPtr>>>,
    Tracked(lock_perm): Tracked<LockPerm>, Tracked(flag_perms): Tracked<Map<CpuId, LockPerm>>,
) -> (ret: Tracked<PagePerm2m>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        ctn_ptr + 4096 <= usize::MAX,
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        parent_node_perm.is_init(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view().parent_linkedlist_node.addr() == container_parent_node_addr(ctn_ptr),
        parent_node_perm.addr() == old(krnl).ctn_mp.spec_index(ctn_ptr).view().parent_linkedlist_node.addr(),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        lock_perm.token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).cpu_offline_mp.perms_wf(),
        old(krnl).cpu_offline_mp.dom().contains(cpu_offline_flags_ptr(ctn_ptr)),
        forall|i: CpuId|
            #![trigger flag_perms.dom().contains(i)]
            #![trigger flag_perms[i]]
            #![trigger typed_lock_map_contains_mode(old(lctx).cpu_offline_flag_lock_map(), (cpu_offline_flags_ptr(ctn_ptr), i), TypedLockMode::Write)]
            #![trigger old(krnl).cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr)).flags.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> {
            &&& flag_perms.dom().contains(i)
            &&& flag_perms[i].state() is WriteLock
            &&& flag_perms[i].thread_id() == old(lctx).thread_id()
            &&& flag_perms[i].token() == old(krnl).cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr)).flags.spec_index(i).view().locking_thread()->Write_lock_id
            &&& typed_lock_map_contains_mode(old(lctx).cpu_offline_flag_lock_map(), (cpu_offline_flags_ptr(ctn_ptr), i), TypedLockMode::Write)
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map().remove_keys(old(lctx).cpu_offline_flag_lock_map().dom().filter(
            |k: (RwLockCpuOfflineFlagsPtr, CpuId)| k.0 == cpu_offline_flags_ptr(ctn_ptr))),
        final(lctx).container_lock_map() == old(lctx).container_lock_map().remove(ctn_ptr),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { ctn_mp: final(krnl).ctn_mp, cpu_offline_mp: final(krnl).cpu_offline_mp, ..*old(krnl) }),
        final(krnl).ctn_mp.perms_wf(),
        final(krnl).ctn_mp.dom() =~= old(krnl).ctn_mp.dom().remove(ctn_ptr),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] final(krnl).ctn_mp.dom().contains(c) ==> final(krnl).ctn_mp.spec_index(c) == old(krnl).ctn_mp.spec_index(c),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.lock_id_by_key(c)] final(krnl).ctn_mp.dom().contains(c) ==> final(krnl).ctn_mp.lock_id_by_key(c) == old(krnl).ctn_mp.lock_id_by_key(c),
        final(krnl).cpu_offline_mp.perms_wf(),
        final(krnl).cpu_offline_mp.dom() =~= old(krnl).cpu_offline_mp.dom().remove(cpu_offline_flags_ptr(ctn_ptr)),
        forall|f: RwLockCpuOfflineFlagsPtr| #![trigger final(krnl).cpu_offline_mp.spec_index(f)]
            final(krnl).cpu_offline_mp.dom().contains(f) ==> final(krnl).cpu_offline_mp.spec_index(f) == old(krnl).cpu_offline_mp.spec_index(f),
        ret.view().is_init(),
        ret.view().addr() == ctn_ptr,
{
    proof { krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr); reveal(UnLockedMap::typed_flag_lock_map_aligned); }
    let Tracked(container_perm) = krnl.ctn_mp.remove_with_perm(ctn_ptr, Tracked(&*lctx));
    let Tracked(flags_perm) = krnl.cpu_offline_mp.remove_with_perm(ctn_ptr + 4096, Tracked(&*lctx));
    let ret = retype_container_rwlock_to_2m_page_perm(ctn_ptr, Tracked(container_perm), Tracked(flags_perm), Tracked(parent_node_perm), Tracked(lock_perm), Tracked(flag_perms),
        Tracked(&mut *lctx));
    proof { assert(typed_lock_maps_aligned(krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); }; }
    ret
}
} // verus!

verus! {
/// With every lock `kill_container_retire_held_locks` names write-held for the marked childless container
/// `ctn_ptr`, a child of the write-held `parent_ptr`, retire it into the killer's container `owner_ptr`, release
/// those locks and its marked cpu set `cpu_set_ptr`, and record the step that walks the parent again.
pub(crate) fn kill_container_retire_commit_and_record(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, cpu_set_ptr: RwLockCpuSetPtr,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(container_perm): Tracked<LockPerm>, Tracked(parent_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>,
    Tracked(cpu_set_perm): Tracked<LockPerm>, Tracked(flag_perms): Tracked<Map<CpuId, LockPerm>>, Tracked(pcid_perm): Tracked<LockPerm>, Tracked(counter_perms): Tracked<Map<Pcid, LockPerm>>,
    Tracked(shard_perms): Tracked<Map<CpuId, LockPerm>>, Tracked(caches_4k): Tracked<Map<CpuId, LockPerm>>, Tracked(caches_2m): Tracked<Map<CpuId, LockPerm>>,
    Tracked(caches_1g): Tracked<Map<CpuId, LockPerm>>, Tracked(pools_4k): Tracked<Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(pools_2m): Tracked<Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(pool_1g): Tracked<LockPerm>, Tracked(quotas_4k): Tracked<Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_2m): Tracked<Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(quota_1g): Tracked<LockPerm>, Tracked(page_perms): Tracked<Map<PageIndex, LockPerm>>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        ({
            let snap = old(steps).snapshot_k();
            let pcid_ptr = old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr;
            let mid = KernelK { pcid_allc_mp: snap.pcid_allc_mp, ..*old(krnl) };
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&snap, &mid)
            &&& kernel_endpoint_nonlock_fields_unchanged(snap.edp_mp, mid.edp_mp)
            &&& mid.irt.view().owners() == snap.irt.view().owners() && mid.irt.view().iommu_roots() == snap.irt.view().iommu_roots()
            &&& mid.cpu_tlb.view() == snap.cpu_tlb.view() && mid.iommu_tlb.view() == snap.iommu_tlb.view() && mid.cpu_op.view().view() == snap.cpu_op.view().view()
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &mid)
            &&& forall|p: RwLockContainerPtr| #![trigger mid.ctn_mp.spec_index(p)] mid.ctn_mp.dom().contains(p) && snap.ctn_mp.dom().contains(p) ==> {
                &&& mid.ctn_mp.spec_index(p).lock_state_u() == snap.ctn_mp.spec_index(p).lock_state_u()
                &&& mid.ctn_mp.spec_index(p).write_owner_u() == snap.ctn_mp.spec_index(p).write_owner_u()
            }
            &&& forall|p: RwLockProcessPtr| #![trigger mid.prc_mp.spec_index(p)]
                mid.prc_mp.dom().contains(p) && snap.prc_mp.dom().contains(p) ==> mid.prc_mp.spec_index(p).lock_state_u() == snap.prc_mp.spec_index(p).lock_state_u()
            &&& forall|p: RwLockPageTableRoot| #![trigger mid.pt_mp.spec_index(p)] mid.pt_mp.dom().contains(p) && snap.pt_mp.dom().contains(p) ==> {
                &&& mid.pt_mp.spec_index(p).lock_state_u() == snap.pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), p).lower.pt_window_locks
            }
            &&& forall|p: RwLockPageTableRoot| #![trigger mid.it_mp.spec_index(p)]
                mid.it_mp.dom().contains(p) && snap.it_mp.dom().contains(p) ==> mid.it_mp.spec_index(p).lock_state_u() == snap.it_mp.spec_index(p).lock_state_u()
            &&& forall|p: RwLockThreadPtr| #![trigger mid.thrd_mp.spec_index(p)]
                mid.thrd_mp.dom().contains(p) && snap.thrd_mp.dom().contains(p) ==> mid.thrd_mp.spec_index(p).lock_state_u() == snap.thrd_mp.spec_index(p).lock_state_u()
            &&& forall|p: RwLockEndpointPtr| #![trigger mid.edp_mp.spec_index(p)]
                mid.edp_mp.dom().contains(p) && snap.edp_mp.dom().contains(p) ==> mid.edp_mp.spec_index(p).lock_state_u() == snap.edp_mp.spec_index(p).lock_state_u()
            &&& forall|i: CpuId| #![trigger mid.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> mid.cpu_arr.spec_index(i).value.lock_state_u() == snap.cpu_arr.spec_index(i).value.lock_state_u()
            &&& old(krnl).pcid_allc_mp.unchanged_except(&snap.pcid_allc_mp, pcid_ptr)
            &&& old(krnl).pcid_allc_mp.spec_index(pcid_ptr).view() == snap.pcid_allc_mp.spec_index(pcid_ptr).view()
            &&& snap.pcid_allc_mp.spec_index(pcid_ptr).locking_thread() is None
            &&& snap.thrd_mp.dom().contains(thrd_ptr)
            &&& snap.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
        }),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        kill_container_retire_held_locks(*old(krnl), *old(lctx), ctn_ptr, owner_ptr, cpu_set_perm, flag_perms, pcid_perm, counter_perms, shard_perms, caches_4k, caches_2m, caches_1g, pools_4k,
            pools_2m, pool_1g, quotas_4k, quotas_2m, quota_1g, page_perms),
        ({
            let target = old(krnl).ctn_mp.spec_index(ctn_ptr);
            let ro = target.view_rodata().view();
            &&& owner_ptr != ctn_ptr
            &&& target.being_killed()
            &&& target.view().retire_ready.view()
            &&& ro.parent == Some(parent_ptr)
            &&& ro.cpu_set == cpu_set_ptr
            &&& target.view().uppertree_seq.view().contains(owner_ptr)
            &&& target.view().children.view().len() == 0
            &&& target.view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty()
            &&& old(krnl).ctn_mp.spec_index(owner_ptr).view_rodata().view().depth < ro.depth
            &&& old(krnl).cpu_set_mp.spec_index(ro.cpu_set).being_killed()
            &&& old(krnl).cpu_set_mp.spec_index(ro.cpu_set).view().owned_cpus.view().is_empty()
            &&& forall|i: CpuId| #![trigger old(krnl).sched_mp.spec_index(ro.sched_ptr).shards.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> old(krnl).sched_mp.spec_index(ro.sched_ptr).shards.spec_index(i).view().view().queue.view().len() == 0
        }),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        container_perm.state() is WriteLock && container_perm.thread_id() == old(lctx).thread_id(),
        container_perm.token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(parent_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ptr, TypedLockMode::Write),
        parent_perm.state() is WriteLock && parent_perm.thread_id() == old(lctx).thread_id(),
        parent_perm.token() == old(krnl).ctn_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), owner_ptr, TypedLockMode::Write),
        owner_perm.state() is WriteLock && owner_perm.thread_id() == old(lctx).thread_id(),
        owner_perm.token() == old(krnl).ctn_mp.spec_index(owner_ptr).locking_thread()->Write_lock_id,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c)
            ==> old(krnl).ctn_mp.dom().contains(c) && (c != owner_ptr ==> old(krnl).ctn_mp.spec_index(c).being_killed()),
        old(lctx).cpu_id() == cpu_id && index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id] && typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        ({
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            &&& cpu.state is Running
            &&& cpu.current_prc == Some(prc_ptr)
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& cpu.owning_ctn == owner_ptr
        }),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).prc_mp.dom().contains(prc_ptr) && old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(lctx).process_lock_map().dom() =~= set![prc_ptr] && typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr] && typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.state() is WriteLock && thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Retire),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(lctx).cpu_set_lock_map().dom() =~= set![cpu_set_ptr],
        old(lctx).endpoint_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty() && old(lctx).pagetable_window_lock_map().dom().is_empty() && old(lctx).iommu_table_lock_map().dom().is_empty(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) <= kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_ctn_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1 <= kill_container_ctn_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        killer_held_context(*final(krnl), *final(lctx), prc_ptr, thrd_ptr, final(lctx).container_lock_map().dom()),
        final(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        final(lctx).process_lock_map().dom() =~= set![prc_ptr],
        final(lctx).container_lock_map() == old(lctx).container_lock_map().remove(ctn_ptr),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(parent_ptr, ContainerKillStage::Walk),
        !final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && c != ctn_ptr ==> {
            let old_c = old(krnl).ctn_mp.spec_index(c);
            let new_c = final(krnl).ctn_mp.spec_index(c);
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& new_c.locking_thread() == old_c.locking_thread()
            &&& new_c.killer_info() == old_c.killer_info()
            &&& new_c.view_rodata() == old_c.view_rodata()
            &&& new_c.view().uppertree_seq == old_c.view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> new_c.view().root_prc_removed.view() == old_c.view().root_prc_removed.view()
            &&& new_c.view().retire_ready.view() == old_c.view().retire_ready.view()
            &&& c == parent_ptr ==> new_c.view().children.view() == old_c.view().children.view().remove_value(ctn_ptr)
            &&& c != parent_ptr ==> new_c.view().children.view() == old_c.view().children.view()
        },
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) && c != ctn_ptr
            ==> final(krnl).ctn_mp.dom().contains(c) && final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
{
    let ghost base = *krnl;
    let ghost base_lctx = *lctx;
    let ghost base_steps = steps.view();
    let ghost snap = steps.snapshot_k();
    kill_container_retire_commit(krnl, Tracked(&mut *lctx), ctn_ptr, parent_ptr, owner_ptr, Tracked(container_perm), Tracked(parent_perm), Tracked(owner_perm),
        Tracked(cpu_set_perm), Tracked(flag_perms), Tracked(pcid_perm), Tracked(counter_perms), Tracked(shard_perms), Tracked(caches_4k), Tracked(caches_2m), Tracked(caches_1g), Tracked(pools_4k),
        Tracked(pools_2m), Tracked(pool_1g), Tracked(quotas_4k), Tracked(quotas_2m), Tracked(quota_1g), Tracked(page_perms));
    let ghost retired_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_container_progress(parent_ptr, ContainerKillStage::Walk)), Tracked(&*lctx), Tracked(thread_perm));
    proof {
        let post_u = kernel_k_to_kernel_u(*krnl);
        let mid = KernelK { pcid_allc_mp: snap.pcid_allc_mp, ..base };
        base.pcid_allc_mp.typed_lock_map_aligned_write_at(base_lctx.pcid_allocator_lock_map(), base_lctx.thread_id(), base.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr);
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&snap, &mid); kernel_pcid_allocator_lock_mode_changed_implies_u_eq(&mid, &base, ctn_ptr);
        let owner_ro = base.ctn_mp.spec_index(owner_ptr).view_rodata().view();
        kill_container_retire_pre_from_k(&base, &base_lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr);
        kernel_container_retired_implies_u_step(&base, &retired_k, ctn_ptr, parent_ptr, owner_ptr);
        kernel_thread_syscall_progress_changed_implies_u_step(&retired_k, &*krnl, thrd_ptr);
        kill_container_retire_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(retired_k), post_u, cpu_id, thrd_ptr, ctn_ptr, parent_ptr, owner_ptr,
            retired_k.allc_4k_mp.spec_index(owner_ro.allc_ptr_4k).quota.view().view(), retired_k.allc_2m_mp.spec_index(owner_ro.allc_ptr_2m).quota.view().view());
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        kill_container_trace_push(&*steps, base_steps, start, pre, kernel_k_to_kernel_u(snap), post_u, cpu_id, ctx);
    }
}
} // verus!
