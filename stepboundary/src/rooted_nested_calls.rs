//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn allc_2m_mp_push_cache_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, node_addr: usize, node_perm: Tracked<PointsTo<Node<PagePtr>>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_cache_2m_lock_map(), (alloc_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        node_perm.view().is_init(),
        !old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().contains(node_perm.view().value().view()),
        node_perm.view().addr() == node_addr,
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).total_free_pages.view() < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_2m_mp.push_cache_page_typed(alloc_ptr, cpu_id, node_addr, node_perm, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()), Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_2m_mp_pop_global_pool_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id()),
        old(krnl).allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_global_pool_2m_lock_map(), alloc_ptr, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.view().len() > 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_2m_mp.pop_global_pool_page_typed(alloc_ptr, Ghost(lctx.allocator_quota_2m_lock_map()), Ghost(lctx.allocator_cache_2m_lock_map()), Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_4k_mp_pop_cache_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_cache_4k_lock_map(), (alloc_ptr, cpu_id), TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() > 0,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_4k_mp.pop_cache_page_typed(alloc_ptr, cpu_id, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_4k_mp_push_global_pool_page_typed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, node_addr: usize, node_perm: Tracked<PointsTo<Node<PagePtr>>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.allocator_global_pool_4k_lock_map(), alloc_ptr, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        node_perm.view().is_init(),
        node_perm.view().addr() == node_addr,
        !old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.view().view().contains(node_perm.view().value().view()),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).total_free_pages.view() < usize::MAX,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_4k_mp.push_global_pool_page_typed(alloc_ptr, node_addr, node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_merge_2m_sort_source_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allocator: RwLockPageAllocatorPtr, source: u8, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(allocator),
        old(krnl).allc_4k_mp.spec_index(allocator).wf(),
        (source as usize) <= NUM_CPUS,
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        (source as usize) < NUM_CPUS ==> typed_lock_map_contains_mode(lctx.allocator_cache_4k_lock_map(), (allocator, source as usize), TypedLockMode::Write),
        (source as usize) < NUM_CPUS ==> lp.view().lock_id() == old(krnl).allc_4k_mp.spec_index(allocator).cpu_caches.spec_index(source as usize).view().locking_thread()->Write_lock_id,
        source as usize == NUM_CPUS ==> typed_lock_map_contains_mode(lctx.allocator_global_pool_4k_lock_map(), allocator, TypedLockMode::Write),
        source as usize == NUM_CPUS ==> lp.view().lock_id() == old(krnl).allc_4k_mp.spec_index(allocator).global_pool.locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.allc_4k_mp.merge_2m_sort_source(allocator, source, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(lctx), lp);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_merge_2m_remove_source_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, allocator: RwLockPageAllocatorPtr, source: u8, node: usize, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
) -> (ret: (usize, Tracked<PointsTo<Node<PagePtr>>>))
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(allocator),
        old(krnl).allc_4k_mp.spec_index(allocator).wf(),
        (source as usize) <= NUM_CPUS,
        old(krnl).allc_4k_mp.spec_index(allocator).merge_2m_source_list(source as usize).dom().contains(node),
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        (source as usize) < NUM_CPUS ==> typed_lock_map_contains_mode(lctx.allocator_cache_4k_lock_map(), (allocator, source as usize), TypedLockMode::Write),
        (source as usize) < NUM_CPUS ==> lp.view().lock_id() == old(krnl).allc_4k_mp.spec_index(allocator).cpu_caches.spec_index(source as usize).view().locking_thread()->Write_lock_id,
        source as usize == NUM_CPUS ==> typed_lock_map_contains_mode(lctx.allocator_global_pool_4k_lock_map(), allocator, TypedLockMode::Write),
        source as usize == NUM_CPUS ==> lp.view().lock_id() == old(krnl).allc_4k_mp.spec_index(allocator).global_pool.locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.allc_4k_mp.merge_2m_remove_source(allocator, source, node, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()), Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(lctx), lp);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn sched_mp_wlock_shard_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId , Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        old(krnl).sched_mp.spec_index(sched_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        wlock_requires(old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).sched_mp.spec_index(sched_ptr).shards.lock_id_by_index(cpu_id)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.sched_mp.wlock_shard(sched_ptr, cpu_id, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn sched_mp_wunlock_shard_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId , Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        old(krnl).sched_mp.spec_index(sched_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).sched_mp.spec_index(sched_ptr).shards.lock_id_by_index(cpu_id), KernelObjId::SchedulerShard(sched_ptr, cpu_id)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.sched_mp.wunlock_shard(sched_ptr, cpu_id, Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_offline_mp_set_flag_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId, value: bool , Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_offline_mp.perms_wf(),
        old(krnl).cpu_offline_mp.dom().contains(flags_ptr),
        old(krnl).cpu_offline_mp.spec_index(flags_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().wlocked_by(lctx),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        lock_perm.view().lock_id() == old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_offline_mp.set_flag(flags_ptr, cpu_id, value, Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
