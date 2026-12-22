#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_sets_equal, assert_sets_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_merge_2m_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_merge_2m_trace::*;

verus! {
/// One block of the merge loop: lock the 512 pages of the scanner's candidate, merge them into one free 2M page of the running
/// thread's container in exchange for 512 4K quota of the thread, and unlock them; stated against the state at entry.
#[inline(always)]
fn syscall_merge_2m_merge_candidate(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, thrd_ptr: RwLockThreadPtr, alloc_ptr_4k: RwLockPageAllocatorPtr,
    alloc_ptr_2m: RwLockPageAllocatorPtr, scanner: &Merge2mScanner, Tracked(source_locks): Tracked<&Merge2mSourceLocks>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    Ghost(cpu_id): Ghost<CpuId>, Ghost(ctn_ptr): Ghost<RwLockContainerPtr>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr_2m),
        forall|cpu: CpuId| #![trigger source_locks.cache.dom().contains(cpu)] source_locks.cache.dom().contains(cpu) <==> cpu < NUM_CPUS,
        forall|cpu: CpuId| #![trigger source_locks.cache[cpu]] cpu < NUM_CPUS ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu), TypedLockMode::Write)
            &&& source_locks.cache[cpu].state() is WriteLock
            &&& source_locks.cache[cpu].thread_id() == old(lctx).thread_id()
            &&& old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread() is Write
            &&& source_locks.cache[cpu].token() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread()->Write_lock_id
        },
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_4k_lock_map(), alloc_ptr_4k, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_2m_lock_map(), alloc_ptr_2m, TypedLockMode::Write),
        source_locks.pool4k.state() is WriteLock,
        source_locks.pool2m.state() is WriteLock,
        source_locks.pool4k.thread_id() == old(lctx).thread_id(),
        source_locks.pool2m.thread_id() == old(lctx).thread_id(),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread() is Write,
        old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread() is Write,
        source_locks.pool4k.token() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread()->Write_lock_id,
        source_locks.pool2m.token() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread()->Write_lock_id,
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_lock_map().dom() == set![cpu_id],
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 512,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
        scanner.wf(old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k)),
        scanner.candidate.sources.len() == 512,
        scanner.candidate_prefix_valid(old(krnl), alloc_ptr_4k),
        merge_2m_complete_heads(merge_2m_source_pages(old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k))).contains(scanner.candidate.head),
        scanner.candidate.head <= NUM_PAGES - 512,
        forall|page: PageIndex| #![trigger old(krnl).pg_arr.lock_id_by_index(page)] scanner.candidate.head <= page < scanner.candidate.head + 512 ==>
            old(krnl).pg_arr.lock_id_by_index(page).major == FREE_PAGE_LOCK_MAJOR,
        scanner.returned_heads.view().contains(scanner.candidate.head),
        old(lctx).lock_phase() is Acquire,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).page_lock_map().dom().is_empty(),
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
        final(lctx).allocator_quota_4k_lock_map() == old(lctx).allocator_quota_4k_lock_map(),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map(),
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
        final(lctx).allocator_quota_2m_lock_map() == old(lctx).allocator_quota_2m_lock_map(),
        final(lctx).allocator_cache_2m_lock_map() == old(lctx).allocator_cache_2m_lock_map(),
        final(lctx).allocator_global_pool_2m_lock_map() == old(lctx).allocator_global_pool_2m_lock_map(),
        final(lctx).allocator_quota_1g_lock_map() == old(lctx).allocator_quota_1g_lock_map(),
        final(lctx).allocator_cache_1g_lock_map() == old(lctx).allocator_cache_1g_lock_map(),
        final(lctx).allocator_global_pool_1g_lock_map() == old(lctx).allocator_global_pool_1g_lock_map(),
        scanner.wf(final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k)),
        merge_2m_complete_heads(merge_2m_source_pages(final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k))).len() + 1
            == merge_2m_complete_heads(merge_2m_source_pages(old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k))).len(),
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, thrd_mp: final(krnl).thrd_mp, allc_4k_mp: final(krnl).allc_4k_mp, allc_2m_mp: final(krnl).allc_2m_mp, ..*old(krnl) }),
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_4k: (old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k - 512) as usize,
            quota_2m: (old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m + 1) as usize, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).allc_4k_mp.unchanged_except(&old(krnl).allc_4k_mp, alloc_ptr_4k),
        final(krnl).allc_2m_mp.unchanged_except(&old(krnl).allc_2m_mp, alloc_ptr_2m),
        final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).quota == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).quota,
        final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).quota == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).quota,
        final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread(),
        final(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread(),
        forall|cpu: CpuId| #![trigger final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu)] cpu < NUM_CPUS ==>
            final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread()
                == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k + 512 == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m + 1,
{
    proof { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr); }
    let head = scanner.candidate.head;
    let Tracked(page_locks) = merge_2m_lock_block(krnl, head, Tracked(&mut *lctx));
    merge_2m_commit(krnl, thrd_ptr, alloc_ptr_4k, alloc_ptr_2m, &scanner.candidate, Tracked(&*lctx),
        Tracked(&source_locks.cache), Tracked(&source_locks.pool4k), Tracked(&source_locks.pool2m),
        Tracked(thread_lock_perm), Tracked(&page_locks), Ghost(*scanner));
    merge_2m_unlock_block(krnl, head, Tracked(&mut *lctx), Tracked(page_locks));
}

/// The merge loop of `syscall_merge_2m` with the frozen sources of the running thread's container: merge up to `len` complete
/// blocks found by `scanner`, record one step per merged block before the last, release the sources, and return the number
/// merged; the trace and the step boundary are stated against the state at entry, where no step of the syscall is recorded yet.
#[inline(always)]
pub(super) fn syscall_merge_2m_merge_blocks(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, len: usize,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, alloc_ptr_4k: RwLockPageAllocatorPtr, alloc_ptr_2m: RwLockPageAllocatorPtr, quota_4k: usize, mut scanner: Merge2mScanner,
    Tracked(source_locks): Tracked<Merge2mSourceLocks>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(cpu_lock_perm): Tracked<&LockPerm>, Ghost(frozen_pages): Ghost<Set<PagePtr>>)
    -> (ret: RetValueType)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr_2m),
        forall|cpu: CpuId| #![trigger source_locks.cache.dom().contains(cpu)] source_locks.cache.dom().contains(cpu) <==> cpu < NUM_CPUS,
        forall|cpu: CpuId| #![trigger source_locks.cache[cpu]] cpu < NUM_CPUS ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu), TypedLockMode::Write)
            &&& source_locks.cache[cpu].state() is WriteLock
            &&& source_locks.cache[cpu].thread_id() == old(lctx).thread_id()
            &&& old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread() is Write
            &&& source_locks.cache[cpu].token() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread()->Write_lock_id
        },
        forall|held: (RwLockPageAllocatorPtr, CpuId)| #![trigger old(lctx).allocator_cache_4k_lock_map().dom().contains(held)] old(lctx).allocator_cache_4k_lock_map().dom().contains(held) <==> held.0 == alloc_ptr_4k && held.1 < NUM_CPUS,
        old(lctx).allocator_global_pool_4k_lock_map().dom() =~= set![alloc_ptr_4k],
        old(lctx).allocator_global_pool_2m_lock_map().dom() =~= set![alloc_ptr_2m],
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_4k_lock_map(), alloc_ptr_4k, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_2m_lock_map(), alloc_ptr_2m, TypedLockMode::Write),
        source_locks.pool4k.state() is WriteLock,
        source_locks.pool2m.state() is WriteLock,
        source_locks.pool4k.thread_id() == old(lctx).thread_id(),
        source_locks.pool2m.thread_id() == old(lctx).thread_id(),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread() is Write,
        old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread() is Write,
        source_locks.pool4k.token() == old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread()->Write_lock_id,
        source_locks.pool2m.token() == old(krnl).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread()->Write_lock_id,
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        old(lctx).lock_phase() is Acquire,
        old(lctx).cpu_lock_map().dom() == set![cpu_id],
        old(lctx).thread_lock_map().dom() == set![thrd_ptr],
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
        scanner.initial_pgs.view() == frozen_pages,
        scanner.wf(old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k)),
        scanner.candidate.sources.len() == 0,
        scanner.returned_heads.view() == Set::<PageIndex>::empty(),
        merge_2m_complete_heads(merge_2m_source_pages(old(krnl).allc_4k_mp.spec_index(alloc_ptr_4k))).len() == merge_2m_complete_heads(frozen_pages).len(),
        old(steps).snapshot_k().inv(),
        old(steps).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
        old(krnl).allc_4k_mp.dom() == old(steps).snapshot_k().allc_4k_mp.dom(),
        old(krnl).allc_2m_mp.dom() == old(steps).snapshot_k().allc_2m_mp.dom(),
        forall|allocator: RwLockPageAllocatorPtr| #![trigger old(krnl).allc_4k_mp.spec_index(allocator)] old(steps).snapshot_k().allc_4k_mp.dom().contains(allocator) ==>
            old(krnl).allc_4k_mp.spec_index(allocator).quota == old(steps).snapshot_k().allc_4k_mp.spec_index(allocator).quota,
        forall|allocator: RwLockPageAllocatorPtr| #![trigger old(krnl).allc_2m_mp.spec_index(allocator)] old(steps).snapshot_k().allc_2m_mp.dom().contains(allocator) ==>
            old(krnl).allc_2m_mp.spec_index(allocator).quota == old(steps).snapshot_k().allc_2m_mp.spec_index(allocator).quota,
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, allc_2m_mp: old(krnl).allc_2m_mp,
            cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        forall|other: CpuId| #![trigger old(krnl).cpu_op.view().view().spec_index(other as int)] index_valid(NUM_CPUS, other) && other != cpu_id ==>
            old(krnl).cpu_op.view().view().spec_index(other as int) == old(steps).snapshot_k().cpu_op.view().view().spec_index(other as int),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            quota_2m: old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m, ..old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view() }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_4k,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_2m,
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
        0 < len <= usize::MAX / 512,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == quota_4k,
        quota_4k >= 512 * len,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_lock_map().dom() == set![cpu_id],
        final(lctx).thread_lock_map().dom() == set![thrd_ptr],
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom().is_empty(),
        final(lctx).endpoint_lock_map().dom().is_empty(),
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        final(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        final(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        final(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
        final(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        final(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
        final(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        final(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
        cpu_lock_perm.token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        ret is SuccessUsize,
        ret->SuccessUsize_value <= len,
        ret->SuccessUsize_value == vstd::math::min(len as int, merge_2m_complete_heads(frozen_pages).len() as int),
        final(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
        merge_2m_complete_heads(merge_2m_source_pages(final(krnl).allc_4k_mp.spec_index(alloc_ptr_4k))).len() + ret->SuccessUsize_value == merge_2m_complete_heads(frozen_pages).len(),
        final(steps).snapshot_k().inv(),
        final(steps).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
        final(krnl).allc_4k_mp.dom() == final(steps).snapshot_k().allc_4k_mp.dom(),
        final(krnl).allc_2m_mp.dom() == final(steps).snapshot_k().allc_2m_mp.dom(),
        forall|allocator: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_4k_mp.spec_index(allocator)] final(steps).snapshot_k().allc_4k_mp.dom().contains(allocator) ==>
            final(krnl).allc_4k_mp.spec_index(allocator).quota == final(steps).snapshot_k().allc_4k_mp.spec_index(allocator).quota,
        forall|allocator: RwLockPageAllocatorPtr| #![trigger final(krnl).allc_2m_mp.spec_index(allocator)] final(steps).snapshot_k().allc_2m_mp.dom().contains(allocator) ==>
            final(krnl).allc_2m_mp.spec_index(allocator).quota == final(steps).snapshot_k().allc_2m_mp.spec_index(allocator).quota,
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, allc_2m_mp: final(krnl).allc_2m_mp,
            cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, thrd_mp: final(krnl).thrd_mp, ..final(steps).snapshot_k() }),
        final(krnl).cpu_arr.entries_unchanged_except(&final(steps).snapshot_k().cpu_arr, cpu_id),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == final(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == final(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == final(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        forall|other: CpuId| #![trigger final(krnl).cpu_op.view().view().spec_index(other as int)] index_valid(NUM_CPUS, other) && other != cpu_id ==>
            final(krnl).cpu_op.view().view().spec_index(other as int) == final(steps).snapshot_k().cpu_op.view().view().spec_index(other as int),
        final(krnl).thrd_mp.unchanged_except(&final(steps).snapshot_k().thrd_mp, thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == final(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            quota_2m: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m, ..final(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view() }),
        ret->SuccessUsize_value > 0 ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k + 512 == final(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_4k
            && final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == final(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_2m + 1,
        ret->SuccessUsize_value == 0 ==> {
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl))
            &&& final(steps).view().len() == old(steps).view().len()
        },
        old(steps).view().len() <= final(steps).view().len(),
        ret->SuccessUsize_value > 0 ==> {
            &&& final(steps).view().len() == old(steps).view().len() + ret->SuccessUsize_value - 1
            &&& merge_2m_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, len,
                RetValueType::SuccessUsize { value: (ret->SuccessUsize_value - 1) as usize })
        },
        final(steps).view().len() == old(steps).view().len() ==> final(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        !(final(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is User),
        final(steps).view().len() == old(steps).view().len() ==> final(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        final(steps).view().len() == old(steps).view().len() ==> final(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        final(steps).view().len() > old(steps).view().len() ==> final(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
        final(steps).view().len() > old(steps).view().len() ==> final(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
        final(steps).view().len() > old(steps).view().len() ==> final(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
{
    hide(Merge2mScanner::unscanned_pages);
    let ghost initial_quota_2m = krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m;
    let mut m = 0usize;
    let mut available = scanner.next_candidate(krnl, alloc_ptr_4k, Tracked(&*lctx), Tracked(&source_locks.cache), Tracked(&source_locks.pool4k));
    proof { merge_2m_empty_trace_implies_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, len, RetValueType::SuccessUsize { value: 0 }); }
    while m < len && available
        invariant
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            krnl.allc_4k_mp.dom().contains(alloc_ptr_4k),
            krnl.allc_2m_mp.dom().contains(alloc_ptr_2m),
            forall|cpu: CpuId| #![trigger source_locks.cache.dom().contains(cpu)] source_locks.cache.dom().contains(cpu) <==> cpu < NUM_CPUS,
            forall|cpu: CpuId| #![trigger source_locks.cache[cpu]] cpu < NUM_CPUS ==> {
                &&& typed_lock_map_contains_mode(lctx.allocator_cache_4k_lock_map(), (alloc_ptr_4k, cpu), TypedLockMode::Write)
                &&& source_locks.cache[cpu].state() is WriteLock
                &&& source_locks.cache[cpu].thread_id() == lctx.thread_id()
                &&& krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread() is Write
                &&& source_locks.cache[cpu].token() == krnl.allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches.spec_index(cpu).view().locking_thread()->Write_lock_id
            },
            forall|held: (RwLockPageAllocatorPtr, CpuId)| #![trigger lctx.allocator_cache_4k_lock_map().dom().contains(held)] lctx.allocator_cache_4k_lock_map().dom().contains(held) <==> held.0 == alloc_ptr_4k && held.1 < NUM_CPUS,
            lctx.allocator_global_pool_4k_lock_map().dom() =~= set![alloc_ptr_4k],
            lctx.allocator_global_pool_2m_lock_map().dom() =~= set![alloc_ptr_2m],
            typed_lock_map_contains_mode(lctx.allocator_global_pool_4k_lock_map(), alloc_ptr_4k, TypedLockMode::Write),
            typed_lock_map_contains_mode(lctx.allocator_global_pool_2m_lock_map(), alloc_ptr_2m, TypedLockMode::Write),
            source_locks.pool4k.state() is WriteLock,
            source_locks.pool2m.state() is WriteLock,
            source_locks.pool4k.thread_id() == lctx.thread_id(),
            source_locks.pool2m.thread_id() == lctx.thread_id(),
            krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread() is Write,
            krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread() is Write,
            source_locks.pool4k.token() == krnl.allc_4k_mp.spec_index(alloc_ptr_4k).global_pool.locking_thread()->Write_lock_id,
            source_locks.pool2m.token() == krnl.allc_2m_mp.spec_index(alloc_ptr_2m).global_pool.locking_thread()->Write_lock_id,
            index_valid(NUM_CPUS, cpu_id),
            lctx.cpu_id() == cpu_id,
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.cpu_lock_map().dom() == set![cpu_id],
            lctx.thread_lock_map().dom() == set![thrd_ptr],
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            krnl.cpu_op.view().view()[cpu_id as int] is InStep,
            krnl.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
            krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
            cpu_lock_perm.state() is WriteLock,
            cpu_lock_perm.thread_id() == lctx.thread_id(),
            cpu_lock_perm.token() == krnl.cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            krnl.thrd_mp.dom().contains(thrd_ptr),
            !krnl.thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            krnl.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !krnl.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            krnl.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == lctx.thread_id(),
            thread_lock_perm.token() == krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            krnl.ctn_mp.dom().contains(ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m == alloc_ptr_2m,
            scanner.initial_pgs.view() == frozen_pages,
            merge_2m_complete_heads(merge_2m_source_pages(krnl.allc_4k_mp.spec_index(alloc_ptr_4k))).len() + m == merge_2m_complete_heads(frozen_pages).len(),
            scanner.returned_heads.view().len() == m + if m < len && available { 1int } else { 0int },
            !available ==> merge_2m_complete_heads(frozen_pages).subset_of(scanner.returned_heads.view()),
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m == initial_quota_2m + m,
            steps.snapshot_k().inv(),
            steps.snapshot_k().thrd_mp.dom().contains(thrd_ptr),
            krnl.allc_4k_mp.dom() == steps.snapshot_k().allc_4k_mp.dom(),
            krnl.allc_2m_mp.dom() == steps.snapshot_k().allc_2m_mp.dom(),
            forall|allocator: RwLockPageAllocatorPtr| #![trigger krnl.allc_4k_mp.spec_index(allocator)] steps.snapshot_k().allc_4k_mp.dom().contains(allocator) ==>
                krnl.allc_4k_mp.spec_index(allocator).quota == steps.snapshot_k().allc_4k_mp.spec_index(allocator).quota,
            forall|allocator: RwLockPageAllocatorPtr| #![trigger krnl.allc_2m_mp.spec_index(allocator)] steps.snapshot_k().allc_2m_mp.dom().contains(allocator) ==>
                krnl.allc_2m_mp.spec_index(allocator).quota == steps.snapshot_k().allc_2m_mp.spec_index(allocator).quota,
            *krnl == (KernelK { pg_arr: krnl.pg_arr, allc_4k_mp: krnl.allc_4k_mp, allc_2m_mp: krnl.allc_2m_mp,
                cpu_arr: krnl.cpu_arr, cpu_op: krnl.cpu_op, thrd_mp: krnl.thrd_mp, ..steps.snapshot_k() }),
            krnl.cpu_arr.entries_unchanged_except(&steps.snapshot_k().cpu_arr, cpu_id),
            krnl.cpu_arr.spec_index(cpu_id).view().view().view() == steps.snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == steps.snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
            krnl.cpu_arr.spec_index(cpu_id).view().killer_info() == steps.snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
            forall|other: CpuId| #![trigger krnl.cpu_op.view().view().spec_index(other as int)] index_valid(NUM_CPUS, other) && other != cpu_id ==>
                krnl.cpu_op.view().view().spec_index(other as int) == steps.snapshot_k().cpu_op.view().view().spec_index(other as int),
            krnl.thrd_mp.unchanged_except(&steps.snapshot_k().thrd_mp, thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread { quota_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
                quota_2m: krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m, ..steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).view() }),
            m < len && available || m == 0 ==> krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k == steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_4k
                && krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m == steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_2m,
            m > 0 && !(m < len && available) ==> krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k + 512 == steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_4k
                && krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m == steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_2m + 1,
            old(steps).view().len() <= steps.view().len(),
            steps.view().len() == old(steps).view().len() + if m > 0 && !(m < len && available) { m as int - 1 } else { m as int },
            steps.view().len() == old(steps).view().len() ==> steps.snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            !(steps.snapshot_k().cpu_op.view().view()[cpu_id as int] is User),
            steps.view().len() == old(steps).view().len() ==> steps.snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
            steps.view().len() == old(steps).view().len() ==> steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
            steps.view().len() > old(steps).view().len() ==> steps.snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
            steps.view().len() > old(steps).view().len() ==> steps.snapshot_k().cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
            steps.view().len() > old(steps).view().len() ==> steps.snapshot_k().thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
            m == 0 ==> kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl),
            m == 0 ==> kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            merge_2m_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, len,
                RetValueType::SuccessUsize { value: if m > 0 && !(m < len && available) { (m - 1) as usize } else { m } }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            lctx.page_lock_map().dom().is_empty(),
            lctx.pcid_needflush_lock_map().dom().is_empty(),
            lctx.cpu_offline_flag_lock_map().dom().is_empty(),
            lctx.container_lock_map().dom().is_empty(),
            lctx.process_lock_map().dom().is_empty(),
            lctx.endpoint_lock_map().dom().is_empty(),
            lctx.scheduler_lock_map().dom().is_empty(),
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            lctx.cpu_set_lock_map().dom().is_empty(),
            lctx.pagetable_lock_map().dom().is_empty(),
            lctx.pagetable_window_lock_map().dom().is_empty(),
            lctx.iommu_table_lock_map().dom().is_empty(),
            lctx.iommu_root_table_lock_map().dom().is_empty(),
            lctx.allocator_quota_4k_lock_map().dom().is_empty(),
            lctx.allocator_quota_2m_lock_map().dom().is_empty(),
            lctx.allocator_cache_2m_lock_map().dom().is_empty(),
            lctx.allocator_quota_1g_lock_map().dom().is_empty(),
            lctx.allocator_cache_1g_lock_map().dom().is_empty(),
            lctx.allocator_global_pool_1g_lock_map().dom().is_empty(),
            m <= len,
            len <= usize::MAX / 512,
            scanner.wf(krnl.allc_4k_mp.spec_index(alloc_ptr_4k)),
            available ==> scanner.candidate.sources.len() == 512,
            m < len && available ==> scanner.candidate_prefix_valid(krnl, alloc_ptr_4k),
            m < len && available ==> merge_2m_complete_heads(merge_2m_source_pages(krnl.allc_4k_mp.spec_index(alloc_ptr_4k))).contains(scanner.candidate.head),
            m < len && available ==> lctx.lock_phase() is Acquire,
            m < len && available ==> scanner.candidate.head <= NUM_PAGES - 512,
            m < len && available ==> forall|page: PageIndex| #![trigger krnl.pg_arr.lock_id_by_index(page)] scanner.candidate.head <= page < scanner.candidate.head + 512 ==>
                krnl.pg_arr.lock_id_by_index(page).major == FREE_PAGE_LOCK_MAJOR,
            available ==> scanner.returned_heads.view().contains(scanner.candidate.head),
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k + 512 * m == quota_4k,
            quota_4k >= 512 * len,
        decreases len - m,
    {
        syscall_merge_2m_merge_candidate(krnl, Tracked(&mut *lctx), thrd_ptr, alloc_ptr_4k, alloc_ptr_2m, &scanner, Tracked(&source_locks), Tracked(thread_lock_perm),
            Ghost(cpu_id), Ghost(ctn_ptr));
        m += 1;
        if m < len {
            available = scanner.next_candidate(krnl, alloc_ptr_4k, Tracked(&*lctx), Tracked(&source_locks.cache), Tracked(&source_locks.pool4k));
            if available {
                proof {
                    let before_trace = steps.view();
                    let before_business = steps.snapshot_k();
                    let after_business = *krnl;
                    let before_sources = after_business.allc_4k_mp.spec_index(alloc_ptr_4k);
                    cpu_op_wf_at(before_business.cpu_op.view().view(), before_business.cpu_arr, cpu_id); merge_2m_step_pre_from_k(&before_business, cpu_id, thrd_ptr);
                    merge_2m_step_from_k(&before_business, &after_business, cpu_id, thrd_ptr);
                    krnl.kernel_step_boundary_free_4k_block_merged(&mut *lctx, &mut *steps, thrd_ptr, alloc_ptr_4k, alloc_ptr_2m);
                    let after_sources = krnl.allc_4k_mp.spec_index(alloc_ptr_4k);
                    assert_seqs_equal!(Seq::new((NUM_CPUS + 1) as nat, |source: int| after_sources.merge_2m_source_list(source as usize).view().to_set()),
                        Seq::new((NUM_CPUS + 1) as nat, |source: int| before_sources.merge_2m_source_list(source as usize).view().to_set()));
                    assert(merge_2m_source_pages(after_sources) == merge_2m_source_pages(before_sources)) by { reveal(merge_2m_source_pages); };
                    assert_seqs_equal!(scanner.queue.cursors.view().map_values(|cursor: Merge2mCursor| merge_2m_cursor_suffix(after_sources, cursor)),
                        scanner.queue.cursors.view().map_values(|cursor: Merge2mCursor| merge_2m_cursor_suffix(before_sources, cursor)));
                    assert(scanner.unscanned_pages(after_sources) == scanner.unscanned_pages(before_sources)) by { reveal(Merge2mScanner::unscanned_pages); };
                    merge_2m_recorded_step_implies_extended_trace(before_trace, steps.view(), old(steps).view().len() as int,
                        before_business, after_business, cpu_id, len, (m - 1) as usize);
                }
            }
        }
    }
    proof {
        vstd::set_lib::lemma_len_subset(scanner.returned_heads.view(), merge_2m_complete_heads(frozen_pages));
        if !available { assert_sets_equal!(scanner.returned_heads.view(), merge_2m_complete_heads(frozen_pages)); }
    }
    thaw_merge_2m_sources(krnl, alloc_ptr_4k, alloc_ptr_2m, Tracked(&mut *lctx), Tracked(source_locks));
    assert(m == 0 ==> kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl) && kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by {
        broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
    };
    RetValueType::SuccessUsize { value: m }
}
}
