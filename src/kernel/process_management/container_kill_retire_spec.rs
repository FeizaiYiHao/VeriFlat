use vstd::prelude::*;
use crate::*;

verus! {
/// A container with `retire_ready` set is marked and owns no process, thread, indirect thread, child, or subtree container,
/// and its 4K, 2M, and 1G allocators hold no quota. That they hold no page in any cpu cache follows from the quota sums
/// (container_kill_retire_wf_caches_at).
#[verifier::opaque]
pub open spec fn container_kill_retire_wf(
    ctn_mp: ContainerLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>,
    allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>,
) -> bool {
    forall|c: RwLockContainerPtr|
        #![trigger ctn_mp.spec_index(c).view().retire_ready.view()]
        ctn_mp.dom().contains(c)
            && ctn_mp.spec_index(c).view().retire_ready.view()
            ==> {
                let container_lock = ctn_mp.spec_index(c);
                let ro = container_lock.view_rodata().view();
                &&& container_lock.being_killed()
                &&& container_lock.view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty()
                &&& container_lock.view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty()
                &&& container_lock.view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty()
                &&& container_lock.view().children.view().len() == 0
                &&& container_lock.view_ghost().subtree_set.view() == Set::<RwLockContainerPtr>::empty()
                &&& allc_4k_mp.dom().contains(ro.allc_ptr_4k)
                &&& allc_4k_mp.spec_index(ro.allc_ptr_4k).quota.view().value == 0
                &&& allc_2m_mp.dom().contains(ro.allc_ptr_2m)
                &&& allc_2m_mp.spec_index(ro.allc_ptr_2m).quota.view().value == 0
                &&& allc_1g_mp.dom().contains(ro.allc_ptr_1g)
                &&& allc_1g_mp.spec_index(ro.allc_ptr_1g).quota.view().value == 0
            }
}

/// The retire-ready container `ctn_ptr` is marked, empty, and holds no quota.
pub proof fn container_kill_retire_wf_at(
    ctn_mp: ContainerLockedMap, allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>,
    allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>, ctn_ptr: RwLockContainerPtr,
)
    requires
        container_kill_retire_wf(ctn_mp, allc_4k_mp, allc_2m_mp, allc_1g_mp),
        ctn_mp.dom().contains(ctn_ptr),
        ctn_mp.spec_index(ctn_ptr).view().retire_ready.view(),
    ensures
        ({
            let container_lock = ctn_mp.spec_index(ctn_ptr);
            let ro = container_lock.view_rodata().view();
            &&& container_lock.being_killed()
            &&& container_lock.view_ghost().owned_prcs.view() == Set::<RwLockProcessPtr>::empty()
            &&& container_lock.view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty()
            &&& container_lock.view_ghost().owned_indirect_thrds.view() == Set::<RwLockThreadPtr>::empty()
            &&& container_lock.view().children.view().len() == 0
            &&& container_lock.view_ghost().subtree_set.view() == Set::<RwLockContainerPtr>::empty()
            &&& allc_4k_mp.dom().contains(ro.allc_ptr_4k)
            &&& allc_4k_mp.spec_index(ro.allc_ptr_4k).quota.view().value == 0
            &&& allc_2m_mp.dom().contains(ro.allc_ptr_2m)
            &&& allc_2m_mp.spec_index(ro.allc_ptr_2m).quota.view().value == 0
            &&& allc_1g_mp.dom().contains(ro.allc_ptr_1g)
            &&& allc_1g_mp.spec_index(ro.allc_ptr_1g).quota.view().value == 0
        }),
{ reveal(container_kill_retire_wf); }

/// The 4K, 2M, and 1G allocators of the retire-ready container `ctn_ptr` hold no page in any cpu cache: the container owns no
/// process, thread, or indirect thread and its allocators hold no quota, so the quota sums make each allocator's free-page total zero,
/// which bounds its caches; 1G caches are always empty.
pub proof fn container_kill_retire_wf_caches_at(k: KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        container_kill_retire_wf(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp),
        container_allocator_wf(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp),
        container_allocator_quota_sum_4k_wf(k.ctn_mp, k.prc_mp, k.thrd_mp, k.allc_4k_mp),
        container_allocator_quota_sum_2m_wf(k.ctn_mp, k.prc_mp, k.thrd_mp, k.allc_2m_mp),
        allocator_objects_wf(k.allc_4k_mp),
        allocator_objects_wf(k.allc_2m_mp),
        allocator_1g_cpu_caches_empty_wf(k.allc_1g_mp),
        k.ctn_mp.dom().contains(ctn_ptr),
        k.ctn_mp.spec_index(ctn_ptr).view().retire_ready.view(),
    ensures
        ({
            let ro = k.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
            &&& forall|cpu_id: CpuId|
                #![trigger k.allc_4k_mp.spec_index(ro.allc_ptr_4k).cpu_caches.spec_index(cpu_id)]
                index_valid(NUM_CPUS, cpu_id) ==> k.allc_4k_mp.spec_index(ro.allc_ptr_4k).cpu_caches.spec_index(cpu_id).view().view().linked_list.view().len() == 0
            &&& forall|cpu_id: CpuId|
                #![trigger k.allc_2m_mp.spec_index(ro.allc_ptr_2m).cpu_caches.spec_index(cpu_id)]
                index_valid(NUM_CPUS, cpu_id) ==> k.allc_2m_mp.spec_index(ro.allc_ptr_2m).cpu_caches.spec_index(cpu_id).view().view().linked_list.view().len() == 0
            &&& forall|cpu_id: CpuId|
                #![trigger k.allc_1g_mp.spec_index(ro.allc_ptr_1g).cpu_caches.spec_index(cpu_id)]
                index_valid(NUM_CPUS, cpu_id) ==> k.allc_1g_mp.spec_index(ro.allc_ptr_1g).cpu_caches.spec_index(cpu_id).view().view().linked_list.view().len() == 0
        }),
{
    let ro = k.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
    let depth = ro.depth as int;
    let processes = k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
    container_kill_retire_wf_at(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp, ctn_ptr); container_allocator_wf_at(k.ctn_mp, k.allc_4k_mp, k.allc_2m_mp, k.allc_1g_mp, ctn_ptr);
    empty_set_implies_thread_quota_fold_sums_zero(k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view(), k.thrd_mp, depth);
    empty_set_implies_thread_quota_fold_sums_zero(k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_thrds.view(), k.thrd_mp, depth);
    let value_4k = |p: RwLockProcessPtr| process_effective_quota_4k(k.prc_mp.spec_index(p));
    assert((|sum: int, p: RwLockProcessPtr| sum + value_4k(p)) =~= (|sum: int, p: RwLockProcessPtr| sum + process_effective_quota_4k(k.prc_mp.spec_index(p)))
        && processes.fold(0int, |sum: int, p: RwLockProcessPtr| sum + value_4k(p)) == 0) by { empty_set_implies_set_fold_int_sum_zero(processes, value_4k); };
    let value_2m = |p: RwLockProcessPtr| process_effective_quota_2m(k.prc_mp.spec_index(p));
    assert((|sum: int, p: RwLockProcessPtr| sum + value_2m(p)) =~= (|sum: int, p: RwLockProcessPtr| sum + process_effective_quota_2m(k.prc_mp.spec_index(p)))
        && processes.fold(0int, |sum: int, p: RwLockProcessPtr| sum + value_2m(p)) == 0) by { empty_set_implies_set_fold_int_sum_zero(processes, value_2m); };
    assert(k.allc_4k_mp.spec_index(ro.allc_ptr_4k).total_free_pgs.view() == 0) by { reveal(container_allocator_quota_sum_4k_wf); };
    assert(k.allc_2m_mp.spec_index(ro.allc_ptr_2m).total_free_pgs.view() == 0) by { reveal(container_allocator_quota_sum_2m_wf); };
    allocator_objects_wf_at(k.allc_4k_mp, ro.allc_ptr_4k); allocator_objects_wf_at(k.allc_2m_mp, ro.allc_ptr_2m);
    let caches_4k = k.allc_4k_mp.spec_index(ro.allc_ptr_4k).cpu_caches;
    let caches_2m = k.allc_2m_mp.spec_index(ro.allc_ptr_2m).cpu_caches;
    cache_len_fold_implies_nonneg(caches_4k.view()); cache_len_fold_implies_nonneg(caches_2m.view());
    assert(caches_4k.view().take(NUM_CPUS as int) =~= caches_4k.view()); assert(caches_2m.view().take(NUM_CPUS as int) =~= caches_2m.view());
    zero_cache_len_fold_prefix_implies_caches_empty(caches_4k, NUM_CPUS as int); zero_cache_len_fold_prefix_implies_caches_empty(caches_2m, NUM_CPUS as int); reveal(allocator_1g_cpu_caches_empty_wf);
}

/// The container `ctn_ptr` that owns no thread has no thread queued on shard `cpu_id` of its scheduler.
pub proof fn container_owns_no_thread_implies_shard_empty(k: KernelK, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId)
    requires
        k.inv(),
        k.ctn_mp.dom().contains(ctn_ptr),
        k.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.view() == Set::<RwLockThreadPtr>::empty(),
        index_valid(NUM_CPUS, cpu_id),
    ensures k.sched_mp.spec_index(k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr).shards.spec_index(cpu_id).view().view().queue.view().len() == 0,
{
    let sched_ptr = k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr;
    container_scheduler_wf_container_at(k.ctn_mp, k.sched_mp, ctn_ptr);
    if k.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0 {
        let thrd_ptr = k.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view()[0];
        thread_scheduler_wf_shard_at(k.ctn_mp, k.thrd_mp, k.sched_mp, sched_ptr, cpu_id, thrd_ptr); container_thread_wf_thread_at(k.ctn_mp, k.thrd_mp, thrd_ptr);
    }
}
} // verus!
