// Module group: `kernel_inv_thread_lock_op`, `kernel_inv_allocator_lock_op`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use crate::kernel::*;

// ---- kernel_inv_thread_lock_op.rs ----
verus! {
/// Kernel invariants read thread payloads, not the current thread lock owner.
pub open spec fn thread_invariant_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|t_ptr: RwLockThreadPtr| #![trigger pre.spec_index(t_ptr)] #![trigger post.spec_index(t_ptr)] pre.dom().contains(t_ptr) ==> post.spec_index(t_ptr).view() == (Thread { exited: post.spec_index(t_ptr).view().exited, ..pre.spec_index(t_ptr).view() })
}

/// Thread fields read by the 4K conservation law.
pub open spec fn thread_quota_4k_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|t_ptr: RwLockThreadPtr|
        #![trigger pre.spec_index(t_ptr)]
        #![trigger post.spec_index(t_ptr)]
        pre.dom().contains(t_ptr) ==> {
            &&& thread_effective_quota_4k(post.spec_index(t_ptr)) == thread_effective_quota_4k(pre.spec_index(t_ptr))
            &&& post.spec_index(t_ptr).view().direct_free_quota_pending_4k == pre.spec_index(t_ptr).view().direct_free_quota_pending_4k
            &&& post.spec_index(t_ptr).view().indirect_free_quota_pending_4k == pre.spec_index(t_ptr).view().indirect_free_quota_pending_4k
        }
}

/// Thread fields read by the 2M conservation law. Changes to unrelated
/// fields (for example the 4K staging cache) are deliberately excluded.
pub open spec fn thread_quota_2m_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|t_ptr: RwLockThreadPtr|
        #![trigger pre.spec_index(t_ptr)]
        #![trigger post.spec_index(t_ptr)]
        pre.dom().contains(t_ptr) ==> {
            &&& thread_effective_quota_2m(post.spec_index(t_ptr)) == thread_effective_quota_2m(pre.spec_index(t_ptr))
            &&& post.spec_index(t_ptr).view().direct_free_quota_pending_2m == pre.spec_index(t_ptr).view().direct_free_quota_pending_2m
            &&& post.spec_index(t_ptr).view().indirect_free_quota_pending_2m == pre.spec_index(t_ptr).view().indirect_free_quota_pending_2m
        }
}

/// Thread fields read by the 1G conservation law.
pub open spec fn thread_quota_1g_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|t_ptr: RwLockThreadPtr|
        #![trigger pre.spec_index(t_ptr)]
        #![trigger post.spec_index(t_ptr)]
        pre.dom().contains(t_ptr) ==> {
            &&& thread_effective_quota_1g(post.spec_index(t_ptr)) == thread_effective_quota_1g(pre.spec_index(t_ptr))
            &&& post.spec_index(t_ptr).view().direct_free_quota_pending_1g == pre.spec_index(t_ptr).view().direct_free_quota_pending_1g
            &&& post.spec_index(t_ptr).view().indirect_free_quota_pending_1g == pre.spec_index(t_ptr).view().indirect_free_quota_pending_1g
        }
}

pub proof fn thread_lock_op_implies_thread_invariant_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap, changed: RwLockThreadPtr)
    requires
        post.unchanged_except(&pre, changed),
        post.spec_index(changed).view() == pre.spec_index(changed).view(),
    ensures
        thread_invariant_fields_unchanged(pre, post),
{
}

/// Memory preservation needs the source container/thread ownership leaf, not
/// the unrelated remainder of process-management state.
pub proof fn memory_management_inv_preserved_for_thread_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.memory_management_inv(),
        container_thread_wf(pre.ctn_mp, pre.thrd_mp),
        thread_invariant_fields_unchanged(pre.thrd_mp, post.thrd_mp),
        forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).locking_thread() is Write && !pre.thrd_mp.spec_index(t).view().temp_alloc_empty()
                ==> post.thrd_mp.spec_index(t).locking_thread() is Write && post.thrd_mp.spec_index(t).locking_thread()->Write_thrd_id == pre.thrd_mp.spec_index(t).locking_thread()->Write_thrd_id,
        post.pt_mp == pre.pt_mp,
        post.pt_lower == pre.pt_lower,
        post.it_mp == pre.it_mp,
        post.pg_arr == pre.pg_arr,
        post.ctn_mp == pre.ctn_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.pcid_counters_mp == pre.pcid_counters_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.prc_mp == pre.prc_mp,
        post.edp_mp == pre.edp_mp,
        post.allc_4k_mp == pre.allc_4k_mp,
        post.allc_2m_mp == pre.allc_2m_mp,
        post.allc_1g_mp == pre.allc_1g_mp,
        post.pci_bars.view() == pre.pci_bars.view(),
    ensures
        post.memory_management_inv(),
{
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by { container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp); };
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by { container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp); };
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by { container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { reveal(thread_pages_wf); };
    assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_invariant_fields_unchanged_implies_thread_staged_pages_wf_preserved_forall(); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by {
        reveal(page_object_owner_wf); reveal(thread_staged_4k_pages_wf); reveal(thread_staged_2m_pages_wf); reveal(thread_staged_1g_pages_wf);
        broadcast use vstd::set_lib::lemma_set_empty_equivalency_len;
    };
}

pub proof fn process_management_inv_preserved_for_thread_invariant_fields(pre: KernelK, post: KernelK)
    requires
        pre.process_management_inv(),
        thread_invariant_fields_unchanged(pre.thrd_mp, post.thrd_mp),
        process_thread_wf(post.prc_mp, post.thrd_mp),
        process_emptied_threads_wf(post.prc_mp, post.thrd_mp),
        forall|t_ptr: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t_ptr).killer_info()]
            pre.thrd_mp.dom().contains(t_ptr) && pre.thrd_mp.spec_index(t_ptr).being_killed()
                ==> post.thrd_mp.spec_index(t_ptr).killer_info() == pre.thrd_mp.spec_index(t_ptr).killer_info() && post.thrd_mp.spec_index(t_ptr).locking_thread() == pre.thrd_mp.spec_index(t_ptr).locking_thread(),
        post.cpu_arr == pre.cpu_arr,
        post.ctn_mp == pre.ctn_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.pcid_counters_mp == pre.pcid_counters_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.prc_mp == pre.prc_mp,
        post.edp_mp == pre.edp_mp,
        post.rt_ctn == pre.rt_ctn,
        post.cpu_offline_mp == pre.cpu_offline_mp,
    ensures
        post.process_management_inv(),
{
    thread_invariant_fields_unchanged_implies_process_management_fields(pre.thrd_mp, post.thrd_mp);
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
}

pub proof fn container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(container_map: ContainerLockedMap, process_map: ProcessLockedMap, pre_thread_map: ThreadLockedMap, post_thread_map: ThreadLockedMap, allocator_map: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>)
    requires
        container_allocator_quota_sum_4k_wf(container_map, process_map, pre_thread_map, allocator_map),
        container_thread_wf(container_map, pre_thread_map),
        thread_quota_4k_fields_unchanged(pre_thread_map, post_thread_map),
    ensures
        container_allocator_quota_sum_4k_wf(container_map, process_map, post_thread_map, allocator_map),
{ reveal(container_allocator_quota_sum_4k_wf); reveal(container_thread_wf); unchanged_members_implies_thread_effective_quota_4k_fold_sum_eq_forall(); unchanged_thread_pending_4k_implies_per_container_pending_4k_fold_sums_eq_forall(container_map, pre_thread_map, post_thread_map); }

pub proof fn container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(container_map: ContainerLockedMap, process_map: ProcessLockedMap, pre_thread_map: ThreadLockedMap, post_thread_map: ThreadLockedMap, allocator_map: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>)
    requires
        container_allocator_quota_sum_2m_wf(container_map, process_map, pre_thread_map, allocator_map),
        container_thread_wf(container_map, pre_thread_map),
        thread_quota_2m_fields_unchanged(pre_thread_map, post_thread_map),
    ensures
        container_allocator_quota_sum_2m_wf(container_map, process_map, post_thread_map, allocator_map),
{ reveal(container_allocator_quota_sum_2m_wf); reveal(container_thread_wf); unchanged_members_implies_thread_effective_quota_2m_fold_sum_eq_forall(); unchanged_thread_pending_2m_implies_per_container_pending_2m_fold_sums_eq_forall(container_map, pre_thread_map, post_thread_map); }

pub proof fn container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(container_map: ContainerLockedMap, process_map: ProcessLockedMap, pre_thread_map: ThreadLockedMap, post_thread_map: ThreadLockedMap, allocator_map: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>)
    requires
        container_allocator_quota_sum_1g_wf(container_map, process_map, pre_thread_map, allocator_map),
        container_thread_wf(container_map, pre_thread_map),
        thread_quota_1g_fields_unchanged(pre_thread_map, post_thread_map),
    ensures
        container_allocator_quota_sum_1g_wf(container_map, process_map, post_thread_map, allocator_map),
{ reveal(container_allocator_quota_sum_1g_wf); reveal(container_thread_wf); unchanged_members_implies_thread_effective_quota_1g_fold_sum_eq_forall(); unchanged_thread_pending_1g_implies_per_container_pending_1g_fold_sums_eq_forall(container_map, pre_thread_map, post_thread_map); }
}

// ---- kernel_inv_allocator_lock_op.rs ----
verus! {
/// Semantic allocator fields read by kernel invariants.  Internal quota,
/// cache, and global-pool lock owners are deliberately excluded.
pub open spec fn allocator_invariant_fields_unchanged<const SIZE: usize>(pre: PageAllocatorUnLockedMap<SIZE>, post: PageAllocatorUnLockedMap<SIZE>) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|a_ptr: RwLockPageAllocatorPtr|
        #![trigger pre.spec_index(a_ptr).owning_ctn]
        #![trigger post.spec_index(a_ptr).owning_ctn]
        #![trigger post.spec_index(a_ptr).quota.view()]
        pre.dom().contains(a_ptr) ==> {
            &&& post.spec_index(a_ptr).owning_ctn == pre.spec_index(a_ptr).owning_ctn
            &&& post.spec_index(a_ptr).total_free_pgs == pre.spec_index(a_ptr).total_free_pgs
            &&& post.spec_index(a_ptr).quota.view() == pre.spec_index(a_ptr).quota.view()
            &&& post.spec_index(a_ptr).global_pool.view() == pre.spec_index(a_ptr).global_pool.view()
            &&& forall|cpu_id: CpuId|
                #![trigger pre.spec_index(a_ptr).cpu_caches.spec_index(cpu_id).view().view()]
                #![trigger post.spec_index(a_ptr).cpu_caches.spec_index(cpu_id).view().view()]
                index_valid(NUM_CPUS, cpu_id) ==> post.spec_index(a_ptr).cpu_caches.spec_index(cpu_id).view().view() == pre.spec_index(a_ptr).cpu_caches.spec_index(cpu_id).view().view()
        }
}

pub proof fn allocator_cache_lock_op_implies_allocator_invariant_fields_unchanged<const SIZE: usize>(pre: PageAllocatorUnLockedMap<SIZE>, post: PageAllocatorUnLockedMap<SIZE>, changed_allocator: RwLockPageAllocatorPtr, changed_cpu: CpuId)
    requires
        pre.dom() =~= post.dom(),
        post.unchanged_except(&pre, changed_allocator),
        post.spec_index(changed_allocator).owning_ctn == pre.spec_index(changed_allocator).owning_ctn,
        post.spec_index(changed_allocator).total_free_pgs == pre.spec_index(changed_allocator).total_free_pgs,
        post.spec_index(changed_allocator).quota == pre.spec_index(changed_allocator).quota,
        post.spec_index(changed_allocator).global_pool == pre.spec_index(changed_allocator).global_pool,
        post.spec_index(changed_allocator).cpu_caches.unchanged_except(&pre.spec_index(changed_allocator).cpu_caches, changed_cpu),
    ensures
        allocator_invariant_fields_unchanged(pre, post),
{
}

pub proof fn allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged<const SIZE: usize>(pre: PageAllocatorUnLockedMap<SIZE>, post: PageAllocatorUnLockedMap<SIZE>, changed: RwLockPageAllocatorPtr)
    requires
        pre.dom() =~= post.dom(),
        post.unchanged_except(&pre, changed),
        post.spec_index(changed).owning_ctn == pre.spec_index(changed).owning_ctn,
        post.spec_index(changed).total_free_pgs == pre.spec_index(changed).total_free_pgs,
        post.spec_index(changed).cpu_caches == pre.spec_index(changed).cpu_caches,
        post.spec_index(changed).global_pool == pre.spec_index(changed).global_pool,
        post.spec_index(changed).quota.view() == pre.spec_index(changed).quota.view(),
    ensures
        allocator_invariant_fields_unchanged(pre, post),
{
}

pub proof fn allocator_global_pool_lock_op_implies_allocator_invariant_fields_unchanged<const SIZE: usize>(pre: PageAllocatorUnLockedMap<SIZE>, post: PageAllocatorUnLockedMap<SIZE>, changed: RwLockPageAllocatorPtr)
    requires
        pre.dom() =~= post.dom(),
        post.unchanged_except(&pre, changed),
        post.spec_index(changed).owning_ctn == pre.spec_index(changed).owning_ctn,
        post.spec_index(changed).total_free_pgs == pre.spec_index(changed).total_free_pgs,
        post.spec_index(changed).cpu_caches == pre.spec_index(changed).cpu_caches,
        post.spec_index(changed).quota == pre.spec_index(changed).quota,
        post.spec_index(changed).global_pool.view() == pre.spec_index(changed).global_pool.view(),
    ensures
        allocator_invariant_fields_unchanged(pre, post),
{
}
}
