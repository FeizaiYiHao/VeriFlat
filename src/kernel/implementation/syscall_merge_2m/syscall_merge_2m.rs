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
/// The tail of `syscall_merge_2m`: release the running thread and the cpu, end the last merge step (or the empty kernel
/// step), and conclude the syscall's trace and result against the syscall's entry state `entry_krnl` / `entry_steps`; `ret` is
/// ErrorNoQuota or the number of merged blocks.
#[inline(always)]
fn syscall_merge_2m_unlock_and_finish(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, len: usize,
    thrd_ptr: RwLockThreadPtr, ret: RetValueType, Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
    Ghost(entry_krnl): Ghost<KernelK>, Ghost(entry_steps): Ghost<Seq<KernelStep>>, Ghost(frozen_pages): Ghost<Set<PagePtr>>, Ghost(quota_4k): Ghost<usize>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        old(lctx).cpu_lock_map().dom() == set![cpu_id],
        old(lctx).thread_lock_map().dom() == set![thrd_ptr],
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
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
        old(krnl).thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        entry_krnl.inv(),
        entry_krnl.cpu_op.view().view()[cpu_id as int] is Trap,
        len <= usize::MAX / 512,
        entry_krnl.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        !entry_krnl.cpu_arr.spec_index(cpu_id).view().being_killed(),
        entry_krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry_krnl.thrd_mp.dom().contains(thrd_ptr),
        !entry_krnl.thrd_mp.spec_index(thrd_ptr).being_killed(),
        entry_krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k == quota_4k,
        entry_krnl.ctn_mp.dom().contains(entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        ret is ErrorNoQuota || ret is SuccessUsize,
        (ret is ErrorNoQuota) == (quota_4k < 512 * len),
        ret is SuccessUsize ==> ret->SuccessUsize_value <= len,
        ret is SuccessUsize ==> ret->SuccessUsize_value == vstd::math::min(len as int, merge_2m_complete_heads(frozen_pages).len() as int),
        ret is SuccessUsize && len > 0 ==> {
            let ctn_ptr = entry_krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            let allc_ptr = entry_krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k;
            &&& old(krnl).allc_4k_mp.dom().contains(allc_ptr)
            &&& merge_2m_complete_heads(merge_2m_source_pages(old(krnl).allc_4k_mp.spec_index(allc_ptr))).len() + ret->SuccessUsize_value == merge_2m_complete_heads(frozen_pages).len()
        },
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
        ret is SuccessUsize && ret->SuccessUsize_value > 0 ==> old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k + 512 == old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_4k
            && old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().quota_2m + 1,
        !(ret is SuccessUsize && ret->SuccessUsize_value > 0) ==> {
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl))
            &&& old(steps).view().len() == entry_steps.len()
        },
        entry_steps.len() <= old(steps).view().len(),
        ret is SuccessUsize && ret->SuccessUsize_value > 0 ==> {
            &&& old(steps).view().len() == entry_steps.len() + ret->SuccessUsize_value - 1
            &&& merge_2m_syscall_trace(old(steps).view().subrange(entry_steps.len() as int, old(steps).view().len() as int), cpu_id, len,
                RetValueType::SuccessUsize { value: (ret->SuccessUsize_value - 1) as usize })
        },
        old(steps).view().len() == entry_steps.len() ==> old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        !(old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is User),
        old(steps).view().len() == entry_steps.len() ==> old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        old(steps).view().len() == entry_steps.len() ==> old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        old(steps).view().len() > entry_steps.len() ==> old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
        old(steps).view().len() > entry_steps.len() ==> old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
        old(steps).view().len() > entry_steps.len() ==> old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, entry_steps) ==> #[trigger] kernel_steps_prefix_unchanged(base, old(steps).view()),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        merge_2m_syscall_ensures(&entry_krnl, final(krnl), frozen_pages, final(steps).view().subrange(entry_steps.len() as int, final(steps).view().len() as int), cpu_id, len, ret),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, entry_steps) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
{
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        let before_trace = steps.view();
        let before_business = steps.snapshot_k();
        let after_business = *krnl;
        let count = if ret is SuccessUsize { ret->SuccessUsize_value } else { 0usize };
        if count > 0 {
            cpu_op_wf_at(before_business.cpu_op.view().view(), before_business.cpu_arr, cpu_id); merge_2m_step_pre_from_k(&before_business, cpu_id, thrd_ptr);
            merge_2m_step_from_k(&before_business, &after_business, cpu_id, thrd_ptr);
            steps.end_kernel_step_thread_quota_4k_changed(&*krnl, &*lctx, thrd_ptr);
            merge_2m_recorded_step_implies_extended_trace(before_trace, steps.view(), entry_steps.len() as int,
                before_business, after_business, cpu_id, len, (count - 1) as usize);
        } else {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_unchanged(&*krnl, &*lctx);
            merge_2m_empty_trace_implies_syscall_trace(steps.view().subrange(entry_steps.len() as int, steps.view().len() as int), cpu_id, len, ret);
        }
        merge_2m_result_from_k(&entry_krnl, cpu_id, len, ret);
        no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx);
    }
}

/// `merge_2m(len)`: turn up to `len` groups of 512 free 4K pages of the running thread's container that form whole 2M pages into
/// free 2M pages, trading 512 4K quota of the thread for one 2M quota per page. Success returns the number merged and records one
/// step per merged page (`merge_2m_syscall_trace`); any other result records no step. The result satisfies `merge_2m_ret_allowed`
/// of the state at entry.
#[verifier::spinoff_prover]
pub fn syscall_merge_2m(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, len: usize) -> (ret: (RetValueType, Ghost<Set<PagePtr>>))
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        merge_2m_syscall_ensures(old(krnl), final(krnl), ret.1.view(),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, len, ret.0),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
{
    hide(Merge2mScanner::unscanned_pages);
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if len > usize::MAX / 512 {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
            merge_2m_empty_trace_implies_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, len, RetValueType::Error);
            merge_2m_result_from_k(old(krnl), cpu_id, len, RetValueType::Error);
        }
        return (RetValueType::Error, Ghost(Set::<PagePtr>::empty()));
    }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            merge_2m_empty_trace_implies_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, len, RetValueType::CpuIdle);
            merge_2m_result_from_k(old(krnl), cpu_id, len, RetValueType::CpuIdle);
        }
        return (RetValueType::CpuIdle, Ghost(Set::<PagePtr>::empty()));
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    let locked = mmap_4k_lock_current_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Tracked(cpu_lock_perm));
    if locked.is_none() {
        proof {
            merge_2m_empty_trace_implies_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, len, RetValueType::ErrorThreadKilled);
            merge_2m_result_from_k(old(krnl), cpu_id, len, RetValueType::ErrorThreadKilled);
        }
        return (RetValueType::ErrorThreadKilled, Ghost(Set::<PagePtr>::empty()));
    }
    let (_prc_ptr, thrd_ptr, ctn_ptr, alloc_ptr_4k, _pagetable_ptr, quota_4k, Tracked(thread_lock_perm), Tracked(cpu_lock_perm)) = locked.unwrap();
    let ghost mut frozen_pages = Set::<PagePtr>::empty();
    let ret = if quota_4k < 512 * len { RetValueType::ErrorNoQuota }
    else if len == 0 { RetValueType::SuccessUsize { value: 0 } }
    else {
        proof { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); }
        let container_ro = krnl.ctn_mp.borrow_rodata(ctn_ptr);
        let alloc_ptr_2m = container_ro.borrow().allc_ptr_2m;
        assert(krnl.allc_2m_mp.dom().contains(alloc_ptr_2m)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr); };
        let Tracked(source_locks) = freeze_merge_2m_sources(krnl, alloc_ptr_4k, alloc_ptr_2m, Tracked(&mut *lctx));
        proof { frozen_pages = merge_2m_source_pages(krnl.allc_4k_mp.spec_index(alloc_ptr_4k)); }
        merge_2m_sort_sources(krnl, alloc_ptr_4k, Tracked(&*lctx), Tracked(&source_locks));
        let mut scanner = Merge2mScanner::new(krnl, alloc_ptr_4k, Tracked(&*lctx), Tracked(&source_locks.cache), Tracked(&source_locks.pool4k));
        let ghost initial_quota_2m = krnl.thrd_mp.spec_index(thrd_ptr).view().quota_2m;
        let mut m = 0usize;
        let mut available = scanner.next_candidate(krnl, alloc_ptr_4k, Tracked(&*lctx), Tracked(&source_locks.cache), Tracked(&source_locks.pool4k));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            merge_2m_empty_trace_implies_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), cpu_id, len, RetValueType::SuccessUsize { value: 0 });
        }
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
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
                old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
                old(krnl).thrd_mp.dom().contains(thrd_ptr),
                !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
                old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == quota_4k,
                old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
                old(krnl).ctn_mp.dom().contains(ctn_ptr),
                old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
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
            proof { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr); }
            let head = scanner.candidate.head;
            let Tracked(page_locks) = merge_2m_lock_block(krnl, head, Tracked(&mut *lctx));
            merge_2m_commit(krnl, thrd_ptr, alloc_ptr_4k, alloc_ptr_2m, &scanner.candidate, Tracked(&*lctx),
                Tracked(&source_locks.cache), Tracked(&source_locks.pool4k), Tracked(&source_locks.pool2m),
                Tracked(&thread_lock_perm), Tracked(&page_locks), Ghost(scanner));
            merge_2m_unlock_block(krnl, head, Tracked(&mut *lctx), Tracked(page_locks));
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
    };
    syscall_merge_2m_unlock_and_finish(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, len, thrd_ptr, ret, Tracked(thread_lock_perm), Tracked(cpu_lock_perm),
        Ghost(*old(krnl)), Ghost(old(steps).view()), Ghost(frozen_pages), Ghost(quota_4k));
    (ret, Ghost(frozen_pages))
}
}
