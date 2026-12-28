use vstd::prelude::*;
use crate::*;
use super::reclaim_dangling_thread_helpers::reclaim_dangling_thread_drain_full_cache;
use super::free_dead_caller_commit::free_dead_caller_commit;

verus! {
/// Lock what freeing the held dead thread `dead_ptr` needs, in the acquire phase: its page, the 4K allocator cache on `cpu_id` of the
/// page's owner (draining it first when full: that boundary records the locks taken since the last snapshot as one step), and,
/// unless the killer's process `killer_prc_ptr` takes the refund, that allocator's quota. Returns the page index, the owner, its 4K allocator, whether the killer's process takes the refund,
/// and the three locks.
pub fn lock_dead_thread_page(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, dead_ptr: RwLockThreadPtr,
    killer_prc_ptr: Option<RwLockProcessPtr>,
) -> (ret: (PageIndex, RwLockContainerPtr, RwLockPageAllocatorPtr, bool, Tracked<LockPerm>, Tracked<LockPerm>, Tracked<Option<LockPerm>>))
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        *old(krnl) == (KernelK {
            cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp,
            ..old(steps).snapshot_k()
        }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        dead_caller_free_lock_context(*old(krnl), *old(lctx), dead_ptr),
        old(krnl).thrd_mp.dom().contains(dead_ptr),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().state is DANGLING,
        !old(steps).snapshot_k().thrd_mp.spec_index(dead_ptr).locked(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), dead_ptr, TypedLockMode::Write),
        killer_prc_ptr matches Some(p) ==> old(krnl).prc_mp.dom().contains(p) && typed_lock_map_contains_mode(old(lctx).process_lock_map(), p, TypedLockMode::Write),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).view() == old(steps).view() || final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
        final(steps).view() == old(steps).view() ==> final(steps).snapshot_k() == old(steps).snapshot_k(),
        final(steps).view() != old(steps).view() ==> old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        held_threads_unchanged(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        *final(krnl) == (KernelK {
            cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp,
            pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..final(steps).snapshot_k()
        }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view().spec_index(cpu_id as int) == old(krnl).cpu_fp.view().view().spec_index(cpu_id as int),
        final(steps).view() == old(steps).view() ==> *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(steps).view() == old(steps).view() ==> kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
        final(steps).view() != old(steps).view() ==> *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..final(steps).snapshot_k() }),
        final(steps).view() != old(steps).view() ==> held_threads_unchanged(old(krnl).thrd_mp, final(steps).snapshot_k().thrd_mp, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_processes_unchanged(old(krnl).prc_mp, final(steps).snapshot_k().prc_mp, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_containers_unchanged(old(krnl).ctn_mp, final(steps).snapshot_k().ctn_mp, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_cpus_unchanged(old(krnl).cpu_arr, final(steps).snapshot_k().cpu_arr, old(lctx)),
        ret.0 == page_ptr2page_index(dead_ptr),
        final(krnl).pg_arr.spec_index(ret.0).view().view().owning_ctn == ret.1,
        final(krnl).ctn_mp.dom().contains(ret.1),
        final(krnl).ctn_mp.spec_index(ret.1).view_rodata().view().allc_ptr_4k == ret.2,
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), ret.0, TypedLockMode::Write),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().insert(ret.0, final(lctx).page_lock_map()[ret.0]),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map().insert((ret.2, cpu_id), final(lctx).allocator_cache_4k_lock_map()[(ret.2, cpu_id)]),
        final(lctx).allocator_quota_4k_lock_map() == if ret.6.view() is Some {
            old(lctx).allocator_quota_4k_lock_map().insert(ret.2, final(lctx).allocator_quota_4k_lock_map()[ret.2])
        } else { old(lctx).allocator_quota_4k_lock_map() },
        typed_lock_map_contains_mode(final(lctx).allocator_cache_4k_lock_map(), (ret.2, cpu_id), TypedLockMode::Write),
        final(krnl).allc_4k_mp.spec_index(ret.2).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        ret.3 == (killer_prc_ptr matches Some(p) && final(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == ret.1),
        (ret.6.view() is Some) == !ret.3,
        ret.6.view() is Some ==> typed_lock_map_contains_mode(final(lctx).allocator_quota_4k_lock_map(), ret.2, TypedLockMode::Write),
        index_valid(NUM_PAGES, ret.0),
        final(krnl).allc_4k_mp.dom().contains(ret.2),
        ret.4.view().state() is WriteLock,
        ret.4.view().thread_id() == old(lctx).thread_id(),
        ret.4.view().token() == final(krnl).pg_arr.spec_index(ret.0).view().locking_thread()->Write_lock_id,
        ret.5.view().state() is WriteLock,
        ret.5.view().thread_id() == old(lctx).thread_id(),
        ret.5.view().token() == final(krnl).allc_4k_mp.spec_index(ret.2).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        ret.6.view() is Some ==> {
            &&& ret.6.view()->Some_0.state() is WriteLock
            &&& ret.6.view()->Some_0.thread_id() == old(lctx).thread_id()
            &&& ret.6.view()->Some_0.token() == final(krnl).allc_4k_mp.spec_index(ret.2).quota.locking_thread()->Write_lock_id
        },
{
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        thread_objects_wf_at(krnl.thrd_mp, dead_ptr); page_ptr_valid_implies_page_index_valid();
        assert(page_ptr_valid(dead_ptr) && krnl.pg_arr.spec_index(page_ptr2page_index(dead_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread })) by { thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, dead_ptr); };
    }
    let pg_idx = page_ptr2page_index(dead_ptr);
    proof { assert(krnl.pg_arr.lock_id_by_index(pg_idx).major == ALLOCATED_PAGE_MAJOR) by { page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx); }; }
    let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
    let owner = krnl.pg_arr.borrow_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm)).owning_ctn;
    proof { assert(krnl.ctn_mp.dom().contains(owner)) by { container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); }; container_objects_wf_at(krnl.ctn_mp, owner); }
    let allc_ptr = krnl.ctn_mp.borrow_rodata(owner).borrow().allc_ptr_4k;
    proof { assert(krnl.allc_4k_mp.dom().contains(allc_ptr)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, owner); }; }
    let Tracked(cache_lock_perm) = krnl.wlock_allocator_cache_4k(allc_ptr, cpu_id, Tracked(&mut *lctx));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    let ghost drain_k = *krnl;
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &drain_k)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &drain_k)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    reclaim_dangling_thread_drain_full_cache(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, allc_ptr, Tracked(&cache_lock_perm));
    proof {
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &drain_k);
        if drain_k.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() == ALLOCATOR_MAX_WATERMARK {
            assert(steps.view().len() == old(steps).view().len() + 1) by {
                old(krnl).thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), old(lctx).thread_id(), dead_ptr);
                kernel_thread_unlocked_then_wlocked_implies_u_neq(&old(steps).snapshot_k(), old(krnl), dead_ptr, old(lctx).thread_id());
            };
        }
        assert(krnl.ctn_mp.dom().contains(owner) && krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr) by { container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); };
        if let Some(killer_prc_ptr) = killer_prc_ptr { process_objects_wf_at(krnl.prc_mp, killer_prc_ptr); }
    }
    let to_killer_process = match killer_prc_ptr { Some(killer_prc_ptr) => krnl.prc_mp.borrow_rodata(killer_prc_ptr).borrow().owning_ctn == owner, None => false };
    let Tracked(quota_lock_perm) = if !to_killer_process {
        let Tracked(perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
        Tracked(Some(perm))
    } else {
        Tracked(None)
    };
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        if steps.view() == old(steps).view() {
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
    }
    (pg_idx, owner, allc_ptr, to_killer_process, Tracked(page_lock_perm), Tracked(cache_lock_perm), Tracked(quota_lock_perm))
}

/// The reply side: the held thread `holder_ptr` (running, or a marked killed thread) cuts and frees its held dead caller `dead_ptr` in
/// its section (`lock_dead_thread_page`, `free_dead_caller_commit`, then the page, cache, and quota are unlocked); the holder stays
/// write-held and the caller ends the step.
pub fn free_dead_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, holder_ptr: RwLockThreadPtr,
    dead_ptr: RwLockThreadPtr, Tracked(holder_lock_perm): Tracked<&LockPerm>, Tracked(dead_lock_perm): Tracked<LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (entry: Ghost<KernelK>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        *old(krnl) == (KernelK {
            cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp,
            ..old(steps).snapshot_k()
        }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        dead_caller_free_lock_context(*old(krnl), *old(lctx), dead_ptr),
        old(krnl).thrd_mp.dom().contains(holder_ptr),
        old(krnl).thrd_mp.spec_index(holder_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(holder_ptr).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(holder_ptr).view().caller == Some(dead_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), holder_ptr, TypedLockMode::Write),
        holder_lock_perm.state() is WriteLock,
        holder_lock_perm.thread_id() == old(lctx).thread_id(),
        holder_lock_perm.token() == old(krnl).thrd_mp.spec_index(holder_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(dead_ptr),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().state is DANGLING,
        !old(steps).snapshot_k().thrd_mp.spec_index(dead_ptr).locked(),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(dead_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(dead_ptr).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), dead_ptr, TypedLockMode::Write),
        dead_lock_perm.state() is WriteLock,
        dead_lock_perm.thread_id() == old(lctx).thread_id(),
        dead_lock_perm.token() == old(krnl).thrd_mp.spec_index(dead_ptr).locking_thread()->Write_lock_id,
        killer_prc_ptr matches Some(p) ==> {
            &&& old(krnl).prc_mp.dom().contains(p)
            &&& !old(krnl).prc_mp.spec_index(p).view().zombie
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), p, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(p).locking_thread()->Write_lock_id
        },
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Release,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).view() == old(steps).view() || final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl))),
        final(steps).view() != old(steps).view() ==> old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(steps).view() == old(steps).view() ==> final(steps).snapshot_k() == old(steps).snapshot_k() && entry.view() == (KernelK { pg_arr: entry.view().pg_arr, allc_4k_mp: entry.view().allc_4k_mp, ..*old(krnl) }),
        final(steps).view() != old(steps).view() ==> entry.view() == (KernelK { pg_arr: entry.view().pg_arr, allc_4k_mp: entry.view().allc_4k_mp, ..final(steps).snapshot_k() }),
        final(steps).view() == old(steps).view() ==> kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &entry.view()),
        kernel_dead_caller_freed_fields(&entry.view(), final(krnl), holder_ptr, dead_ptr, killer_prc_ptr),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view().spec_index(cpu_id as int) == old(krnl).cpu_fp.view().view().spec_index(cpu_id as int),
        entry.view().inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), &entry.view()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), &entry.view()),
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Thread(dead_ptr)),
        final(krnl).thrd_mp.lock_id_by_key(holder_ptr) == old(krnl).thrd_mp.lock_id_by_key(holder_ptr),
        held_containers_unchanged(old(krnl).ctn_mp, entry.view().ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, entry.view().prc_mp, old(lctx)),
        held_threads_unchanged(old(krnl).thrd_mp, entry.view().thrd_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, entry.view().cpu_arr, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_containers_unchanged(old(krnl).ctn_mp, final(steps).snapshot_k().ctn_mp, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_processes_unchanged(old(krnl).prc_mp, final(steps).snapshot_k().prc_mp, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_threads_unchanged(old(krnl).thrd_mp, final(steps).snapshot_k().thrd_mp, old(lctx)),
        final(steps).view() != old(steps).view() ==> held_cpus_unchanged(old(krnl).cpu_arr, final(steps).snapshot_k().cpu_arr, old(lctx)),
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); krnl.thrd_mp.perms_wf_implies_lock_id_by_key_at(holder_ptr); }
    let (pg_idx, owner, allc_ptr, to_killer_process, Tracked(page_lock_perm), Tracked(cache_lock_perm), Tracked(quota_lock_perm)) =
        lock_dead_thread_page(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, dead_ptr, killer_prc_ptr);
    let ghost entry = *krnl;
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); krnl.thrd_mp.perms_wf_implies_lock_id_by_key_at(holder_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), holder_ptr);
    }
    let tracked quota_perm_ref = if to_killer_process { None } else { Some(quota_lock_perm.tracked_borrow()) };
    let _cache_node_addr = free_dead_caller_commit(krnl, Tracked(&mut *lctx), cpu_id, holder_ptr, dead_ptr, pg_idx, owner, allc_ptr, Tracked(holder_lock_perm),
        Tracked(dead_lock_perm), Tracked(&page_lock_perm), Tracked(&cache_lock_perm), Tracked(quota_perm_ref), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost mid = *krnl;
    if !to_killer_process { krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_lock_perm.tracked_unwrap())); }
    krnl.wunlock_allocator_cache_4k(allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_dead_caller_freed_fields(&entry, &*krnl, holder_ptr, dead_ptr, killer_prc_ptr)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        assert(lctx.page_lock_map() =~= old(lctx).page_lock_map());
        assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map().remove(dead_ptr));
    }
    Ghost(entry)
}
} // verus!
