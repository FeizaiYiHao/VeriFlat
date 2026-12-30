// Module group: `reclaim_dangling_thread_helpers`, `wake_waiting_reply_caller`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::reclaim_dangling_thread_spec::reclaim_dangling_thread_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::reclaim_dangling_thread_eof::reclaim_dangling_thread_eof;
use super::super::free_4k_page::drain_4k_cache_batch;
#[cfg(verus_keep_ghost)]
use super::wake_waiting_reply_caller_spec::wake_waiting_reply_caller_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::wake_waiting_reply_caller_eof::wake_waiting_reply_caller_eof;

// ---- reclaim_dangling_thread_helpers.rs ----
verus! {
/// With the killed dangling thread `dangling_ptr`, its page `pg_idx`, and the cache on `cpu_id` and quota of the 4K
/// allocator `allc_ptr` of the page's owner `owner` write-held, and that cache not full: removes the dangling thread from
/// the thread map and its containers' thread sets, returns its page through the returned free-list node address to the cache,
/// and grows the quota by one. The returned context is the one right after the thread lock is dropped.
pub(super) fn reclaim_dangling_thread_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, dangling_ptr: RwLockThreadPtr, pg_idx: PageIndex, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, Tracked(dangling_lock_perm): Tracked<LockPerm>, Tracked(page_lock_perm): Tracked<&LockPerm>, Tracked(cache_lock_perm): Tracked<&LockPerm>,
    Tracked(quota_lock_perm): Tracked<Option<&LockPerm>>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (ret: (usize, Ghost<LocalContext>))
    requires
        old(krnl).inv(),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            && old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            && old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            ==> old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& old(krnl).prc_mp.dom().contains(killer_prc_ptr)
            &&& old(krnl).prc_mp.spec_index(killer_prc_ptr).view().state.view() is Running
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(killer_prc_ptr).locking_thread()->Write_lock_id
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& old(krnl).thrd_mp.dom().contains(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
            &&& old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
        },
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(dangling_ptr),
        pg_idx == page_ptr2page_index(dangling_ptr),
        old(krnl).thrd_mp.dom().contains(dangling_ptr),
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().prc_linkedlist_node.is_init(),
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().caller is None,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().callee is None,
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j)]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j) is None,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().quota_4k == 0,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().quota_2m == 0,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().quota_1g == 0,
        old(krnl).thrd_mp.spec_index(dangling_ptr).view().free_quota_pending_empty(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), dangling_ptr, TypedLockMode::Write),
        dangling_lock_perm.state() is WriteLock,
        dangling_lock_perm.thread_id() == old(lctx).thread_id(),
        dangling_lock_perm.token() == old(krnl).thrd_mp.spec_index(dangling_ptr).locking_thread()->Write_lock_id,
        old(krnl).pg_arr.spec_index(pg_idx).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().owning_ctn == owner,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == old(lctx).thread_id(),
        page_lock_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_lock_perm.state() is WriteLock,
        cache_lock_perm.thread_id() == old(lctx).thread_id(),
        cache_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        !(killer_prc_ptr matches Some(p) && old(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner) ==> {
            &&& quota_lock_perm is Some
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_removed(old(lctx), &ret.1.view(), KernelObjId::Thread(dangling_ptr)),
        typed_lock_maps_inserted(&ret.1.view(), final(lctx), KernelObjId::Page(pg_idx), TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write }),
        reclaim_dangling_thread_eof_transition_framing(*old(krnl), *final(krnl), cpu_id, dangling_ptr, owner, allc_ptr, ret.0, killer_prc_ptr),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, thrd_mp: final(krnl).thrd_mp, pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).pg_arr.spec_index(pg_idx).view().locking_thread() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread(),
        final(krnl).allc_4k_mp.dom().contains(allc_ptr),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread(),
        old(krnl).thrd_mp.spec_index(dangling_ptr).locking_thread() is Write,
        old(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(dangling_ptr).view().owning_ctn),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().free_list_node_storage.addr() == ret.0,
        !old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(ret.0),
{
    let ghost entry = *krnl;
    let ghost ctn_ptr = krnl.thrd_mp.spec_index(dangling_ptr).view().owning_ctn;
    let ghost uppers = krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view();
    proof {
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, dangling_ptr); container_objects_wf_implies_map_perms_wf(krnl.ctn_mp); container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        assert(uppers.to_set().subset_of(krnl.ctn_mp.dom()) && !uppers.to_set().contains(ctn_ptr)) by {
            uppers.to_set_ensures(); container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr); container_uppertree_seq_not_self(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr);
        };
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, dangling_ptr); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, dangling_ptr);
        page_ptr_valid_implies_page_index_valid(); page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx);
        kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, owner);
        allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr);
        assert(!krnl.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().contains(dangling_ptr)) by { allocator_4k_free_lists_wf_cache_at(krnl.allc_4k_mp, krnl.pg_arr, allc_ptr, cpu_id, dangling_ptr); };
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        if let Some(killer_prc_ptr) = killer_prc_ptr {
            process_objects_wf_at(krnl.prc_mp, killer_prc_ptr);
            assert(krnl.prc_mp.spec_index(killer_prc_ptr).view().quota_4k + 1 <= usize::MAX) by {
                let killer_ctn_ptr = krnl.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn;
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, killer_prc_ptr);
                container_process_quota_sums_bounded(&*krnl, killer_ctn_ptr, killer_prc_ptr);
                kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, killer_ctn_ptr);
            };
        }
        lctx.enter_kernel_view_release();
    }
    let Tracked(proc_node_perm) = {
        let dangling_mut = krnl.thrd_mp.borrow_mut_typed(dangling_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&dangling_lock_perm));
        dangling_mut.take_proc_node()
    };
    let Tracked(page_perm) = krnl.remove_thread_and_reclaim_4k_page_perm(dangling_ptr, Tracked(proc_node_perm), Tracked(dangling_lock_perm), Tracked(&mut *lctx));
    let ghost removed_lctx = *lctx;
    let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let (cache_node_addr, cache_node_perm) = page_array_retire_kernel_object_4k_to_cache(&mut krnl.pg_arr, pg_idx, Tracked(page_perm), allc_ptr, cpu_id, Tracked(&*lctx), Tracked(page_lock_perm));
    proof { lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx)); }
    krnl.allc_4k_mp.push_cache_page_typed(allc_ptr, cpu_id, cache_node_addr, cache_node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
        Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(cache_lock_perm));
    let to_killer_process = match killer_prc_ptr { Some(killer_prc_ptr) => krnl.prc_mp.borrow_rodata(killer_prc_ptr).borrow().owning_ctn == owner, None => false };
    if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr.unwrap();
        let process = krnl.prc_mp.borrow_mut_typed(killer_prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(killer_process_perm.tracked_unwrap()));
        process.quota_4k = process.quota_4k + 1;
    } else {
        let quota = krnl.allc_4k_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
            Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(quota_lock_perm.tracked_unwrap()));
        quota.value = quota.value + 1;
    }
    proof {
        remove_thread_from_container_sets(&mut krnl.ctn_mp, ctn_ptr, dangling_ptr, uppers, lctx.container_lock_map(), lctx.thread_id());
        assert(reclaim_dangling_thread_eof_transition_framing(entry, *krnl, cpu_id, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr)) by { reveal(reclaim_dangling_thread_eof_transition_framing); };
        reclaim_dangling_thread_eof(entry, *krnl, cpu_id, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
    }
    (cache_node_addr, Ghost(removed_lctx))
}

/// With the cache on `cpu_id` of the 4K allocator `allc_ptr` write-held, drains a batch of it to the global pool under that
/// pool's lock when it is full, which ends the step. Afterwards the cache has room.
pub(super) fn reclaim_dangling_thread_drain_full_cache(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, allc_ptr: RwLockPageAllocatorPtr,
    Tracked(cache_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).wf(),
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_lock_perm.state() is WriteLock,
        cache_lock_perm.thread_id() == old(lctx).thread_id(),
        cache_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        *old(krnl) == (KernelK {
            cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp,
            pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k()
        }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() != ALLOCATOR_MAX_WATERMARK
            ==> final(steps).view() == old(steps).view() && final(steps).snapshot_k() == old(steps).snapshot_k() && *final(krnl) == *old(krnl),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() == ALLOCATOR_MAX_WATERMARK
            ==> final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(krnl)))
            && *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..final(steps).snapshot_k() }),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() == ALLOCATOR_MAX_WATERMARK ==> old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }) ==> final(steps).view() == old(steps).view(),
        *final(krnl) == (KernelK {
            cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp,
            pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..final(steps).snapshot_k()
        }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        old(krnl).cpu_trap_frame.view().view().dom().contains(old(lctx).cpu_id()) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(old(lctx).cpu_id()) && final(krnl).cpu_trap_frame.view().view()[old(lctx).cpu_id()] == old(krnl).cpu_trap_frame.view().view()[old(lctx).cpu_id()],
        final(krnl).cpu_fp.view().view().spec_index(old(lctx).cpu_id() as int) == old(krnl).cpu_fp.view().view().spec_index(old(lctx).cpu_id() as int),
        final(krnl).allc_4k_mp.dom().contains(allc_ptr),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        cache_lock_perm.token() == final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        forall|p: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(p)] old(lctx).page_lock_map().dom().contains(p) && old(krnl).ctn_mp.dom().contains(old(krnl).pg_arr.spec_index(p).view().view().owning_ctn) ==> {
            let owner = old(krnl).pg_arr.spec_index(p).view().view().owning_ctn;
            &&& final(krnl).ctn_mp.dom().contains(owner)
            &&& final(krnl).ctn_mp.spec_index(owner).view_rodata() == old(krnl).ctn_mp.spec_index(owner).view_rodata()
        },
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_threads_unchanged(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx)),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }) ==> held_containers_unchanged(old(steps).snapshot_k().ctn_mp, final(steps).snapshot_k().ctn_mp, old(lctx)),
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }) ==> held_processes_unchanged(old(steps).snapshot_k().prc_mp, final(steps).snapshot_k().prc_mp, old(lctx)),
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }) ==> held_threads_unchanged(old(steps).snapshot_k().thrd_mp, final(steps).snapshot_k().thrd_mp, old(lctx)),
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }) ==> held_cpus_unchanged(old(steps).snapshot_k().cpu_arr, final(steps).snapshot_k().cpu_arr, old(lctx)),
{
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        assert(kernel_steps_prefix_unchanged(steps.view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
    }
    let cache = krnl.allc_4k_mp.borrow_cache_typed(allc_ptr, cpu_id, Ghost(lctx.allocator_cache_4k_lock_map()), Tracked(&*lctx), Tracked(cache_lock_perm));
    if cache.linked_list.len() == ALLOCATOR_MAX_WATERMARK {
        let Tracked(pool_lock_perm) = krnl.wlock_allocator_global_pool_4k(allc_ptr, Tracked(&mut *lctx));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
            if *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }) {
                kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), old(krnl));
            }
        }
        drain_4k_cache_batch(krnl, allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(&cache_lock_perm), Tracked(&pool_lock_perm));
        krnl.wunlock_allocator_global_pool_4k(allc_ptr, Tracked(&mut *lctx), Tracked(pool_lock_perm));
        proof {
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&steps.snapshot_k(), &*krnl);
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(lctx.allocator_global_pool_4k_lock_map() =~= old(lctx).allocator_global_pool_4k_lock_map());
        }
    }
}
} // verus!

// ---- wake_waiting_reply_caller.rs ----
verus! {
/// Schedule the waiting caller that the replying, exiting or killed thread `thrd_ptr` serves on shard `cpu_id` of its
/// container's scheduler with `result`, drop the callee's caller link, call depth and callers record, and release the caller.
pub fn wake_waiting_reply_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, thrd_ptr: RwLockThreadPtr,
    caller_ptr: RwLockThreadPtr, result: RetValueType, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(caller_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == false,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        caller_lock_perm.state() is WriteLock,
        caller_lock_perm.thread_id() == old(lctx).thread_id(),
        caller_lock_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
            old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED) || old(krnl).thrd_mp.spec_index(held_thread).being_killed(),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
            old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is KILLED) || old(krnl).thrd_mp.spec_index(held_thread).being_killed() || held_thread == thrd_ptr,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)]
            old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Thread(caller_ptr)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, sched_mp: final(krnl).sched_mp, ..*old(krnl) }),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)]
            old(krnl).thrd_mp.dom().contains(t) && t != thrd_ptr && t != caller_ptr ==> final(krnl).thrd_mp.spec_index(t) == old(krnl).thrd_mp.spec_index(t),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, call_depth: Ghost(0), ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        final(krnl).thrd_mp.spec_index(caller_ptr).view() == (Thread {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(result),
            sched_linkedlist_node: final(krnl).thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node, ..old(krnl).thrd_mp.spec_index(caller_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        final(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        final(krnl).sched_mp.dom() == old(krnl).sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger final(krnl).sched_mp.spec_index(s)] old(krnl).sched_mp.dom().contains(s) ==>
            scheduler_shards_of(final(krnl).sched_mp.spec_index(s)) == if s == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr {
                scheduler_shards_of(old(krnl).sched_mp.spec_index(s)).update(cpu_id as int, scheduler_shards_of(old(krnl).sched_mp.spec_index(s))[cpu_id as int].push(caller_ptr))
            } else { scheduler_shards_of(old(krnl).sched_mp.spec_index(s)) },
{
    proof {
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr); container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, ctn_ptr);
        thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, caller_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_held_in_dom(lctx.thread_lock_map(), lctx.thread_id());
    }
    let sched_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().sched_ptr;
    let Tracked(scheduler_lock_perm) = krnl.wlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx));
    let ghost pre = *krnl;
    proof {
        thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, sched_ptr, cpu_id, caller_ptr);
        scheduler_queue_len_bounded(&*krnl, sched_ptr, cpu_id);
    }
    {
        let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
        thread_mut.release_caller();
    }
    proof {
        assert(krnl.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())) by { reveal(LockedMap::typed_lock_map_aligned); };
    }
    let ghost old_caller_lock_id = krnl.thrd_mp.lock_id_by_key(caller_ptr);
    let (node_addr, node_perm) = {
        let caller_mut = krnl.thrd_mp.borrow_mut_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
        caller_mut.waiting_reply_to_scheduled(caller_ptr, cpu_id, result)
    };
    scheduler_map_enqueue_scheduled_thread(&mut krnl.sched_mp, sched_ptr, cpu_id, caller_ptr, node_addr, node_perm, Tracked(&*lctx), Tracked(&scheduler_lock_perm));
    proof {
        lctx.enter_kernel_view_release();
        lctx.update_lock_id(KernelObjId::Thread(caller_ptr), old_caller_lock_id, krnl.thrd_mp.lock_id_by_key(caller_ptr));
        assert(wake_waiting_reply_caller_eof_transition_framing(pre, *krnl, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result)) by { reveal(wake_waiting_reply_caller_eof_transition_framing); };
        wake_waiting_reply_caller_eof(pre, *krnl, thrd_ptr, caller_ptr, sched_ptr, cpu_id, result);
    }
    krnl.wunlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx), Tracked(scheduler_lock_perm));
    krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_lock_perm));
    proof {
        assert(lctx.scheduler_lock_map() =~= old(lctx).scheduler_lock_map());
        assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map().remove(caller_ptr));
    }
}
} // verus!
