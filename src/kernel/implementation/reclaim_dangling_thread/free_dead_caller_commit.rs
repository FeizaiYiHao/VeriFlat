use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::free_dead_caller_spec::free_dead_caller_commit_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::free_dead_caller_eof::{free_dead_caller_commit_eof, free_dead_caller_commit_eof_fields};

verus! {
/// With the locks of `lock_dead_thread_page` held: the held thread `holder_ptr` (running, a marked killed thread, or the kill's waiting
/// victim) drops its dead caller `dead_ptr` and its call depth, and the dead thread is freed: it leaves the thread map and its
/// containers' thread sets, its page goes to the cache, and the quota grows by one (or the killer's process gains it). Ends in the
/// release phase with the holder's lock id updated (a waiting holder's rank moves to depth 0) and the dead thread's lock gone; the page,
/// cache, and quota stay held. Returns the free-list node address of the page. A waiting holder, the kill's victim, leaves the kernel
/// invariant to its caller, which makes it dangling in the same section.
pub fn free_dead_caller_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, holder_ptr: RwLockThreadPtr, dead_ptr: RwLockThreadPtr, pg_idx: PageIndex,
    owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, Tracked(holder_lock_perm): Tracked<&LockPerm>, Tracked(dead_lock_perm): Tracked<LockPerm>,
    Tracked(page_lock_perm): Tracked<&LockPerm>, Tracked(cache_lock_perm): Tracked<&LockPerm>, Tracked(quota_lock_perm): Tracked<Option<&LockPerm>>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (cache_node_addr: usize)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
            let state = old(krnl).thrd_mp.spec_index(t).view().state;
            &&& t == holder_ptr || t == dead_ptr || state is RUNNING || state is KILLED || old(krnl).thrd_mp.spec_index(t).being_killed() || state is WAITING_REPLY
            &&& !(state.is_endpoint_waiting() || (state is DANGLING && t != dead_ptr) || state is IPC_TRANSIT || state is SCHEDULED || state is ZOMBIE)
        },
        old(krnl).thrd_mp.dom().contains(holder_ptr),
        old(krnl).thrd_mp.spec_index(holder_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(holder_ptr).view().state is KILLED
            || old(krnl).thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(holder_ptr).view().caller == Some(dead_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), holder_ptr, TypedLockMode::Write),
        holder_lock_perm.state() is WriteLock,
        holder_lock_perm.thread_id() == old(lctx).thread_id(),
        holder_lock_perm.token() == old(krnl).thrd_mp.spec_index(holder_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(dead_ptr),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().state is DANGLING,
        old(krnl).thrd_mp.spec_index(dead_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(dead_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(dead_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(dead_ptr).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), dead_ptr, TypedLockMode::Write),
        dead_lock_perm.state() is WriteLock,
        dead_lock_perm.thread_id() == old(lctx).thread_id(),
        dead_lock_perm.token() == old(krnl).thrd_mp.spec_index(dead_ptr).locking_thread()->Write_lock_id,
        pg_idx == page_ptr2page_index(dead_ptr),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().owning_ctn == owner,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == old(lctx).thread_id(),
        page_lock_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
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
        killer_prc_ptr matches Some(p) ==> {
            &&& old(krnl).prc_mp.dom().contains(p)
            &&& !old(krnl).prc_mp.spec_index(p).view().zombie
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), p, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(p).locking_thread()->Write_lock_id
        },
    ensures
        !(old(krnl).thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY) ==> final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Release,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        free_dead_caller_commit_eof_transition_framing(*old(krnl), *final(krnl), cpu_id, holder_ptr, dead_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().free_list_node_storage.addr() == cache_node_addr,
        !old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(cache_node_addr),
        final(krnl).pg_arr.spec_index(pg_idx).view().locking_thread() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread(),
        final(krnl).allc_4k_mp.dom().contains(allc_ptr),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread(),
        page_array_wf(final(krnl).pg_arr),
        container_objects_wf(final(krnl).ctn_mp),
        final(krnl).prc_mp.perms_wf(),
        final(krnl).thrd_mp.perms_wf(),
        final(krnl).allc_4k_mp.perms_wf(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).wf(),
        kernel_dead_caller_freed_fields(old(krnl), final(krnl), holder_ptr, dead_ptr, killer_prc_ptr),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(dead_ptr)
            .insert(holder_ptr, TypedHeldLock { lock_id: final(krnl).thrd_mp.lock_id_by_key(holder_ptr), mode: TypedLockMode::Write }),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().insert(pg_idx, TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write }),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map(),
        final(lctx).allocator_quota_4k_lock_map() == old(lctx).allocator_quota_4k_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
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
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        !(old(krnl).thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY) ==> final(krnl).thrd_mp.lock_id_by_key(holder_ptr) == old(krnl).thrd_mp.lock_id_by_key(holder_ptr),
        final(krnl).thrd_mp.spec_index(holder_ptr).is_init() == old(krnl).thrd_mp.spec_index(holder_ptr).is_init(),
        killer_prc_ptr matches Some(p) ==> final(krnl).prc_mp.spec_index(p).is_init() == old(krnl).prc_mp.spec_index(p).is_init(),
{
    let ghost entry = *krnl;
    let ghost ctn_ptr = krnl.thrd_mp.spec_index(dead_ptr).view().owning_ctn;
    let ghost uppers = krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view();
    proof {
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, dead_ptr); container_objects_wf_implies_map_perms_wf(krnl.ctn_mp); container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        assert(uppers.to_set().subset_of(krnl.ctn_mp.dom()) && !uppers.to_set().contains(ctn_ptr)) by {
            uppers.to_set_ensures(); container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr); container_uppertree_seq_not_self(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr);
        };
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, holder_ptr);
        thread_objects_wf_at(krnl.thrd_mp, dead_ptr); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, dead_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, holder_ptr);
        assert(page_ptr_valid(dead_ptr) && krnl.pg_arr.spec_index(pg_idx).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread })) by {
            thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, dead_ptr);
        };
        page_ptr_valid_implies_page_index_valid(); page_array_wf_implies_page_array_inv(krnl.pg_arr); page_array_wf_at(krnl.pg_arr, pg_idx);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), dead_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), holder_ptr);
        assert(krnl.allc_4k_mp.dom().contains(allc_ptr)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, owner); };
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp);
        kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, owner);
        allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr);
        assert(!krnl.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().contains(dead_ptr)) by { allocator_4k_free_lists_wf_cache_at(krnl.allc_4k_mp, krnl.pg_arr, allc_ptr, cpu_id, dead_ptr); };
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
        if lctx.lock_phase() is Acquire { lctx.enter_kernel_view_release(); }
    }
    let ghost old_holder_lock_id = krnl.thrd_mp.lock_id_by_key(holder_ptr);
    {
        let holder_mut = krnl.thrd_mp.borrow_mut_typed(holder_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(holder_lock_perm));
        holder_mut.release_caller();
    }
    proof { lctx.update_lock_id(KernelObjId::Thread(holder_ptr), old_holder_lock_id, krnl.thrd_mp.lock_id_by_key(holder_ptr)); }
    let Tracked(proc_node_perm) = {
        let dead_mut = krnl.thrd_mp.borrow_mut_typed(dead_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&dead_lock_perm));
        dead_mut.take_dangling_proc_node()
    };
    let Tracked(page_perm) = krnl.remove_thread_and_reclaim_4k_page_perm(dead_ptr, Tracked(proc_node_perm), Tracked(dead_lock_perm), Tracked(&mut *lctx));
    let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let (cache_node_addr, cache_node_perm) = page_array_retire_kernel_object_4k_to_cache(&mut krnl.pg_arr, pg_idx, Tracked(page_perm), allc_ptr, cpu_id, Tracked(&*lctx), Tracked(page_lock_perm));
    proof { lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx)); }
    krnl.allc_4k_mp.push_cache_page_typed(allc_ptr, cpu_id, cache_node_addr, cache_node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
        Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(cache_lock_perm));
    free_dead_caller_commit_return_quota(krnl, Tracked(&*lctx), owner, allc_ptr, Tracked(quota_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
    proof {
        remove_thread_from_container_sets(&mut krnl.ctn_mp, ctn_ptr, dead_ptr, uppers, lctx.container_lock_map(), lctx.thread_id());
        assert(free_dead_caller_commit_eof_transition_framing(entry, *krnl, cpu_id, holder_ptr, dead_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr)) by {
            reveal(free_dead_caller_commit_eof_transition_framing);
        };
        assert(krnl.thrd_mp.spec_index(holder_ptr).is_init() == entry.thrd_mp.spec_index(holder_ptr).is_init()
            && (killer_prc_ptr matches Some(p) ==> krnl.prc_mp.spec_index(p).is_init() == entry.prc_mp.spec_index(p).is_init())) by { reveal(free_dead_caller_commit_eof_transition_framing); };
        free_dead_caller_commit_eof_fields(entry, *krnl, cpu_id, holder_ptr, dead_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
        if !(entry.thrd_mp.spec_index(holder_ptr).view().state is WAITING_REPLY) {
            free_dead_caller_commit_eof(entry, *krnl, cpu_id, holder_ptr, dead_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
        }
    }
    cache_node_addr
}

/// The freed page's quota goes to the killer's process `killer_prc_ptr` when that process belongs to the page's owner `owner`,
/// else to the owner's 4K allocator quota at `allc_ptr`.
#[inline(always)]
fn free_dead_caller_commit_return_quota(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&LocalContext>, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
    Tracked(quota_lock_perm): Tracked<Option<&LockPerm>>, killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
)
    requires
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.is_init(),
        old(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        old(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        killer_prc_ptr matches Some(p) ==> {
            &&& old(krnl).prc_mp.dom().contains(p)
            &&& old(krnl).prc_mp.spec_index(p).is_init()
            &&& old(krnl).prc_mp.view().spec_index(p).is_init()
            &&& old(krnl).prc_mp.view().spec_index(p).addr() == p
            &&& old(krnl).prc_mp.spec_index(p).view().quota_4k + 1 <= usize::MAX
            &&& typed_lock_map_contains_mode(lctx.process_lock_map(), p, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == lctx.thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(p).locking_thread()->Write_lock_id
        },
        !(killer_prc_ptr matches Some(p) && old(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner) ==> {
            &&& quota_lock_perm is Some
            &&& old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value + 1 <= usize::MAX
            &&& typed_lock_map_contains_mode(lctx.allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == lctx.thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
    ensures
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.perms_wf(),
        final(krnl).prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        if killer_prc_ptr matches Some(p) && old(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner {
            let killer_prc_ptr = killer_prc_ptr->Some_0;
            let before = old(krnl).prc_mp.spec_index(killer_prc_ptr);
            let after = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom()
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, killer_prc_ptr)
            &&& after.view() == (Process { quota_4k: (before.view().quota_4k + 1) as usize, ..before.view() })
            &&& after.view_lock() == before.view_lock()
            &&& after.control() == before.control()
            &&& after.is_init()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == before.view_ghost()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.being_killed() == before.being_killed()
            &&& after.killer_info() == before.killer_info()
        } else { final(krnl).prc_mp == old(krnl).prc_mp },
        final(krnl).allc_4k_mp.perms_wf(),
        final(krnl).allc_4k_mp.dom() == old(krnl).allc_4k_mp.dom(),
        final(krnl).allc_4k_mp.unchanged_except(&old(krnl).allc_4k_mp, allc_ptr),
        final(krnl).allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id()),
        final(krnl).allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id()),
        final(krnl).allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id()),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches,
        final(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool == old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool,
        final(krnl).allc_4k_mp.spec_index(allc_ptr).owning_ctn == old(krnl).allc_4k_mp.spec_index(allc_ptr).owning_ctn,
        final(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs == old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs,
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value
            + if killer_prc_ptr matches Some(p) && old(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner { 0int } else { 1int },
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view() == (AllocatorQuota { value: final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value, ..old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view() }),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.is_init() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.is_init(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view_rodata() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view_rodata(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view_ghost() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view_ghost(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.being_killed() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.being_killed(),
{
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
}
} // verus!
