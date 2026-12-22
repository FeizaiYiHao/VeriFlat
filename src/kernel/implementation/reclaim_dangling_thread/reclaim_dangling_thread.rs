use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::reclaim_dangling_thread_eof::reclaim_dangling_thread_eof_fields;
use super::reclaim_dangling_thread_helpers::{reclaim_dangling_thread_commit, reclaim_dangling_thread_drain_full_cache};

verus! {
/// Reclaim the write-held killed dangling thread `dangling_ptr`: take its page, the 4K allocator cache on `cpu_id` of the page's owner
/// (draining it first when full, which ends the step), and that allocator's quota; then remove the dangling thread from the thread
/// map and its containers' thread sets, return its page to the cache, grow the quota by one, and release those locks.
/// The caller ends the reclaim step.
pub fn reclaim_dangling_thread(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, dangling_ptr: RwLockThreadPtr,
    Tracked(dangling_lock_perm): Tracked<LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
)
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
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k() == *old(krnl),
        killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)),
        old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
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
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Thread(dangling_ptr)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).view() == old(steps).view(),
        kernel_dangling_thread_reclaimed_fields(&final(steps).snapshot_k(), final(krnl), dangling_ptr, killer_prc_ptr),
        forall|j: int| #![trigger final(steps).snapshot_k().thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j)]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> final(steps).snapshot_k().thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view().spec_index(j) is None,
        final(krnl).cpu_arr == final(steps).snapshot_k().cpu_arr,
        final(krnl).cpu_op == final(steps).snapshot_k().cpu_op,
        final(krnl).cpu_trap_frame == final(steps).snapshot_k().cpu_trap_frame,
        final(krnl).cpu_fp == final(steps).snapshot_k().cpu_fp,
        final(krnl).prc_mp.dom() == final(steps).snapshot_k().prc_mp.dom(),
        killer_prc_ptr is None ==> final(krnl).prc_mp == final(steps).snapshot_k().prc_mp,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            let a = final(steps).snapshot_k().prc_mp.spec_index(killer_prc_ptr);
            let b = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.unchanged_except(&final(steps).snapshot_k().prc_mp, killer_prc_ptr)
            &&& b.view() == (Process { quota_4k: (a.view().quota_4k + if final(steps).snapshot_k().ctn_mp.spec_index(a.view_rodata().view().owning_ctn).view().owned_pgs.view().contains(dangling_ptr) { 1int } else { 0int }) as usize, ..a.view() })
            &&& a.view().quota_4k <= b.view().quota_4k
            &&& b.view_lock() == a.view_lock()
            &&& b.is_init() == a.is_init()
            &&& b.control() == a.control()
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost() == a.view_ghost()
            &&& b.locking_thread() == a.locking_thread()
            &&& b.being_killed() == a.being_killed()
            &&& b.killer_info() == a.killer_info()
        },
        final(krnl).thrd_mp.dom() == final(steps).snapshot_k().thrd_mp.dom().remove(dangling_ptr),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)]
            final(krnl).thrd_mp.dom().contains(t) ==> final(krnl).thrd_mp.spec_index(t) == final(steps).snapshot_k().thrd_mp.spec_index(t),
        final(krnl).ctn_mp.dom() == final(steps).snapshot_k().ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] final(krnl).ctn_mp.dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.spec_index(c).view() == final(steps).snapshot_k().ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == final(steps).snapshot_k().ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == final(steps).snapshot_k().ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == final(steps).snapshot_k().ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == final(steps).snapshot_k().ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_ghost().subtree_set == final(steps).snapshot_k().ctn_mp.spec_index(c).view_ghost().subtree_set
            &&& final(krnl).ctn_mp.spec_index(c).view_ghost().owned_prcs == final(steps).snapshot_k().ctn_mp.spec_index(c).view_ghost().owned_prcs
        },
        held_containers_unchanged(old(krnl).ctn_mp, final(steps).snapshot_k().ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(steps).snapshot_k().prc_mp, old(lctx)),
        held_threads_unchanged(old(krnl).thrd_mp, final(steps).snapshot_k().thrd_mp, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(steps).snapshot_k().cpu_arr, old(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![dangling_ptr]),
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        old(krnl).cpu_trap_frame.view().view().dom().contains(old(lctx).cpu_id()) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(old(lctx).cpu_id()) && final(krnl).cpu_trap_frame.view().view()[old(lctx).cpu_id()] == old(krnl).cpu_trap_frame.view().view()[old(lctx).cpu_id()],
        final(krnl).cpu_fp.view().view().spec_index(old(lctx).cpu_id() as int) == old(krnl).cpu_fp.view().view().spec_index(old(lctx).cpu_id() as int),
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        thread_objects_wf_at(krnl.thrd_mp, dangling_ptr); page_ptr_valid_implies_page_index_valid();
        assert(page_ptr_valid(dangling_ptr) && krnl.pg_arr.spec_index(page_ptr2page_index(dangling_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread })) by { thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, dangling_ptr); };
    }
    let pg_idx = page_ptr2page_index(dangling_ptr);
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
    reclaim_dangling_thread_drain_full_cache(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, allc_ptr, Tracked(&cache_lock_perm));
    proof {
        assert(krnl.ctn_mp.dom().contains(owner) && krnl.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr) by {
            container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx);
        };
        assert(krnl.allc_4k_mp.spec_index(allc_ptr).wf()) by { allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr); };
    }
    proof {
        if let Some(killer_prc_ptr) = killer_prc_ptr {
            process_objects_wf_at(krnl.prc_mp, killer_prc_ptr); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
            assert(krnl.cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()) by { reveal(held_cpus_unchanged); };
        }
    }
    let to_killer_process = match killer_prc_ptr { Some(killer_prc_ptr) => krnl.prc_mp.borrow_rodata(killer_prc_ptr).borrow().owning_ctn == owner, None => false };
    let Tracked(quota_lock_perm) = if !to_killer_process {
        let Tracked(perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
        Tracked(Some(perm))
    } else {
        Tracked(None)
    };
    let ghost start = steps.snapshot_k();
    let ghost entry = *krnl;
    proof {
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp);
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&start, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    let tracked quota_perm_ref = if to_killer_process { None } else { Some(quota_lock_perm.tracked_borrow()) };
    let (cache_node_addr, _removed_lctx) = reclaim_dangling_thread_commit(krnl, Tracked(&mut *lctx), cpu_id, dangling_ptr, pg_idx, owner, allc_ptr, Tracked(dangling_lock_perm),
        Tracked(&page_lock_perm), Tracked(&cache_lock_perm), Tracked(quota_perm_ref), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost mid = *krnl;
    if !to_killer_process { krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_lock_perm.tracked_unwrap())); }
    krnl.wunlock_allocator_cache_4k(allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        reclaim_dangling_thread_eof_fields(start, entry, mid, *krnl, cpu_id, dangling_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr);
        assert(lctx.page_lock_map() =~= old(lctx).page_lock_map());
        assert(killed_thread_reclaim_lock_context(*krnl, *lctx)) by { thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, old(lctx).cpu_id()); };
    }
}
} // verus!
