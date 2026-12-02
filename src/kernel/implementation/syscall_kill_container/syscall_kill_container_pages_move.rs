use vstd::prelude::*;
use crate::*;
use super::super::syscall_kill_process::syscall_kill_process_spec::KillTraceCtx;
#[cfg(feature = "split-crates")]
use veriflat_alloc_page::free_4k_page::kill_container_move_free_page_4k::kill_container_move_free_page_4k;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::free_4k_page::kill_container_move_free_page_4k::kill_container_move_free_page_4k;
#[cfg(feature = "split-crates")]
use veriflat_alloc_page::allocate_free_2m_page::kill_container_move_free_page_2m::kill_container_move_free_page_2m;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::allocate_free_2m_page::kill_container_move_free_page_2m::kill_container_move_free_page_2m;
#[cfg(feature = "split-crates")]
use veriflat_alloc_page::allocate_free_1g_page::kill_container_move_free_page_1g::kill_container_move_free_page_1g;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::allocate_free_1g_page::kill_container_move_free_page_1g::kill_container_move_free_page_1g;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_trace::kill_container_trace_push;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_pages_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_pages_trace::*;

#[cfg(verus_keep_ghost)]
use crate::kernel::{other_threads_holdings_kept, step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept};

verus! {
/// Move every page in the global pool of the marked container's 4K allocator `a4` to the global pool of the killer's
/// container's 4K allocator together with one page of 4K quota, one container kill step per page.
pub(crate) fn kill_container_pages_move_4k(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, a4: RwLockPageAllocatorPtr, o4: RwLockPageAllocatorPtr,
    a2: RwLockPageAllocatorPtr, o2: RwLockPageAllocatorPtr, a1: RwLockPageAllocatorPtr, o1: RwLockPageAllocatorPtr, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(container_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>,
    Tracked(caches_4k): Tracked<&Map<CpuId, LockPerm>>, Tracked(caches_2m): Tracked<&Map<CpuId, LockPerm>>, Tracked(pools_4k): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(pools_2m): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(quotas_4k): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_2m): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(pools_1g): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_1g): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        *old(krnl) == (KernelK { allc_4k_mp: old(krnl).allc_4k_mp, allc_2m_mp: old(krnl).allc_2m_mp, allc_1g_mp: old(krnl).allc_1g_mp, ..old(steps).snapshot_k() }),
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        kill_container_pages_killer_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
            *owner_perm),
        kill_container_pages_allocator_locks(*old(krnl), *old(lctx), ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        *final(krnl) == (KernelK { allc_4k_mp: final(krnl).allc_4k_mp, allc_2m_mp: final(krnl).allc_2m_mp, allc_1g_mp: final(krnl).allc_1g_mp, ..final(steps).snapshot_k() }),
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kill_container_pages_killer_state(*final(krnl), *final(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
            *owner_perm),
        kill_container_pages_allocator_locks(*final(krnl), *final(lctx), ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(krnl).allc_4k_mp.spec_index(a4).global_pool.view().view().len() == 0,
        forall|i: CpuId| #![trigger final(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
            ==> final(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view() == old(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view(),
        forall|i: CpuId| #![trigger final(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
            ==> final(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view() == old(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view(),
        final(krnl).allc_2m_mp.spec_index(a2).global_pool.view() == old(krnl).allc_2m_mp.spec_index(a2).global_pool.view(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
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
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s)
            ==> final(krnl).cpu_set_mp.dom().contains(s) && final(krnl).cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
{
    proof { allocator_perms_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_perms_wf_at(krnl.allc_4k_mp, a4); }
    let tracked pool_perm = pools_4k.tracked_borrow(a4);
    let n = krnl.allc_4k_mp.borrow_global_pool_typed(a4, Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(pool_perm)).linked_list.len();
    proof { krnl.allc_4k_mp.spec_index(a4).global_pool.view().linked_list.wf_implies_view_len_eq_len(); }
    let mut moved: usize = 0;
    proof { held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx); }
    while moved < n
        invariant
            lctx.cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
            krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            ({
                &&& krnl.prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
                &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
                &&& krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
                &&& krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
            }),
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s)
                ==> krnl.cpu_set_mp.dom().contains(s) && krnl.cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> krnl.ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
                &&& krnl.ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
            },
            0 <= moved <= n,
            krnl.inv(),
            krnl.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.kernel_view_locking_state() is Acquire,
            typed_lock_maps_unchanged(old(lctx), lctx),
            *krnl == (KernelK { allc_4k_mp: krnl.allc_4k_mp, allc_2m_mp: krnl.allc_2m_mp, allc_1g_mp: krnl.allc_1g_mp, ..steps.snapshot_k() }),
            other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id()),
            kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            kill_container_pages_killer_state(*krnl, *lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
                *owner_perm),
            kill_container_pages_allocator_locks(*krnl, *lctx, ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
            0 <= start <= old(steps).view().len(),
            ctx is Container,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            krnl.allc_4k_mp.spec_index(a4).global_pool.view().view().len() == n - moved,
            forall|i: CpuId| #![trigger krnl.allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
                ==> krnl.allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view() == old(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view(),
            forall|i: CpuId| #![trigger krnl.allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
                ==> krnl.allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view() == old(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view(),
            krnl.allc_2m_mp.spec_index(a2).global_pool.view() == old(krnl).allc_2m_mp.spec_index(a2).global_pool.view(),
        decreases n - moved,
    {
        proof { allocator_perms_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_perms_wf_at(krnl.allc_4k_mp, a4); }
        let tracked pool_perm = pools_4k.tracked_borrow(a4);
        let tracked owner_pool_perm = pools_4k.tracked_borrow(o4);
        let tracked quota_perm = quotas_4k.tracked_borrow(a4);
        let tracked owner_quota_perm = quotas_4k.tracked_borrow(o4);
        let pool = krnl.allc_4k_mp.borrow_global_pool_typed(a4, Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(pool_perm));
        assert(pool.linked_list.len() > 0) by { pool.linked_list.wf_implies_view_len_eq_len(); };
        let (_, pg_ptr) = pool.peek_head();
        assert(page_ptr_valid(pg_ptr)) by { allocator_free_page_ptrs_wf_global_at(krnl.allc_4k_mp, a4, pg_ptr); };
        let pg_idx = page_ptr2page_index(pg_ptr);
        assert(index_valid(NUM_PAGES, pg_idx) && krnl.pg_arr.lock_id_by_index(pg_idx).major == FREE_PAGE_LOCK_MAJOR) by {
            allocator_free_4k_pages_wf_global_at(krnl.allc_4k_mp, krnl.pg_arr, a4, pg_ptr); page_ptr_valid_implies_page_index_valid(); page_array_wf_at(krnl.pg_arr, pg_idx);
        };
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by {
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
            };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp)) by {
                broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal;
            };
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&steps.snapshot_k(), &*krnl);
        }
        let ghost before = *krnl;
        let ghost before_lctx = *lctx;
        let ghost base_steps = steps.view();
        let Tracked(page_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
        kill_container_move_free_page_4k(krnl, Tracked(&mut *lctx), ctn_ptr, owner_ptr, a4, o4, pg_ptr, Tracked(container_perm), Tracked(owner_perm), Tracked(pool_perm), Tracked(owner_pool_perm),
            Tracked(quota_perm), Tracked(owner_quota_perm), Tracked(&page_perm));
        krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_perm));
        proof {
            let owned = before.ctn_mp.spec_index(ctn_ptr).view().owned_pages.view();
            let owner_owned = before.ctn_mp.spec_index(owner_ptr).view().owned_pages.view();
            assert(owned.remove(pg_ptr) =~= owned.difference(set![pg_ptr]) && owner_owned.insert(pg_ptr) =~= owner_owned.union(set![pg_ptr]) && set![pg_ptr].subset_of(owned));
            assert(typed_lock_maps_unchanged(old(lctx), lctx)) by {
                absent_key_implies_map_insert_remove_eq_map(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: before.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
            };
            let moved_k = *krnl;
            kernel_container_free_4k_page_moved_implies_u_step(&before, &moved_k, ctn_ptr, owner_ptr, set![pg_ptr]);
            kill_container_pages_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr);
            kill_container_move_page_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(moved_k), cpu_id, ctn_ptr, owner_ptr, set![pg_ptr], PageSize::SZ4k);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl);
            assert(krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view().is_empty()
                && krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty()
                && krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty()) by { container_root_removed_implies_no_owned_processes(*krnl, ctn_ptr); container_without_children_and_processes_owns_no_threads(*krnl, ctn_ptr); };
            kill_container_trace_push(&*steps, base_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(moved_k), cpu_id, ctx);
        }
        moved = moved + 1;
    }
}

/// With no 4K quota left in the marked container's 4K allocator `a4`, move every page in the global pool of its 2M allocator
/// `a2` to the global pool of the killer's container's 2M allocator together with one page of 2M quota, one container kill
/// step per page.
pub(crate) fn kill_container_pages_move_2m(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, a4: RwLockPageAllocatorPtr, o4: RwLockPageAllocatorPtr,
    a2: RwLockPageAllocatorPtr, o2: RwLockPageAllocatorPtr, a1: RwLockPageAllocatorPtr, o1: RwLockPageAllocatorPtr, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(container_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>,
    Tracked(caches_4k): Tracked<&Map<CpuId, LockPerm>>, Tracked(caches_2m): Tracked<&Map<CpuId, LockPerm>>, Tracked(pools_4k): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(pools_2m): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(quotas_4k): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_2m): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(pools_1g): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_1g): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        *old(krnl) == (KernelK { allc_4k_mp: old(krnl).allc_4k_mp, allc_2m_mp: old(krnl).allc_2m_mp, allc_1g_mp: old(krnl).allc_1g_mp, ..old(steps).snapshot_k() }),
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        kill_container_pages_killer_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
            *owner_perm),
        kill_container_pages_allocator_locks(*old(krnl), *old(lctx), ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).allc_4k_mp.spec_index(a4).quota.view().value == 0,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        *final(krnl) == (KernelK { allc_4k_mp: final(krnl).allc_4k_mp, allc_2m_mp: final(krnl).allc_2m_mp, allc_1g_mp: final(krnl).allc_1g_mp, ..final(steps).snapshot_k() }),
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kill_container_pages_killer_state(*final(krnl), *final(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
            *owner_perm),
        kill_container_pages_allocator_locks(*final(krnl), *final(lctx), ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(krnl).allc_2m_mp.spec_index(a2).global_pool.view().view().len() == 0,
        forall|i: CpuId| #![trigger final(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
            ==> final(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view() == old(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view(),
        forall|i: CpuId| #![trigger final(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
            ==> final(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view() == old(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view(),
        final(krnl).allc_4k_mp.spec_index(a4).global_pool.view() == old(krnl).allc_4k_mp.spec_index(a4).global_pool.view(),
        final(krnl).allc_4k_mp.spec_index(a4).quota.view().value == 0,
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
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
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s)
            ==> final(krnl).cpu_set_mp.dom().contains(s) && final(krnl).cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
{
    proof { allocator_perms_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_perms_wf_at(krnl.allc_2m_mp, a2); }
    let tracked pool_perm = pools_2m.tracked_borrow(a2);
    let n = krnl.allc_2m_mp.borrow_global_pool_typed(a2, Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(pool_perm)).linked_list.len();
    proof { krnl.allc_2m_mp.spec_index(a2).global_pool.view().linked_list.wf_implies_view_len_eq_len(); }
    let mut moved: usize = 0;
    proof { held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx); }
    while moved < n
        invariant
            lctx.cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
            krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            ({
                &&& krnl.prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
                &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
                &&& krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
                &&& krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
            }),
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s)
                ==> krnl.cpu_set_mp.dom().contains(s) && krnl.cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> krnl.ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
                &&& krnl.ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
            },
            0 <= moved <= n,
            krnl.inv(),
            krnl.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.kernel_view_locking_state() is Acquire,
            typed_lock_maps_unchanged(old(lctx), lctx),
            *krnl == (KernelK { allc_4k_mp: krnl.allc_4k_mp, allc_2m_mp: krnl.allc_2m_mp, allc_1g_mp: krnl.allc_1g_mp, ..steps.snapshot_k() }),
            other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id()),
            kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            kill_container_pages_killer_state(*krnl, *lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
                *owner_perm),
            kill_container_pages_allocator_locks(*krnl, *lctx, ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
            0 <= start <= old(steps).view().len(),
            ctx is Container,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            krnl.allc_2m_mp.spec_index(a2).global_pool.view().view().len() == n - moved,
            forall|i: CpuId| #![trigger krnl.allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
                ==> krnl.allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view() == old(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view(),
            forall|i: CpuId| #![trigger krnl.allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
                ==> krnl.allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view() == old(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view(),
            krnl.allc_4k_mp.spec_index(a4).global_pool.view() == old(krnl).allc_4k_mp.spec_index(a4).global_pool.view(),
            krnl.allc_4k_mp.spec_index(a4).quota.view().value == 0,
        decreases n - moved,
    {
        proof { allocator_perms_wf_implies_map_perms_wf(krnl.allc_2m_mp); allocator_perms_wf_at(krnl.allc_2m_mp, a2); }
        let tracked pool_perm = pools_2m.tracked_borrow(a2);
        let tracked owner_pool_perm = pools_2m.tracked_borrow(o2);
        let tracked quota_perm = quotas_2m.tracked_borrow(a2);
        let tracked owner_quota_perm = quotas_2m.tracked_borrow(o2);
        let pool = krnl.allc_2m_mp.borrow_global_pool_typed(a2, Ghost(lctx.allocator_global_pool_2m_lock_map()), Tracked(&*lctx), Tracked(pool_perm));
        assert(pool.linked_list.len() > 0) by { pool.linked_list.wf_implies_view_len_eq_len(); };
        let (_, pg_ptr) = pool.peek_head();
        assert(page_ptr_valid(pg_ptr)) by { allocator_free_page_ptrs_wf_global_at(krnl.allc_2m_mp, a2, pg_ptr); };
        let pg_idx = page_ptr2page_index(pg_ptr);
        assert(index_valid(NUM_PAGES, pg_idx) && krnl.pg_arr.lock_id_by_index(pg_idx).major == FREE_PAGE_LOCK_MAJOR && page_index_2m_valid(pg_idx)
            && krnl.pg_arr.spec_index(pg_idx).view().view().state is Free2m) by {
            allocator_free_2m_pages_wf_global_at(krnl.allc_2m_mp, krnl.pg_arr, a2, pg_ptr); page_ptr_valid_implies_page_index_valid(); page_array_wf_at(krnl.pg_arr, pg_idx); hugepage_2m_wf_head_at(krnl.pg_arr, pg_idx);
        };
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by {
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
            };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp)) by {
                broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal;
            };
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&steps.snapshot_k(), &*krnl);
        }
        let ghost before = *krnl;
        let ghost before_lctx = *lctx;
        let ghost base_steps = steps.view();
        let Tracked(page_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
        kill_container_move_free_page_2m(krnl, Tracked(&mut *lctx), ctn_ptr, owner_ptr, a2, o2, pg_ptr, Tracked(container_perm), Tracked(owner_perm), Tracked(pool_perm), Tracked(owner_pool_perm),
            Tracked(quota_perm), Tracked(owner_quota_perm), Tracked(&page_perm));
        krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_perm));
        proof {
            assert(lctx.page_lock_map() =~= old(lctx).page_lock_map());
            let moved_k = *krnl;
            kernel_container_free_2m_page_moved_implies_u_step(&before, &moved_k, ctn_ptr, owner_ptr, page_2m_all_ptrs(pg_idx));
            kill_container_pages_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr);
            kill_container_move_page_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(moved_k), cpu_id, ctn_ptr, owner_ptr, page_2m_all_ptrs(pg_idx), PageSize::SZ2m);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl);
            assert(krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view().is_empty()
                && krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty()
                && krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty()) by { container_root_removed_implies_no_owned_processes(*krnl, ctn_ptr); container_without_children_and_processes_owns_no_threads(*krnl, ctn_ptr); };
            kill_container_trace_push(&*steps, base_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(moved_k), cpu_id, ctx);
        }
        moved = moved + 1;
    }
}

/// With no 4K or 2M quota left in the marked container's allocators `a4` and `a2`, move every page in the global pool of its 1G
/// allocator `a1` to the global pool of the killer's container's 1G allocator together with one page of 1G quota, one container
/// kill step per page.
pub(crate) fn kill_container_pages_move_1g(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, a4: RwLockPageAllocatorPtr, o4: RwLockPageAllocatorPtr,
    a2: RwLockPageAllocatorPtr, o2: RwLockPageAllocatorPtr, a1: RwLockPageAllocatorPtr, o1: RwLockPageAllocatorPtr, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(container_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>,
    Tracked(caches_4k): Tracked<&Map<CpuId, LockPerm>>, Tracked(caches_2m): Tracked<&Map<CpuId, LockPerm>>, Tracked(pools_4k): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(pools_2m): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(quotas_4k): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_2m): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Tracked(pools_1g): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>,
    Tracked(quotas_1g): Tracked<&Map<RwLockPageAllocatorPtr, LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        *old(krnl) == (KernelK { allc_4k_mp: old(krnl).allc_4k_mp, allc_2m_mp: old(krnl).allc_2m_mp, allc_1g_mp: old(krnl).allc_1g_mp, ..old(steps).snapshot_k() }),
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        kill_container_pages_killer_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
            *owner_perm),
        kill_container_pages_allocator_locks(*old(krnl), *old(lctx), ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).allc_4k_mp.spec_index(a4).quota.view().value == 0 && old(krnl).allc_2m_mp.spec_index(a2).quota.view().value == 0,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        *final(krnl) == (KernelK { allc_4k_mp: final(krnl).allc_4k_mp, allc_2m_mp: final(krnl).allc_2m_mp, allc_1g_mp: final(krnl).allc_1g_mp, ..final(steps).snapshot_k() }),
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kill_container_pages_killer_state(*final(krnl), *final(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
            *owner_perm),
        kill_container_pages_allocator_locks(*final(krnl), *final(lctx), ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        final(krnl).allc_1g_mp.spec_index(a1).global_pool.view().view().len() == 0,
        forall|i: CpuId| #![trigger final(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
            ==> final(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view() == old(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view(),
        final(krnl).allc_2m_mp.spec_index(a2).global_pool.view() == old(krnl).allc_2m_mp.spec_index(a2).global_pool.view(),
        forall|i: CpuId| #![trigger final(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
            ==> final(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view() == old(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view(),
        final(krnl).allc_4k_mp.spec_index(a4).global_pool.view() == old(krnl).allc_4k_mp.spec_index(a4).global_pool.view(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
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
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s)
            ==> final(krnl).cpu_set_mp.dom().contains(s) && final(krnl).cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
{
    proof { allocator_perms_wf_implies_map_perms_wf(krnl.allc_1g_mp); allocator_perms_wf_at(krnl.allc_1g_mp, a1); }
    let tracked pool_perm = pools_1g.tracked_borrow(a1);
    let n = krnl.allc_1g_mp.borrow_global_pool_typed(a1, Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(&*lctx), Tracked(pool_perm)).linked_list.len();
    proof { krnl.allc_1g_mp.spec_index(a1).global_pool.view().linked_list.wf_implies_view_len_eq_len(); }
    let mut moved: usize = 0;
    proof { held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx); }
    while moved < n
        invariant
            lctx.cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
            krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            ({
                &&& krnl.prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
                &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
                &&& krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
                &&& krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
            }),
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s)
                ==> krnl.cpu_set_mp.dom().contains(s) && krnl.cpu_set_mp.spec_index(s) == old(krnl).cpu_set_mp.spec_index(s),
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> krnl.ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
                &&& krnl.ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
            },
            0 <= moved <= n,
            krnl.inv(),
            krnl.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.kernel_view_locking_state() is Acquire,
            typed_lock_maps_unchanged(old(lctx), lctx),
            *krnl == (KernelK { allc_4k_mp: krnl.allc_4k_mp, allc_2m_mp: krnl.allc_2m_mp, allc_1g_mp: krnl.allc_1g_mp, ..steps.snapshot_k() }),
            other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id()),
            kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            kill_container_pages_killer_state(*krnl, *lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, *container_perm,
                *owner_perm),
            kill_container_pages_allocator_locks(*krnl, *lctx, ctn_ptr, owner_ptr, a4, o4, a2, o2, a1, o1, *caches_4k, *caches_2m, *pools_4k, *pools_2m, *quotas_4k, *quotas_2m,
            *pools_1g, *quotas_1g),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view(),
            0 <= start <= old(steps).view().len(),
            ctx is Container,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Pages),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            krnl.allc_1g_mp.spec_index(a1).global_pool.view().view().len() == n - moved,
            forall|i: CpuId| #![trigger krnl.allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
                ==> krnl.allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view() == old(krnl).allc_2m_mp.spec_index(a2).cpu_caches.spec_index(i).view().view(),
            krnl.allc_2m_mp.spec_index(a2).global_pool.view() == old(krnl).allc_2m_mp.spec_index(a2).global_pool.view(),
            forall|i: CpuId| #![trigger krnl.allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i)
                ==> krnl.allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view() == old(krnl).allc_4k_mp.spec_index(a4).cpu_caches.spec_index(i).view().view(),
            krnl.allc_4k_mp.spec_index(a4).global_pool.view() == old(krnl).allc_4k_mp.spec_index(a4).global_pool.view(),
            krnl.allc_4k_mp.spec_index(a4).quota.view().value == 0 && krnl.allc_2m_mp.spec_index(a2).quota.view().value == 0,
        decreases n - moved,
    {
        proof { allocator_perms_wf_implies_map_perms_wf(krnl.allc_1g_mp); allocator_perms_wf_at(krnl.allc_1g_mp, a1); }
        let tracked pool_perm = pools_1g.tracked_borrow(a1);
        let tracked owner_pool_perm = pools_1g.tracked_borrow(o1);
        let tracked quota_perm = quotas_1g.tracked_borrow(a1);
        let tracked owner_quota_perm = quotas_1g.tracked_borrow(o1);
        let pool = krnl.allc_1g_mp.borrow_global_pool_typed(a1, Ghost(lctx.allocator_global_pool_1g_lock_map()), Tracked(&*lctx), Tracked(pool_perm));
        assert(pool.linked_list.len() > 0) by { pool.linked_list.wf_implies_view_len_eq_len(); };
        let (_, pg_ptr) = pool.peek_head();
        assert(page_ptr_valid(pg_ptr)) by { allocator_free_page_ptrs_wf_global_at(krnl.allc_1g_mp, a1, pg_ptr); };
        let pg_idx = page_ptr2page_index(pg_ptr);
        assert(index_valid(NUM_PAGES, pg_idx) && krnl.pg_arr.lock_id_by_index(pg_idx).major == FREE_PAGE_LOCK_MAJOR && page_index_1g_valid(pg_idx)
            && krnl.pg_arr.spec_index(pg_idx).view().view().state is Free1g) by {
            allocator_free_1g_pages_wf_global_at(krnl.allc_1g_mp, krnl.pg_arr, a1, pg_ptr); page_ptr_valid_implies_page_index_valid(); page_array_wf_at(krnl.pg_arr, pg_idx); hugepage_1g_wf_head_at(krnl.pg_arr, pg_idx);
        };
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by {
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
            };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp)) by {
                broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal;
            };
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&steps.snapshot_k(), &*krnl);
        }
        let ghost before = *krnl;
        let ghost before_lctx = *lctx;
        let ghost base_steps = steps.view();
        let Tracked(page_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
        kill_container_move_free_page_1g(krnl, Tracked(&mut *lctx), ctn_ptr, owner_ptr, a1, o1, pg_ptr, Tracked(container_perm), Tracked(owner_perm), Tracked(pool_perm), Tracked(owner_pool_perm),
            Tracked(quota_perm), Tracked(owner_quota_perm), Tracked(&page_perm));
        krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_perm));
        proof {
            assert(lctx.page_lock_map() =~= old(lctx).page_lock_map());
            let moved_k = *krnl;
            kernel_container_free_1g_page_moved_implies_u_step(&before, &moved_k, ctn_ptr, owner_ptr, page_1g_all_ptrs(pg_idx));
            kill_container_pages_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, ctn_ptr);
            kill_container_move_page_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(moved_k), cpu_id, ctn_ptr, owner_ptr, page_1g_all_ptrs(pg_idx), PageSize::SZ1g);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl);
            assert(krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view().is_empty()
                && krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty()
                && krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty()) by { container_root_removed_implies_no_owned_processes(*krnl, ctn_ptr); container_without_children_and_processes_owns_no_threads(*krnl, ctn_ptr); };
            kill_container_trace_push(&*steps, base_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(moved_k), cpu_id, ctx);
        }
        moved = moved + 1;
    }
}
} // verus!
