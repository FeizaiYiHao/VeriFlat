use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::release_endpoint_spec::release_endpoint_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::release_endpoint_eof::{release_endpoint_eof, release_endpoint_eof_fields};

verus! {
/// Release the write-held endpoint `edp_ptr` whose only reference is descriptor `index` of the write-held thread
/// `thrd_ptr`: clear the descriptor, remove the endpoint, and return its page to the page owner's global 4K pool.
/// The killer's process, when it is in the page owner's container, receives the recovered quota; otherwise the owner's
/// allocator receives it. Only the allocator refund path takes the allocator quota lock.
pub fn release_endpoint_last_reference(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx,
    Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>, killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
)
    requires
        old(krnl).inv(),
        ({
            let current = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd;
            current is Some && old(krnl).thrd_mp.dom().contains(current->Some_0) && old(krnl).thrd_mp.spec_index(current->Some_0).view().syscall_progress.view() is Some
                && old(krnl).thrd_mp.spec_index(current->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
                ==> old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc
        }),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& old(krnl).prc_mp.dom().contains(killer_prc_ptr)
            &&& old(krnl).prc_mp.spec_index(killer_prc_ptr).view().state.view() is Running
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(killer_prc_ptr).locking_thread()->Write_lock_id
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
        },
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
            let state = old(krnl).thrd_mp.spec_index(t).view().state;
            !(state.is_endpoint_waiting() || (state.is_reply_waiting() && t != thrd_ptr) || state is IPC_TRANSIT || state is SCHEDULED || state is ZOMBIE)
        },
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).edp_mp.dom().contains(edp_ptr),
        old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == set![(thrd_ptr, index)],
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        endpoint_lock_perm.state() is WriteLock,
        endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
        endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        !(killer_prc_ptr is Some && old(krnl).ctn_mp.spec_index(old(krnl).prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr)) ==> final(krnl).prc_mp == old(krnl).prc_mp,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            let a = old(krnl).prc_mp.spec_index(killer_prc_ptr);
            let b = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, killer_prc_ptr)
            &&& b.view() == (Process { quota_4k: (a.view().quota_4k + if old(krnl).ctn_mp.spec_index(a.view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr) { 1int } else { 0int }) as usize, ..a.view() })
            &&& b.view().quota_4k >= a.view().quota_4k
            &&& b.view_lock() == a.view_lock()
            &&& b.is_init() == a.is_init()
            &&& b.control() == a.control()
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost() == a.view_ghost()
            &&& b.locking_thread() == a.locking_thread()
            &&& b.being_killed() == a.being_killed()
            &&& b.killer_info() == a.killer_info()
        },
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(index as int, None),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        final(krnl).edp_mp.dom() == old(krnl).edp_mp.dom().remove(edp_ptr),
        forall|e: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(e)] final(krnl).edp_mp.dom().contains(e) ==> final(krnl).edp_mp.spec_index(e) == old(krnl).edp_mp.spec_index(e),
        final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)]
            old(krnl).ctn_mp.dom().contains(c) ==> {
                let a = old(krnl).ctn_mp.spec_index(c);
                let b = final(krnl).ctn_mp.spec_index(c);
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == if c == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn {
                        ContainerGhost { owned_edps: Ghost(a.view_ghost().owned_edps.view().remove(edp_ptr)), ..a.view_ghost() }
                    } else { a.view_ghost() }
                &&& final(krnl).allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                    == old(krnl).allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                        + if a.view().owned_pgs.view().contains(edp_ptr) && !(killer_prc_ptr is Some && old(krnl).prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn == c) { 1int } else { 0int }
            },
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof {
        page_ptr_valid_implies_page_index_valid();
        endpoint_pages_wf_page_at(krnl.edp_mp, krnl.pg_arr, edp_ptr);
    }
    let pg_idx = page_ptr2page_index(edp_ptr);
    let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
    let owner = krnl.pg_arr.borrow_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm)).owning_ctn;
    proof { assert(krnl.ctn_mp.dom().contains(owner)) by { container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); }; container_objects_wf_at(krnl.ctn_mp, owner); }
    proof { if let Some(killer_prc_ptr) = killer_prc_ptr { process_objects_wf_at(krnl.prc_mp, killer_prc_ptr); } }
    let to_killer_process = match killer_prc_ptr { Some(killer_prc_ptr) => krnl.prc_mp.borrow_rodata(killer_prc_ptr).borrow().owning_ctn == owner, None => false };
    let allc_ptr = krnl.ctn_mp.borrow_rodata(owner).borrow().allc_ptr_4k;
    proof { assert(krnl.allc_4k_mp.dom().contains(allc_ptr)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, owner); }; }
    let Tracked(pool_lock_perm) = krnl.wlock_allocator_global_pool_4k(allc_ptr, Tracked(&mut *lctx));
    let Tracked(quota_lock_perm) = if !to_killer_process {
        let Tracked(perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
        Tracked(Some(perm))
    } else {
        Tracked(None)
    };
    let ghost entry = *krnl;
    let ghost endpoint_owner = krnl.edp_mp.spec_index(edp_ptr).view().owning_ctn;
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &entry)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(krnl.ctn_mp.dom().contains(endpoint_owner)) by { container_endpoint_wf_endpoint_at(krnl.ctn_mp, krnl.edp_mp, edp_ptr); };
        kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, owner);
        if to_killer_process {
            let killer_prc_ptr = killer_prc_ptr->Some_0;
            assert(krnl.prc_mp.spec_index(killer_prc_ptr).view().quota_4k < usize::MAX) by {
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, killer_prc_ptr);
                container_process_quota_sums_bounded(&*krnl, owner, killer_prc_ptr);
            };
        }
        assert(!krnl.allc_4k_mp.spec_index(allc_ptr).global_pool.view().view().contains(edp_ptr)) by {
            allocator_4k_free_lists_wf_global_at(krnl.allc_4k_mp, krnl.pg_arr, allc_ptr, edp_ptr); page_ptr_roundtrip();
        };
        assert(krnl.edp_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty()) by {
            let queue = krnl.edp_mp.spec_index(edp_ptr).view().queue.view();
            if queue.len() > 0 {
                let waiter = queue[0];
                thread_endpoint_queue_wf_endpoint_at(krnl.thrd_mp, krnl.edp_mp, edp_ptr, waiter);
                thread_objects_wf_at(krnl.thrd_mp, waiter);
                thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, waiter, krnl.thrd_mp.spec_index(waiter).view().blocking_edp_idx.unwrap());
            }
        };
        lctx.enter_kernel_view_release();
    }
    let Ghost(node_addr) = release_endpoint_last_reference_commit(krnl, Tracked(&mut *lctx), cpu_id, thrd_ptr, edp_ptr, index, pg_idx, allc_ptr, to_killer_process, killer_prc_ptr,
        Ghost(endpoint_owner), Tracked(thread_lock_perm), Tracked(endpoint_lock_perm), Tracked(&page_lock_perm), Tracked(&pool_lock_perm), Tracked(&quota_lock_perm), Tracked(killer_process_perm));
    let ghost mid = *krnl;
    proof { release_endpoint_eof(entry, mid, thrd_ptr, edp_ptr, index, owner, allc_ptr, node_addr, killer_prc_ptr); }
    wunlock_released_endpoint_page_and_allocator(krnl, Tracked(&mut *lctx), pg_idx, allc_ptr, to_killer_process, Tracked(quota_lock_perm), Tracked(pool_lock_perm), Tracked(page_lock_perm));
    proof {
        release_endpoint_eof_fields(*old(krnl), entry, mid, *krnl, thrd_ptr, edp_ptr, index, owner, allc_ptr, node_addr, killer_prc_ptr);
        assert(lctx.page_lock_map() =~= old(lctx).page_lock_map());
    }
}

/// With the endpoint `edp_ptr`, its page `pg_idx`, the global pool of the page owner's 4K allocator `allc_ptr`, the
/// allocator's quota unless `to_killer_process`, and the killer's process otherwise write-held during Release: remove the
/// endpoint, return its page through its free-list node to that global pool, refund one quota, clear descriptor `index` of
/// the write-held thread `thrd_ptr`, and drop the endpoint from the endpoint set of its owner `endpoint_owner`.
#[inline(always)]
fn release_endpoint_last_reference_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx, pg_idx: PageIndex,
    allc_ptr: RwLockPageAllocatorPtr, to_killer_process: bool, killer_prc_ptr: Option<RwLockProcessPtr>, Ghost(endpoint_owner): Ghost<RwLockContainerPtr>,
    Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>, Tracked(page_lock_perm): Tracked<&LockPerm>,
    Tracked(pool_lock_perm): Tracked<&LockPerm>, Tracked(quota_lock_perm): Tracked<&Option<LockPerm>>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (node_addr: Ghost<usize>)
    requires
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        index_valid(NUM_CPUS, cpu_id),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        page_ptr_valid(edp_ptr),
        pg_idx == page_ptr2page_index(edp_ptr),
        endpoint_objects_wf(old(krnl).edp_mp),
        old(krnl).edp_mp.dom().contains(edp_ptr),
        old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn == endpoint_owner,
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        endpoint_lock_perm.state() is WriteLock,
        endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
        endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
        page_array_wf(old(krnl).pg_arr),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().state is Allocated4k,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == old(lctx).thread_id(),
        page_lock_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        allocator_objects_wf(old(krnl).allc_4k_mp),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        !old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.view().view().contains(edp_ptr),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.view().value <= old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view(),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).total_free_pgs.view() < usize::MAX,
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_4k_lock_map(), allc_ptr, TypedLockMode::Write),
        pool_lock_perm.state() is WriteLock,
        pool_lock_perm.thread_id() == old(lctx).thread_id(),
        pool_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.locking_thread()->Write_lock_id,
        to_killer_process == (killer_prc_ptr is Some
            && old(krnl).pg_arr.spec_index(pg_idx).view().view().owning_ctn == old(krnl).prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn),
        quota_lock_perm is Some == !to_killer_process,
        !to_killer_process ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        process_objects_wf(old(krnl).prc_mp),
        to_killer_process ==> {
            let killer = killer_prc_ptr->Some_0;
            &&& old(krnl).prc_mp.dom().contains(killer)
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), killer, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(killer).locking_thread()->Write_lock_id
            &&& old(krnl).prc_mp.spec_index(killer).view().quota_4k < usize::MAX
        },
        thread_objects_wf(old(krnl).thrd_mp),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        container_objects_wf(old(krnl).ctn_mp),
        old(krnl).ctn_mp.dom().contains(endpoint_owner),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).page_lock_map() == old(lctx).page_lock_map().insert(pg_idx, TypedHeldLock { lock_id: final(krnl).pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write }),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map().remove(edp_ptr),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        release_endpoint_eof_transition_framing(*old(krnl), *final(krnl), thrd_ptr, edp_ptr, index, allc_ptr, node_addr.view(), killer_prc_ptr),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().free_list_node_storage.addr() == node_addr.view(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).inv(),
        final(krnl).thrd_mp.perms_wf(),
        final(krnl).prc_mp.perms_wf(),
        final(krnl).edp_mp.perms_wf(),
        page_array_wf(final(krnl).pg_arr),
        container_objects_wf(final(krnl).ctn_mp),
        final(krnl).allc_4k_mp.perms_wf(),
        final(krnl).allc_4k_mp.dom().contains(allc_ptr),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).wf(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.locking_thread(),
        final(krnl).pg_arr.spec_index(pg_idx).view().locking_thread() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread(),
{
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        if to_killer_process { process_objects_wf_at(krnl.prc_mp, killer_prc_ptr->Some_0); }
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr);
        container_objects_wf_implies_map_perms_wf(krnl.ctn_mp);
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr);
        page_array_wf_at(krnl.pg_arr, pg_idx);
    }
    let Tracked(page_perm) = krnl.remove_endpoint_and_reclaim_4k_page_perm(edp_ptr, Tracked(endpoint_lock_perm), Tracked(&mut *lctx));
    let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let (node_addr, node_perm) = page_array_retire_kernel_object_4k_to_cache(&mut krnl.pg_arr, pg_idx, Tracked(page_perm), allc_ptr, cpu_id, Tracked(&*lctx), Tracked(&page_lock_perm));
    proof { lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx)); }
    page_array_move_free_4k_to_global_list(&mut krnl.pg_arr, pg_idx, allc_ptr, cpu_id, Tracked(&*lctx), Tracked(&page_lock_perm));
    krnl.allc_4k_mp.push_global_pool_page_typed(allc_ptr, node_addr, node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
        Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(&pool_lock_perm));
    if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr.unwrap();
        let process = krnl.prc_mp.borrow_mut_typed(killer_prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(killer_process_perm.tracked_unwrap()));
        process.quota_4k = process.quota_4k + 1;
    } else {
        let quota = krnl.allc_4k_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
            Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(quota_lock_perm.tracked_borrow()));
        quota.value = quota.value + 1;
    }
    {
        let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
        thread_mut.edp_descriptors.set(index, None);
    }
    proof {
        remove_endpoint_from_container_set(&mut krnl.ctn_mp, endpoint_owner, edp_ptr, lctx.container_lock_map(), lctx.thread_id());
        assert(typed_lock_maps_aligned(krnl, lctx) && krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by {
            reveal(<Thread as LockMajorTrait>::lock_minor_prefix);
        };
        assert(release_endpoint_eof_transition_framing(*old(krnl), *krnl, thrd_ptr, edp_ptr, index, allc_ptr, node_addr, killer_prc_ptr)) by { reveal(release_endpoint_eof_transition_framing); };
    }
    Ghost(node_addr)
}

/// Release the write-held quota of the 4K allocator `allc_ptr` unless `to_killer_process`, its write-held global pool, and
/// the write-held page `pg_idx`.
#[inline(always)]
fn wunlock_released_endpoint_page_and_allocator(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, pg_idx: PageIndex, allc_ptr: RwLockPageAllocatorPtr, to_killer_process: bool,
    Tracked(quota_lock_perm): Tracked<Option<LockPerm>>, Tracked(pool_lock_perm): Tracked<LockPerm>, Tracked(page_lock_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Release,
        index_valid(NUM_PAGES, pg_idx),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        quota_lock_perm is Some == !to_killer_process,
        quota_lock_perm is Some ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_lock_perm->Some_0.state() is WriteLock
            &&& quota_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_lock_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        typed_lock_map_contains_mode(old(lctx).allocator_global_pool_4k_lock_map(), allc_ptr, TypedLockMode::Write),
        pool_lock_perm.state() is WriteLock,
        pool_lock_perm.thread_id() == old(lctx).thread_id(),
        pool_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).global_pool.locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == old(lctx).thread_id(),
        page_lock_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).page_lock_map() == old(lctx).page_lock_map().remove(pg_idx),
        final(lctx).allocator_quota_4k_lock_map() == if to_killer_process { old(lctx).allocator_quota_4k_lock_map() } else { old(lctx).allocator_quota_4k_lock_map().remove(allc_ptr) },
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map(),
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map().remove(allc_ptr),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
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
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
{
    if !to_killer_process { krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_lock_perm.tracked_unwrap())); }
    krnl.wunlock_allocator_global_pool_4k(allc_ptr, Tracked(&mut *lctx), Tracked(pool_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof { assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; }; }
}
} // verus!
