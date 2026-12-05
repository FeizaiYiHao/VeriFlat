use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::release_endpoint_spec::release_endpoint_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::release_endpoint_eof::{release_endpoint_eof, release_endpoint_eof_fields};

verus! {
/// Release the write-held endpoint `ep_ptr` whose only reference is descriptor `index` of the write-held thread
/// `thrd_ptr`: clear the descriptor, remove the endpoint, and return its page to the page owner's global 4K pool.
/// A kill caller in the page owner's container receives the recovered quota in its process; otherwise the owner's
/// allocator receives it. Only the allocator refund path takes the allocator quota lock.
pub fn release_endpoint_last_reference(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ep_ptr: RwLockEndpointPtr, index: EndpointIdx,
    Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>, refund_prc: Option<RwLockProcessPtr>, Tracked(refund_process_perm): Tracked<Option<&LockPerm>>,
)
    requires
        old(krnl).inv(),
        ({
            let current = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread;
            current is Some && old(krnl).thrd_mp.dom().contains(current->Some_0)
                && old(krnl).thrd_mp.spec_index(current->Some_0).view().syscall_progress.view() is Some
                && old(krnl).thrd_mp.spec_index(current->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
                ==> old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process is Some
                    && refund_prc == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process
        }),
        (refund_prc is Some) == (refund_process_perm is Some),
        refund_prc matches Some(caller) ==> {
            &&& old(krnl).prc_mp.dom().contains(caller)
            &&& old(krnl).prc_mp.spec_index(caller).view().state.view() is Running
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(caller)
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), caller, TypedLockMode::Write)
            &&& refund_process_perm->Some_0.state() is WriteLock
            &&& refund_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& refund_process_perm->Some_0.lock_id() == old(krnl).prc_mp.spec_index(caller).locking_thread()->Write_lock_id
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread is Some
            &&& old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().syscall_progress.view() is Some
            &&& old(krnl).thrd_mp.spec_index(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
        },
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
            let state = old(krnl).thrd_mp.spec_index(t).view().state;
            !(state.is_endpoint_waiting() || state.is_reply_waiting() || state is IPC_TRANSIT || state is SCHEDULED || state is ZOMBIE)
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
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()[index as int] == Some(ep_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).ep_mp.dom().contains(ep_ptr),
        old(krnl).ep_mp.spec_index(ep_ptr).view().owning_threads.view() == set![(thrd_ptr, index)],
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write),
        endpoint_lock_perm.state() is WriteLock,
        endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
        endpoint_lock_perm.lock_id() == old(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Release,
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Endpoint(ep_ptr)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        old(krnl).ep_mp.spec_index(ep_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty(),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, thrd_mp: final(krnl).thrd_mp, ep_mp: final(krnl).ep_mp, pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        !(refund_prc is Some && old(krnl).ctn_mp.spec_index(old(krnl).prc_mp.spec_index(refund_prc->Some_0).view_rodata().view().owning_container).view().owned_pages.view().contains(ep_ptr)) ==> final(krnl).prc_mp == old(krnl).prc_mp,
        refund_prc matches Some(caller) ==> {
            let a = old(krnl).prc_mp.spec_index(caller);
            let b = final(krnl).prc_mp.spec_index(caller);
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, caller)
            &&& b.view() == (Process { quota_4k: (a.view().quota_4k + if old(krnl).ctn_mp.spec_index(a.view_rodata().view().owning_container).view().owned_pages.view().contains(ep_ptr) { 1int } else { 0int }) as usize, ..a.view() })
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
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { endpoint_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view().update(index as int, None),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        final(krnl).ep_mp.dom() == old(krnl).ep_mp.dom().remove(ep_ptr),
        forall|e: RwLockEndpointPtr| #![trigger final(krnl).ep_mp.spec_index(e)] final(krnl).ep_mp.dom().contains(e) ==> final(krnl).ep_mp.spec_index(e) == old(krnl).ep_mp.spec_index(e),
        final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)]
            old(krnl).ctn_mp.dom().contains(c) ==> {
                let a = old(krnl).ctn_mp.spec_index(c);
                let b = final(krnl).ctn_mp.spec_index(c);
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == if c == old(krnl).ep_mp.spec_index(ep_ptr).view().owning_container {
                        ContainerGhost { owned_endpoints: Ghost(a.view_ghost().owned_endpoints.view().remove(ep_ptr)), ..a.view_ghost() }
                    } else { a.view_ghost() }
                &&& final(krnl).allc_4k_mp.spec_index(a.view_rodata().view().allocator_ptr_4k).quota.view().view() as int
                    == old(krnl).allc_4k_mp.spec_index(a.view_rodata().view().allocator_ptr_4k).quota.view().view() as int + if a.view().owned_pages.view().contains(ep_ptr) && !(refund_prc is Some && old(krnl).prc_mp.spec_index(refund_prc->Some_0).view_rodata().view().owning_container == c) { 1int } else { 0int }
            },
{
    broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
    proof {
        page_ptr_valid_implies_page_index_valid();
        endpoint_pages_wf_page_at(krnl.ep_mp, krnl.pg_arr, ep_ptr);
    }
    let pg_idx = page_ptr2page_index(ep_ptr);
    let Tracked(page_lock_perm) = krnl.wlock_page(pg_idx, Tracked(&mut *lctx));
    let owner = krnl.pg_arr.borrow_typed(pg_idx, Ghost(lctx.page_lock_map()), Tracked(&*lctx), Tracked(&page_lock_perm)).owning_container;
    proof { assert(krnl.ctn_mp.dom().contains(owner)) by { container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); }; container_perms_wf_at(krnl.ctn_mp, owner); }
    proof { if let Some(caller) = refund_prc { process_perms_wf_at(krnl.prc_mp, caller); } }
    let to_process = match refund_prc { Some(caller) => krnl.prc_mp.borrow_rodata(caller).borrow().owning_container == owner, None => false };
    let allc_ptr = krnl.ctn_mp.borrow_rodata(owner).borrow().allocator_ptr_4k;
    proof { assert(krnl.allc_4k_mp.dom().contains(allc_ptr)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, owner); }; }
    let Tracked(pool_lock_perm) = krnl.wlock_allocator_global_pool_4k(allc_ptr, Tracked(&mut *lctx));
    let Tracked(quota_lock_perm) = if !to_process {
        let Tracked(perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
        Tracked(Some(perm))
    } else {
        Tracked(None)
    };
    let ghost entry = *krnl;
    let ghost endpoint_owner = krnl.ep_mp.spec_index(ep_ptr).view().owning_container;
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &entry)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        process_perms_wf_implies_map_perms_wf(krnl.prc_mp);
        if let Some(caller) = refund_prc { process_perms_wf_at(krnl.prc_mp, caller); }
        thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); thread_perms_wf_at(krnl.thrd_mp, thrd_ptr);
        endpoint_perms_wf_implies_map_perms_wf(krnl.ep_mp); endpoint_perms_wf_at(krnl.ep_mp, ep_ptr);
        container_perms_wf_implies_map_perms_wf(krnl.ctn_mp);
        assert(krnl.ctn_mp.dom().contains(endpoint_owner)) by { container_endpoint_wf_endpoint_at(krnl.ctn_mp, krnl.ep_mp, ep_ptr); };
        allocator_perms_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_perms_wf_at(krnl.allc_4k_mp, allc_ptr);
        kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, owner);
        if to_process {
            let caller = refund_prc->Some_0;
            assert(krnl.prc_mp.spec_index(caller).view().quota_4k < usize::MAX) by {
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, caller);
                container_process_quota_sums_bounded(&*krnl, owner, caller);
            };
        }
        assert(!krnl.allc_4k_mp.spec_index(allc_ptr).global_pool.view().view().contains(ep_ptr)) by {
            allocator_free_4k_pages_wf_global_at(krnl.allc_4k_mp, krnl.pg_arr, allc_ptr, ep_ptr); page_ptr_roundtrip();
        };
        assert(krnl.ep_mp.spec_index(ep_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty()) by {
            let queue = krnl.ep_mp.spec_index(ep_ptr).view().queue.view();
            if queue.len() > 0 {
                let waiter = queue[0];
                thread_endpoint_queue_wf_endpoint_at(krnl.thrd_mp, krnl.ep_mp, ep_ptr, waiter);
                thread_perms_wf_at(krnl.thrd_mp, waiter);
                thread_endpoint_ref_counter_wf_thread_at(krnl.thrd_mp, krnl.ep_mp, waiter, krnl.thrd_mp.spec_index(waiter).view().blocking_endpoint_index.unwrap());
            }
        };
        lctx.enter_kernel_view_release();
    }
    let Tracked(page_perm) = krnl.remove_endpoint_and_reclaim_4k_page_perm(ep_ptr, Tracked(endpoint_lock_perm), Tracked(&mut *lctx));
    let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let (node_addr, node_perm) = page_array_retire_kernel_object_4k_to_cache(&mut krnl.pg_arr, pg_idx, Tracked(page_perm), allc_ptr, cpu_id, Tracked(&*lctx), Tracked(&page_lock_perm));
    proof { lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx)); }
    page_array_move_free_4k_to_global_list(&mut krnl.pg_arr, pg_idx, allc_ptr, cpu_id, Tracked(&*lctx), Tracked(&page_lock_perm));
    krnl.allc_4k_mp.push_global_pool_page_typed(allc_ptr, node_addr, node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
        Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(&pool_lock_perm));
    if to_process {
        let caller = refund_prc.unwrap();
        let process = krnl.prc_mp.borrow_mut_typed(caller, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(refund_process_perm.tracked_unwrap()));
        process.quota_4k = process.quota_4k + 1;
    } else {
        let quota = krnl.allc_4k_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
            Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(quota_lock_perm.tracked_borrow()));
        quota.value = quota.value + 1;
    }
    {
        let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
        thread_mut.endpoint_descriptors.set(index, None);
    }
    proof { remove_endpoint_from_container_set(&mut krnl.ctn_mp, endpoint_owner, ep_ptr, lctx.container_lock_map(), lctx.thread_id()); }
    let ghost mid = *krnl;
    proof {
        assert(typed_lock_maps_aligned(krnl, lctx) && krnl.thrd_mp.lock_id_by_key(thrd_ptr) == entry.thrd_mp.lock_id_by_key(thrd_ptr)) by {
            lock_id_fields_eq_implies_eq(); reveal(LockedMap::typed_lock_map_aligned);
        };
        assert(release_endpoint_eof_transition_framing(entry, mid, thrd_ptr, ep_ptr, index, allc_ptr, node_addr, refund_prc)) by { reveal(release_endpoint_eof_transition_framing); };
        release_endpoint_eof(entry, mid, thrd_ptr, ep_ptr, index, owner, allc_ptr, node_addr, refund_prc);
    }
    if !to_process { krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_lock_perm.tracked_unwrap())); }
    krnl.wunlock_allocator_global_pool_4k(allc_ptr, Tracked(&mut *lctx), Tracked(pool_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        release_endpoint_eof_fields(*old(krnl), entry, mid, *krnl, thrd_ptr, ep_ptr, index, owner, allc_ptr, node_addr, refund_prc);
        assert(lctx.page_lock_map() =~= old(lctx).page_lock_map());
    }
}
} // verus!
