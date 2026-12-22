use vstd::prelude::*;
use crate::*;
use super::release_endpoint::release_endpoint_last_reference;
#[cfg(verus_keep_ghost)]
use super::drop_endpoint_descriptor_eof::{drop_endpoint_descriptor_eof, drop_endpoint_descriptor_eof_transition_framing};

verus! {
/// Drop descriptor `index` of an exiting or killed thread, or of the waiting victim its killer holds: lock its endpoint and clear the descriptor. An endpoint with
/// other references loses this one; an endpoint whose last reference this is gets released, and the result says so.
pub fn drop_endpoint_descriptor(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx,
    Tracked(thread_lock_perm): Tracked<&LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (released: bool)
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
        cpu_id == old(lctx).cpu_id(),
        killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)) || held_waiting_victim_lock_context(*old(krnl), *old(lctx), thrd_ptr),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED
            || old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, ctn_mp: final(krnl).ctn_mp, thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        (!released || !(killer_prc_ptr matches Some(killer_prc_ptr) && old(krnl).pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == old(krnl).prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn))
            ==> final(krnl).prc_mp == old(krnl).prc_mp,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            let a = old(krnl).prc_mp.spec_index(killer_prc_ptr);
            let b = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, killer_prc_ptr)
            &&& b.view() == (Process { quota_4k: (a.view().quota_4k + if released && old(krnl).pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == a.view_rodata().view().owning_ctn { 1int } else { 0int }) as usize, ..a.view() })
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
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(index as int, None),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        old(krnl).edp_mp.dom().contains(edp_ptr),
        old(krnl).edp_mp.spec_index(edp_ptr).locking_thread() is None,
        !released ==> {
            &&& final(krnl).prc_mp == old(krnl).prc_mp
            &&& final(krnl).ctn_mp == old(krnl).ctn_mp
            &&& final(krnl).pg_arr == old(krnl).pg_arr
            &&& final(krnl).allc_4k_mp == old(krnl).allc_4k_mp
            &&& old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().len() > 1
            &&& final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, edp_ptr)
            &&& final(krnl).edp_mp.spec_index(edp_ptr).view().queue.view() == old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view()
            &&& final(krnl).edp_mp.spec_index(edp_ptr).view().queue_state == old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state
            &&& final(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn
            &&& final(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().remove((thrd_ptr, index))
            &&& final(krnl).edp_mp.spec_index(edp_ptr).locking_thread() is None
            &&& final(krnl).edp_mp.spec_index(edp_ptr).being_killed() == old(krnl).edp_mp.spec_index(edp_ptr).being_killed()
        },
        released ==> {
            &&& old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == set![(thrd_ptr, index)]
            &&& old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view() == Seq::<RwLockThreadPtr>::empty()
            &&& final(krnl).edp_mp.dom() == old(krnl).edp_mp.dom().remove(edp_ptr)
            &&& forall|e: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(e)] final(krnl).edp_mp.dom().contains(e) ==> final(krnl).edp_mp.spec_index(e) == old(krnl).edp_mp.spec_index(e)
            &&& final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom()
            &&& forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)]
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
                            + if a.view().owned_pgs.view().contains(edp_ptr) && !(killer_prc_ptr matches Some(killer_prc_ptr) && old(krnl).prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn == c) { 1int } else { 0int }
                }
        },
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        assert(krnl.edp_mp.dom().contains(edp_ptr) && krnl.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((thrd_ptr, index))) by {
            thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, thrd_ptr, index);
        };
    }
    let Tracked(endpoint_lock_perm) = krnl.wlock_endpoint(edp_ptr, Tracked(&mut *lctx));
    proof { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); }
    let rf_counter = krnl.edp_mp.borrow_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm)).rf_counter;
    let ghost owning_threads = krnl.edp_mp.spec_index(edp_ptr).view().owning_thrds.view();
    proof { vstd::set::lemma_set_remove_len(owning_threads, (thrd_ptr, index)); }
    if rf_counter == 1 {
        proof {
            assert(owning_threads =~= set![(thrd_ptr, index)]) by { vstd::set_lib::lemma_set_empty_equivalency_len(owning_threads.remove((thrd_ptr, index))); };
            if let Some(killer_prc_ptr) = killer_prc_ptr {
                endpoint_pages_wf_page_at(krnl.edp_mp, krnl.pg_arr, edp_ptr);
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, killer_prc_ptr);
                assert(krnl.ctn_mp.spec_index(krnl.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr)
                    == (krnl.pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == krnl.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)) by {
                    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
                    container_owned_pages_wf_at(krnl.ctn_mp, krnl.pg_arr, krnl.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn, page_ptr2page_index(edp_ptr));
                };
            }
        }
        release_endpoint_last_reference(krnl, Tracked(&mut *lctx), cpu_id, thrd_ptr, edp_ptr, index, Tracked(thread_lock_perm), Tracked(endpoint_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
        proof { assert(lctx.endpoint_lock_map() =~= old(lctx).endpoint_lock_map()); }
        return true;
    }
    drop_endpoint_descriptor_shared(krnl, Tracked(&mut *lctx), thrd_ptr, edp_ptr, index, Tracked(thread_lock_perm), Tracked(endpoint_lock_perm));
    proof { assert(lctx.endpoint_lock_map() =~= old(lctx).endpoint_lock_map()); }
    false
}

/// Drop descriptor `index` of the write-held thread `thrd_ptr` from the write-held endpoint `edp_ptr`, which other
/// descriptors still reference, and release the endpoint.
#[inline(always)]
fn drop_endpoint_descriptor_shared(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx,
    Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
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
        old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((thrd_ptr, index)),
        old(krnl).edp_mp.spec_index(edp_ptr).view().rf_counter > 1,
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
        *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, ..*old(krnl) }),
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(index as int, None),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
        final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, edp_ptr),
        final(krnl).edp_mp.spec_index(edp_ptr).view().queue.view() == old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view(),
        final(krnl).edp_mp.spec_index(edp_ptr).view().queue_state == old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state,
        final(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn,
        final(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().remove((thrd_ptr, index)),
        final(krnl).edp_mp.spec_index(edp_ptr).locking_thread() is None,
        final(krnl).edp_mp.spec_index(edp_ptr).being_killed() == old(krnl).edp_mp.spec_index(edp_ptr).being_killed(),
{
    let ghost locked = *krnl;
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr);
    }
    {
        let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm));
        thread_mut.edp_descriptors.set(index, None);
    } {
        let endpoint_mut = krnl.edp_mp.borrow_mut_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
        endpoint_mut.rf_counter = endpoint_mut.rf_counter - 1;
        endpoint_mut.owning_thrds = Ghost(endpoint_mut.owning_thrds.view().remove((thrd_ptr, index)));
    }
    proof {
        assert(typed_lock_maps_aligned(krnl, lctx) && krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by {
            lock_id_fields_eq_implies_eq(); reveal(LockedMap::typed_lock_map_aligned); reveal(<Thread as LockMajorTrait>::lock_minor_prefix);
        };
        assert(drop_endpoint_descriptor_eof_transition_framing(locked, *krnl, thrd_ptr, edp_ptr, index)) by { reveal(drop_endpoint_descriptor_eof_transition_framing); };
        drop_endpoint_descriptor_eof(locked, *krnl, thrd_ptr, edp_ptr, index);
    }
    krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
}
} // verus!
