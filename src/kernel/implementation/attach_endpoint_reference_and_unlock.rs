use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::attach_endpoint_reference_and_unlock_eof::{attach_endpoint_reference_and_unlock_eof, attach_endpoint_reference_and_unlock_eof_transition_framing};

verus! {
    pub fn attach_endpoint_reference_and_unlock(
        krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, current_thrd_ptr: RwLockThreadPtr,
        Tracked(lctx): Tracked<&mut LocalContext>, Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<LockPerm>,
    )
        requires
            old(krnl).inv(),
            old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
            !(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is KILLED),
            current_thrd_ptr != thrd_ptr,
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).is_init(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.wf(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.spec_index(0) is None,
            old(krnl).edp_mp.dom().contains(edp_ptr),
            {
                ||| old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn
                ||| old(krnl).ctn_mp.spec_index(old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn).view_ghost().subtree_set.view().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)
            },
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == old(lctx).thread_id(),
            thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            endpoint_lock_perm.state() is WriteLock,
            endpoint_lock_perm.thread_id() == old(lctx).thread_id(),
            endpoint_lock_perm.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            old(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, thrd_ptr],
            old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(krnl).inv(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(0, Some(edp_ptr)),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(krnl).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            final(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().insert((thrd_ptr, 0usize)),
            final(krnl).edp_mp.spec_index(edp_ptr).view().queue.view() == old(krnl).edp_mp.spec_index(edp_ptr).view().queue.view(),
            final(krnl).edp_mp.spec_index(edp_ptr).view().queue_state == old(krnl).edp_mp.spec_index(edp_ptr).view().queue_state,
            final(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn == old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn,
            final(krnl).edp_mp.spec_index(edp_ptr).being_killed() == old(krnl).edp_mp.spec_index(edp_ptr).being_killed(),
            final(krnl).edp_mp.spec_index(edp_ptr).view().rf_counter == old(krnl).edp_mp.spec_index(edp_ptr).view().rf_counter + 1,
            final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
            final(krnl).edp_mp.spec_index(edp_ptr).locking_thread() is None,
            final(krnl).thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr),
            final(krnl).edp_mp.lock_id_by_key(edp_ptr) == old(krnl).edp_mp.lock_id_by_key(edp_ptr),
            final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
            final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, edp_ptr),
            *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, ..*old(krnl) }),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            final(lctx).page_lock_map() == old(lctx).page_lock_map(),
            final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(thrd_ptr),
            final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map().remove(edp_ptr),
            final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
            final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
            final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
            final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
            final(lctx).container_lock_map() == old(lctx).container_lock_map(),
            final(lctx).process_lock_map() == old(lctx).process_lock_map(),
            final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
            final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
            final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
            final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
            final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
            final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
            final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
            final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
            final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
            final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
    {
        proof {
            assert({
                &&& !krnl.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((thrd_ptr, 0))
                &&& krnl.edp_mp.spec_index(edp_ptr).view().rf_counter < usize::MAX
            }) by { thread_endpoint_descriptors_wf_endpoint_at(krnl.thrd_mp, krnl.edp_mp, edp_ptr, thrd_ptr, 0); endpoint_ref_counter_bounded(&*krnl, edp_ptr); };
        }
        proof {
            assert(krnl.thrd_mp.perms_wf()) by { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); };
            assert(krnl.edp_mp.perms_wf() && krnl.edp_mp.spec_index(edp_ptr).is_init()) by { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr); };
        }
        {
            let thread_mut = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
            thread_mut.edp_descriptors.set(0, Some(edp_ptr));
        } {
            let endpoint_mut = krnl.edp_mp.borrow_mut_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
            endpoint_mut.rf_counter = endpoint_mut.rf_counter + 1;
            endpoint_mut.owning_thrds = Ghost(endpoint_mut.owning_thrds.view().insert((thrd_ptr, 0)));
        }

        proof {
            assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == old(krnl).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); };
            assert(attach_endpoint_reference_and_unlock_eof_transition_framing(*old(krnl), *krnl, thrd_ptr, edp_ptr)) by { reveal(attach_endpoint_reference_and_unlock_eof_transition_framing); };
            attach_endpoint_reference_and_unlock_eof(*old(krnl), *krnl, thrd_ptr, edp_ptr);
        }
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
    }
}
