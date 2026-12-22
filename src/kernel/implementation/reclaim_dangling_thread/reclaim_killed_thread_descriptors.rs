use vstd::prelude::*;
use crate::*;
use super::drop_endpoint_descriptor::drop_endpoint_descriptor;
#[cfg(verus_keep_ghost)]
use super::reclaim_killed_thread_chain_trace::{
    killed_thread_reclaim_partial_trace, killed_thread_reclaim_link_trace, killed_thread_reclaim_step_pre_from_k, empty_steps_implies_killed_thread_reclaim_partial_trace,
    reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace,
};

verus! {
/// Release descriptor `index` of the write-held killed thread, recording its step when it holds an endpoint.
#[inline(always)]
fn release_killed_thread_descriptor(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, index: EndpointIdx, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
)
    requires
        old(krnl).inv(),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < index ==> old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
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
        old(steps).snapshot_k() == *old(krnl),
        killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 1,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view().spec_index(cpu_id as int) == old(krnl).cpu_fp.view().view().spec_index(cpu_id as int),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
            let before = old(krnl).prc_mp.spec_index(p);
            let after = final(krnl).prc_mp.spec_index(p);
            &&& final(krnl).prc_mp.dom().contains(p)
            &&& after.view_lock() == before.view_lock()
            &&& after.is_init() == before.is_init()
            &&& after.view() == before.view()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.control() == before.control()
        },
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            let before = old(krnl).prc_mp.spec_index(killer_prc_ptr);
            let after = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.dom().contains(killer_prc_ptr)
            &&& after.view_lock() == before.view_lock()
            &&& after.is_init() == before.is_init()
            &&& after.view() == Process { quota_4k: after.view().quota_4k, ..before.view() }
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.control() == before.control()
            &&& before.view().quota_4k <= after.view().quota_4k
        },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
        },
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        forall|j: int| #![trigger final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j <= index ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        empty_steps_implies_killed_thread_reclaim_partial_trace(steps.view(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
            old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
    }
    proof { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); }
    let descriptor = *krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm)).edp_descriptors.get(index);
    if let Some(edp_ptr) = descriptor {
        release_killed_thread_held_descriptor(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, index, edp_ptr, Tracked(thread_lock_perm), killer_prc_ptr,
            Tracked(killer_process_perm));
    }
}

/// Release descriptor `index` of the write-held killed thread, which holds the endpoint `edp_ptr`, and record its step.
#[inline(always)]
fn release_killed_thread_held_descriptor(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, index: EndpointIdx, edp_ptr: RwLockEndpointPtr, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
)
    requires
        old(krnl).inv(),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < index ==> old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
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
        old(steps).snapshot_k() == *old(krnl),
        killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 1,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view()[cpu_id as int] == old(krnl).cpu_fp.view().view()[cpu_id as int],
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
            let before = old(krnl).prc_mp.spec_index(p);
            let after = final(krnl).prc_mp.spec_index(p);
            &&& final(krnl).prc_mp.dom().contains(p)
            &&& after.view_lock() == before.view_lock()
            &&& after.is_init() == before.is_init()
            &&& after.view() == before.view()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.control() == before.control()
        },
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            let before = old(krnl).prc_mp.spec_index(killer_prc_ptr);
            let after = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.dom().contains(killer_prc_ptr)
            &&& after.view_lock() == before.view_lock()
            &&& after.is_init() == before.is_init()
            &&& after.view() == Process { quota_4k: after.view().quota_4k, ..before.view() }
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.control() == before.control()
            &&& before.view().quota_4k <= after.view().quota_4k
        },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
        },
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        forall|j: int| #![trigger final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j <= index ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        empty_steps_implies_killed_thread_reclaim_partial_trace(steps.view(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
            old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
    }
    proof { assert(krnl.edp_mp.dom().contains(edp_ptr)) by { thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, thrd_ptr, index); }; }
    let ghost drop_pre = *krnl;
    let ghost drop_lctx = *lctx;
    let released = drop_endpoint_descriptor(krnl, Tracked(&mut *lctx), cpu_id, thrd_ptr, edp_ptr, index, Tracked(thread_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
    proof {
        drop_pre.thrd_mp.typed_lock_map_aligned_write_at(drop_lctx.thread_lock_map(), drop_lctx.thread_id(), thrd_ptr);
        let dropped = *krnl;
        assert(kernel_k_to_kernel_u(drop_pre) != kernel_k_to_kernel_u(dropped)) by {
            if released {
                endpoint_pages_wf_page_at(drop_pre.edp_mp, drop_pre.pg_arr, edp_ptr);
                if let Some(killer_prc_ptr) = killer_prc_ptr {
                    container_process_wf_process_at(drop_pre.ctn_mp, drop_pre.prc_mp, killer_prc_ptr);
                    drop_pre.prc_mp.typed_lock_map_aligned_write_at(drop_lctx.process_lock_map(), drop_lctx.thread_id(), killer_prc_ptr);
                    assert(drop_pre.ctn_mp.spec_index(drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr)
                        == (drop_pre.pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)) by {
                        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
                        container_owned_pages_wf_at(drop_pre.ctn_mp, drop_pre.pg_arr, drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn, page_ptr2page_index(edp_ptr));
                    };
                }
                kernel_killed_thread_last_descriptor_released_implies_u_step(&drop_pre, &dropped, cpu_id, thrd_ptr, edp_ptr, index, killer_prc_ptr);
            } else {
                kernel_killed_thread_descriptor_dropped_implies_u_step(&drop_pre, &dropped, cpu_id, thrd_ptr, edp_ptr, index);
            }
        };
        let before = steps.view();
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(),
            old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
            if released {
                endpoint_pages_wf_page_at(drop_pre.edp_mp, drop_pre.pg_arr, edp_ptr);
                if let Some(killer_prc_ptr) = killer_prc_ptr {
                    container_process_wf_process_at(drop_pre.ctn_mp, drop_pre.prc_mp, killer_prc_ptr);
                    drop_pre.prc_mp.typed_lock_map_aligned_write_at(drop_lctx.process_lock_map(), drop_lctx.thread_id(), killer_prc_ptr);
                    assert(drop_pre.ctn_mp.spec_index(drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr)
                        == (drop_pre.pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)) by {
                        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
                        container_owned_pages_wf_at(drop_pre.ctn_mp, drop_pre.pg_arr, drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn, page_ptr2page_index(edp_ptr));
                    };
                }
                kernel_killed_thread_last_descriptor_released_implies_u_step(&drop_pre, &dropped, cpu_id, thrd_ptr, edp_ptr, index, killer_prc_ptr);
            } else {
                kernel_killed_thread_descriptor_dropped_implies_u_step(&drop_pre, &dropped, cpu_id, thrd_ptr, edp_ptr, index);
            }
            thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id);
            cpu_trap_frame_wf_at(old(krnl).cpu_trap_frame.view().view(), old(krnl).cpu_arr, cpu_id);
            container_thread_wf_thread_at(drop_pre.ctn_mp, drop_pre.thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
            killed_thread_reclaim_step_pre_from_k(&drop_pre, old(krnl), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom());
            reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
                old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
        };
    }
}

/// Release every descriptor of the write-held killed thread `thrd_ptr`, one step per descriptor holding an endpoint.
pub(super) fn release_killed_thread_descriptors(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    Tracked(thread_lock_perm): Tracked<&LockPerm>,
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
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k() == *old(krnl),
        killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + MAX_NUM_ENDPOINT_DESCRIPTORS,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view().spec_index(cpu_id as int) == old(krnl).cpu_fp.view().view().spec_index(cpu_id as int),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
            let before = old(krnl).prc_mp.spec_index(p);
            let after = final(krnl).prc_mp.spec_index(p);
            &&& final(krnl).prc_mp.dom().contains(p)
            &&& after.view_lock() == before.view_lock()
            &&& after.is_init() == before.is_init()
            &&& after.view() == before.view()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.control() == before.control()
        },
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            let before = old(krnl).prc_mp.spec_index(killer_prc_ptr);
            let after = final(krnl).prc_mp.spec_index(killer_prc_ptr);
            &&& final(krnl).prc_mp.dom().contains(killer_prc_ptr)
            &&& after.view_lock() == before.view_lock()
            &&& after.is_init() == before.is_init()
            &&& after.view() == Process { quota_4k: after.view().quota_4k, ..before.view() }
            &&& after.view_rodata() == before.view_rodata()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.control() == before.control()
            &&& before.view().quota_4k <= after.view().quota_4k
        },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
        },
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        forall|j: int| #![trigger final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    let mut index: EndpointIdx = 0;
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        empty_steps_implies_killed_thread_reclaim_partial_trace(steps.view(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
            old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
    }
    while index < MAX_NUM_ENDPOINT_DESCRIPTORS
        invariant
            0 <= index <= MAX_NUM_ENDPOINT_DESCRIPTORS,
            krnl.inv(),
            (killer_prc_ptr is Some) == (killer_process_perm is Some),
            krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
                && krnl.thrd_mp.spec_index(krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
                && krnl.thrd_mp.spec_index(krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
                ==> krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc,
            killer_prc_ptr matches Some(killer_prc_ptr) ==> {
                &&& krnl.prc_mp.dom().contains(killer_prc_ptr)
                &&& krnl.prc_mp.spec_index(killer_prc_ptr).view().state.view() is Running
                &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
                &&& typed_lock_map_contains_mode(lctx.process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
                &&& killer_process_perm->Some_0.state() is WriteLock
                &&& killer_process_perm->Some_0.thread_id() == lctx.thread_id()
                &&& killer_process_perm->Some_0.token() == krnl.prc_mp.spec_index(killer_prc_ptr).locking_thread()->Write_lock_id
                &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
                &&& krnl.thrd_mp.dom().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
                &&& krnl.thrd_mp.spec_index(krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
                &&& krnl.thrd_mp.spec_index(krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            },
            typed_lock_maps_aligned(krnl, lctx),
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.lock_phase() is Acquire,
            steps.snapshot_k() == *krnl,
            old(steps).view().len() <= steps.view().len() <= old(steps).view().len() + index,
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kernel_steps_prefix_unchanged(old(steps).view(), steps.view()),
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            krnl.cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
            old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> krnl.cpu_trap_frame.view().view().dom().contains(cpu_id) && krnl.cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
            krnl.cpu_fp.view().view().spec_index(cpu_id as int) == old(krnl).cpu_fp.view().view().spec_index(cpu_id as int),
            held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx)),
            forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
                let before = old(krnl).prc_mp.spec_index(p);
                let after = krnl.prc_mp.spec_index(p);
                &&& krnl.prc_mp.dom().contains(p)
                &&& after.view_lock() == before.view_lock()
                &&& after.is_init() == before.is_init()
                &&& after.view() == before.view()
                &&& after.view_rodata() == before.view_rodata()
                &&& after.locking_thread() == before.locking_thread()
                &&& after.control() == before.control()
            },
            killer_prc_ptr matches Some(killer_prc_ptr) ==> {
                let before = old(krnl).prc_mp.spec_index(killer_prc_ptr);
                let after = krnl.prc_mp.spec_index(killer_prc_ptr);
                &&& krnl.prc_mp.dom().contains(killer_prc_ptr)
                &&& after.view_lock() == before.view_lock()
                &&& after.is_init() == before.is_init()
                &&& after.view() == Process { quota_4k: after.view().quota_4k, ..before.view() }
                &&& after.view_rodata() == before.view_rodata()
                &&& after.locking_thread() == before.locking_thread()
                &&& after.control() == before.control()
                &&& before.view().quota_4k <= after.view().quota_4k
            },
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] #![trigger krnl.ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            },
            typed_lock_maps_unchanged(old(lctx), lctx),
            killed_thread_reclaim_lock_context(*krnl, *lctx),
            held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![thrd_ptr]),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            forall|j: int| #![trigger krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
                0 <= j < index ==> krnl.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
            old(krnl).inv(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(lctx).lock_phase() is Acquire,
            cpu_id == old(lctx).cpu_id(),
            old(steps).snapshot_k() == *old(krnl),
            killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
            lctx.cpu_lock_map().dom().contains(cpu_id),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            thread_lock_perm.state() is WriteLock,
            thread_lock_perm.thread_id() == old(lctx).thread_id(),
            thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        decreases MAX_NUM_ENDPOINT_DESCRIPTORS - index,
    {
        let ghost iter_k = *krnl;
        let ghost iter_steps = steps.view();
        release_killed_thread_descriptor(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, index,
            Tracked(thread_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
        proof {
            assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id,
                old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
                held_kernel_objects_unchanged_reflexive(old(krnl), old(lctx)); thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id);
                cpu_trap_frame_wf_at(old(krnl).cpu_trap_frame.view().view(), old(krnl).cpu_arr, cpu_id);
                container_thread_wf_thread_at(iter_k.ctn_mp, iter_k.thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
                killed_thread_reclaim_step_pre_from_k(&iter_k, old(krnl), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom());
                killed_thread_reclaim_link_trace(steps.view(), old(steps).view().len() as int, iter_steps, kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(iter_k), cpu_id,
                    old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            };
        }
        index = index + 1;
    }
}
} // verus!
