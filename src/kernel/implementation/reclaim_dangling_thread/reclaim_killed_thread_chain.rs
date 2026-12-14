use vstd::prelude::*;
use crate::*;
use super::reclaim_dangling_thread::reclaim_dangling_thread;
use super::take_over_dangling_caller::take_over_dangling_caller;
use super::wake_waiting_reply_caller::wake_waiting_reply_caller;
use super::drop_endpoint_descriptor::drop_endpoint_descriptor;
use super::reclaim_killed_thread_chain_link::reclaim_killed_thread_link;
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
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        (killer_prc_ptr is None ==> held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx))),
        forall|p: RwLockProcessPtr|
            #![trigger old(lctx).process_lock_map().dom().contains(p)]
            #![trigger old(krnl).prc_mp.spec_index(p)]
            #![trigger final(krnl).prc_mp.spec_index(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> {
                let before = old(krnl).prc_mp.spec_index(p);
                let after = final(krnl).prc_mp.spec_index(p);
                &&& final(krnl).prc_mp.dom().contains(p)
                &&& after.view_lock() == before.view_lock()
                &&& after.is_init() == before.is_init()
                &&& after.view() == if killer_prc_ptr == Some(p) { Process { quota_4k: after.view().quota_4k, ..before.view() } } else { before.view() }
                &&& after.view_rodata() == before.view_rodata()
                &&& after.locking_thread() == before.locking_thread()
                &&& after.control() == before.control()
                &&& killer_prc_ptr == Some(p) ==> before.view().quota_4k <= after.view().quota_4k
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
        proof { assert(krnl.edp_mp.dom().contains(edp_ptr)) by { thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, thrd_ptr, index); }; }
        let ghost drop_pre = *krnl;
        let ghost drop_lctx = *lctx;
        let released = drop_endpoint_descriptor(krnl, Tracked(&mut *lctx), cpu_id, thrd_ptr, edp_ptr, index, Tracked(thread_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
        proof {
            drop_pre.thrd_mp.typed_lock_map_aligned_write_at(drop_lctx.thread_lock_map(), drop_lctx.thread_id(), thrd_ptr);
            if released {
                endpoint_pages_wf_page_at(drop_pre.edp_mp, drop_pre.pg_arr, edp_ptr);
                if let Some(killer_prc_ptr) = killer_prc_ptr {
                    container_process_wf_process_at(drop_pre.ctn_mp, drop_pre.prc_mp, killer_prc_ptr);
                    drop_pre.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), killer_prc_ptr);
                    assert(drop_pre.ctn_mp.spec_index(drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(edp_ptr)
                        == (drop_pre.pg_arr.spec_index(page_ptr2page_index(edp_ptr)).view().view().owning_ctn == drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)) by {
                        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
                        container_owned_pages_wf_at(drop_pre.ctn_mp, drop_pre.pg_arr, drop_pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn, page_ptr2page_index(edp_ptr));
                    };
                }
                kernel_killed_thread_last_descriptor_released_implies_u_step(&drop_pre, &*krnl, cpu_id, thrd_ptr, edp_ptr, index, killer_prc_ptr);
            } else {
                kernel_killed_thread_descriptor_dropped_implies_u_step(&drop_pre, &*krnl, cpu_id, thrd_ptr, edp_ptr, index);
            }
            let before = steps.view();
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(),
                old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
                thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id);
                cpu_trap_frame_wf_at(old(krnl).cpu_trap_frame.view().view(), old(krnl).cpu_arr, cpu_id);
                container_thread_wf_thread_at(drop_pre.ctn_mp, drop_pre.thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
                killed_thread_reclaim_step_pre_from_k(&drop_pre, old(krnl), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom());
                reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
                    old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            };
        }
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
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        (killer_prc_ptr is None ==> held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx))),
        forall|p: RwLockProcessPtr|
            #![trigger old(lctx).process_lock_map().dom().contains(p)]
            #![trigger old(krnl).prc_mp.spec_index(p)]
            #![trigger final(krnl).prc_mp.spec_index(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> {
                let before = old(krnl).prc_mp.spec_index(p);
                let after = final(krnl).prc_mp.spec_index(p);
                &&& final(krnl).prc_mp.dom().contains(p)
                &&& after.view_lock() == before.view_lock()
                &&& after.is_init() == before.is_init()
                &&& after.view() == if killer_prc_ptr == Some(p) { Process { quota_4k: after.view().quota_4k, ..before.view() } } else { before.view() }
                &&& after.view_rodata() == before.view_rodata()
                &&& after.locking_thread() == before.locking_thread()
                &&& after.control() == before.control()
                &&& killer_prc_ptr == Some(p) ==> before.view().quota_4k <= after.view().quota_4k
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
            held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx)),
            (killer_prc_ptr is None ==> held_processes_unchanged(old(krnl).prc_mp, krnl.prc_mp, old(lctx))),
            forall|p: RwLockProcessPtr|
                #![trigger old(lctx).process_lock_map().dom().contains(p)]
                #![trigger old(krnl).prc_mp.spec_index(p)]
                #![trigger krnl.prc_mp.spec_index(p)]
                old(lctx).process_lock_map().dom().contains(p) ==> {
                    let before = old(krnl).prc_mp.spec_index(p);
                    let after = krnl.prc_mp.spec_index(p);
                    &&& krnl.prc_mp.dom().contains(p)
                    &&& after.view_lock() == before.view_lock()
                    &&& after.is_init() == before.is_init()
                    &&& after.view() == if killer_prc_ptr == Some(p) { Process { quota_4k: after.view().quota_4k, ..before.view() } } else { before.view() }
                    &&& after.view_rodata() == before.view_rodata()
                    &&& after.locking_thread() == before.locking_thread()
                    &&& after.control() == before.control()
                    &&& killer_prc_ptr == Some(p) ==> before.view().quota_4k <= after.view().quota_4k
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

/// Release the caller of the write-held killed thread `thrd_ptr`, if any, in one step: wake a caller waiting for the
/// reply on shard `cpu_id` of its container, or take over the dangling thread of a killed caller and return it write-held.
pub fn release_killed_thread_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    Tracked(thread_lock_perm): Tracked<&LockPerm>,
) -> (ret: (Option<RwLockThreadPtr>, Tracked<Option<LockPerm>>))
    requires
        old(krnl).inv(),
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
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
            old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is KILLED) || old(krnl).thrd_mp.spec_index(held_thread).being_killed() || held_thread == thrd_ptr,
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
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        ret.0 is None ==> typed_lock_maps_unchanged(old(lctx), final(lctx)),
        ret.0 matches Some(caller_ptr) ==> {
            &&& ret.1.view() is Some
            &&& caller_ptr != thrd_ptr
            &&& !old(lctx).thread_lock_map().dom().contains(caller_ptr)
            &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(caller_ptr), TypedHeldLock { lock_id: final(krnl).thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write })
            &&& final(krnl).thrd_mp.dom().contains(caller_ptr)
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().state is KILLED
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().callee is None
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().call_depth.view() + 1 == old(krnl).thrd_mp.spec_index(thrd_ptr).view().call_depth.view()
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().prc_linkedlist_node.is_init()
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty()
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty()
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().quota_4k == 0
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().quota_2m == 0
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().quota_1g == 0
            &&& ret.1.view()->Some_0.state() is WriteLock
            &&& ret.1.view()->Some_0.thread_id() == old(lctx).thread_id()
            &&& ret.1.view()->Some_0.token() == final(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id
        },
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        empty_steps_implies_killed_thread_reclaim_partial_trace(steps.view(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
            old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    }
    let caller = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm)).caller;
    if caller.is_none() {
        return (None, Tracked(None));
    }
    let caller_ptr = caller.unwrap();
    proof {
        assert({
            &&& krnl.thrd_mp.dom().contains(caller_ptr)
            &&& caller_ptr != thrd_ptr
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().state.is_reply_waiting()
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr)
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().owning_ctn == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
            &&& krnl.thrd_mp.spec_index(thrd_ptr).view().call_depth.view() == krnl.thrd_mp.spec_index(caller_ptr).view().call_depth.view() + 1
            &&& !lctx.thread_lock_map().dom().contains(caller_ptr)
        }) by { thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr); };
        assert(!krnl.thrd_mp.spec_index(caller_ptr).being_killed()) by { process_thread_wf_killed_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); };
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, caller_ptr);
    }
    let ghost section_pre = *krnl;
    let Tracked(caller_lock_perm) = krnl.wlock_killed_chain_caller(caller_ptr, Tracked(&mut *lctx)).unwrap();
    proof { thread_objects_wf_at(krnl.thrd_mp, caller_ptr); }
    let (caller_dangling, caller_in_interrupt) = match krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).state {
        ThreadState::DANGLING => (true, false),
        ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
        _ => (false, false),
    };
    if caller_dangling {
        take_over_dangling_caller(krnl, Tracked(&mut *lctx), thrd_ptr, caller_ptr, Tracked(thread_lock_perm), Tracked(&caller_lock_perm));
        proof {
            kernel_killed_thread_dangling_caller_taken_over_implies_u_step(&section_pre, &*krnl, thrd_ptr, caller_ptr, cpu_id);
            assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map().insert(caller_ptr, TypedHeldLock { lock_id: krnl.thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write }));
            let before = steps.view();
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
                thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id);
                container_thread_wf_thread_at(old(krnl).ctn_mp, old(krnl).thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
                killed_thread_reclaim_step_pre_from_k(old(krnl), old(krnl), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom());
                reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
                    old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            };
        }
        (Some(caller_ptr), Tracked(Some(caller_lock_perm)))
    } else {
        let ctn_ptr = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).owning_ctn;
        let result = if caller_in_interrupt { RetValueType::EndThread } else { RetValueType::ErrorIpcCalleeExited };
        wake_waiting_reply_caller(krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, thrd_ptr, caller_ptr, result, Tracked(thread_lock_perm), Tracked(caller_lock_perm));
        proof {
            kernel_killed_thread_caller_woken_implies_u_step(&section_pre, &*krnl, cpu_id, thrd_ptr, caller_ptr);
            assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map());
            let before = steps.view();
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
                thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id);
                container_thread_wf_thread_at(old(krnl).ctn_mp, old(krnl).thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
                killed_thread_reclaim_step_pre_from_k(old(krnl), old(krnl), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom());
                reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
                    old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            };
        }
        (None, Tracked(None))
    }
}

/// Reclaim the write-held killed thread `thrd_ptr` and every killed caller it takes over, one step per change:
/// release each descriptor, wake a caller waiting for the reply or take over the dangling thread of a killed caller, reclaim the
/// thread, and continue with a taken-over caller.
pub fn reclaim_killed_thread_chain(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    Tracked(thread_lock_perm): Tracked<LockPerm>,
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
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().callee is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.is_init(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == 0,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == 0,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == 0,
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
            old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is KILLED) || old(krnl).thrd_mp.spec_index(held_thread).being_killed() || held_thread == thrd_ptr,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() < final(steps).view().len() <= old(steps).view().len() + 34 * (old(krnl).thrd_mp.spec_index(thrd_ptr).view().call_depth.view() + 1),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        (killer_prc_ptr is None ==> held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx))),
        forall|p: RwLockProcessPtr|
            #![trigger old(lctx).process_lock_map().dom().contains(p)]
            #![trigger old(krnl).prc_mp.spec_index(p)]
            #![trigger final(krnl).prc_mp.spec_index(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> {
                let before = old(krnl).prc_mp.spec_index(p);
                let after = final(krnl).prc_mp.spec_index(p);
                &&& final(krnl).prc_mp.dom().contains(p)
                &&& after.view_lock() == before.view_lock()
                &&& after.is_init() == before.is_init()
                &&& after.view() == if killer_prc_ptr == Some(p) { Process { quota_4k: after.view().quota_4k, ..before.view() } } else { before.view() }
                &&& after.view_rodata() == before.view_rodata()
                &&& after.locking_thread() == before.locking_thread()
                &&& after.control() == before.control()
                &&& killer_prc_ptr == Some(p) ==> before.view().quota_4k <= after.view().quota_4k
            },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
        },
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    let mut cur = thrd_ptr;
    let tracked mut cur_perm = thread_lock_perm;
    proof {
        held_kernel_objects_unchanged_reflexive(&*krnl, &*lctx);
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        empty_steps_implies_killed_thread_reclaim_partial_trace(steps.view(), kernel_k_to_kernel_u(*old(krnl)), cpu_id,
            old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
    }
    loop
        invariant_except_break
            krnl.thrd_mp.dom().contains(cur),
            krnl.thrd_mp.spec_index(cur).view().state is KILLED,
            krnl.thrd_mp.spec_index(cur).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
            typed_lock_map_contains_mode(lctx.thread_lock_map(), cur, TypedLockMode::Write),
            lctx.thread_lock_map().remove(cur) =~= old(lctx).thread_lock_map().remove(thrd_ptr),
            lctx.thread_lock_map() == old(lctx).thread_lock_map().remove(thrd_ptr).insert(cur, lctx.thread_lock_map()[cur]),
            cur == thrd_ptr || !old(lctx).thread_lock_map().dom().contains(cur),
            cur_perm.state() is WriteLock,
            cur_perm.thread_id() == lctx.thread_id(),
            cur_perm.token() == krnl.thrd_mp.spec_index(cur).locking_thread()->Write_lock_id,
            krnl.thrd_mp.spec_index(cur).view().callee is None,
            krnl.thrd_mp.spec_index(cur).view().prc_linkedlist_node.is_init(),
            krnl.thrd_mp.spec_index(cur).view().temp_alloc_empty(),
            krnl.thrd_mp.spec_index(cur).view().reserved_pcid.view() is None,
            krnl.thrd_mp.spec_index(cur).view().free_quota_pending_empty(),
            krnl.thrd_mp.spec_index(cur).view().quota_4k == 0,
            krnl.thrd_mp.spec_index(cur).view().quota_2m == 0,
            krnl.thrd_mp.spec_index(cur).view().quota_1g == 0,
            steps.view().len() + 34 * krnl.thrd_mp.spec_index(cur).view().call_depth.view() <= old(steps).view().len() + 34 * old(krnl).thrd_mp.spec_index(thrd_ptr).view().call_depth.view(),
            forall|held_thread: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(held_thread)]
                lctx.thread_lock_map().dom().contains(held_thread) ==> !(krnl.thrd_mp.spec_index(held_thread).view().state is KILLED) || krnl.thrd_mp.spec_index(held_thread).being_killed() || held_thread == cur,
        invariant
            old(krnl).inv(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            cpu_id == old(lctx).cpu_id(),
            killed_thread_reclaim_lock_context(*old(krnl), *old(lctx)),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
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
            old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kernel_steps_prefix_unchanged(old(steps).view(), steps.view()),
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            krnl.cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
            old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) ==> krnl.cpu_trap_frame.view().view().dom().contains(cpu_id) && krnl.cpu_trap_frame.view().view()[cpu_id] == old(krnl).cpu_trap_frame.view().view()[cpu_id],
            held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx)),
            (killer_prc_ptr is None ==> held_processes_unchanged(old(krnl).prc_mp, krnl.prc_mp, old(lctx))),
            forall|p: RwLockProcessPtr|
                #![trigger old(lctx).process_lock_map().dom().contains(p)]
                #![trigger old(krnl).prc_mp.spec_index(p)]
                #![trigger krnl.prc_mp.spec_index(p)]
                old(lctx).process_lock_map().dom().contains(p) ==> {
                    let before = old(krnl).prc_mp.spec_index(p);
                    let after = krnl.prc_mp.spec_index(p);
                    &&& krnl.prc_mp.dom().contains(p)
                    &&& after.view_lock() == before.view_lock()
                    &&& after.is_init() == before.is_init()
                    &&& after.view() == if killer_prc_ptr == Some(p) { Process { quota_4k: after.view().quota_4k, ..before.view() } } else { before.view() }
                    &&& after.view_rodata() == before.view_rodata()
                    &&& after.locking_thread() == before.locking_thread()
                    &&& after.control() == before.control()
                    &&& killer_prc_ptr == Some(p) ==> before.view().quota_4k <= after.view().quota_4k
                },
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] #![trigger krnl.ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            },
            killed_thread_reclaim_lock_context(*krnl, *lctx),
            held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![thrd_ptr]),
            lctx.page_lock_map() == old(lctx).page_lock_map(),
            lctx.cpu_lock_map() == old(lctx).cpu_lock_map(),
            lctx.pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
            lctx.cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
            lctx.container_lock_map() == old(lctx).container_lock_map(),
            lctx.process_lock_map() == old(lctx).process_lock_map(),
            lctx.endpoint_lock_map() == old(lctx).endpoint_lock_map(),
            lctx.scheduler_lock_map() == old(lctx).scheduler_lock_map(),
            lctx.pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
            lctx.pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
            lctx.cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
            lctx.pagetable_lock_map() == old(lctx).pagetable_lock_map(),
            lctx.pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
            lctx.iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
            lctx.iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
            lctx.allocator_quota_4k_lock_map() == old(lctx).allocator_quota_4k_lock_map(),
            lctx.allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map(),
            lctx.allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
            lctx.allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
            lctx.allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
            killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        ensures
            typed_lock_maps_removed(old(lctx), lctx, KernelObjId::Thread(thrd_ptr)),
            old(steps).view().len() < steps.view().len() <= old(steps).view().len() + 34 * (old(krnl).thrd_mp.spec_index(thrd_ptr).view().call_depth.view() + 1),
        decreases krnl.thrd_mp.spec_index(cur).view().call_depth.view(),
    {
        let ghost iter_k = *krnl;
        let ghost iter_steps = steps.view();
        let (next, Tracked(next_perm)) = reclaim_killed_thread_link(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, cur, Tracked(cur_perm), killer_prc_ptr, Tracked(killer_process_perm));
        proof {
            assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
                let processes = old(lctx).process_lock_map().dom();
                let containers = old(lctx).container_lock_map().dom();
                held_kernel_objects_unchanged_reflexive(old(krnl), old(lctx)); thread_cpu_wf_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id);
                cpu_trap_frame_wf_at(old(krnl).cpu_trap_frame.view().view(), old(krnl).cpu_arr, cpu_id);
                container_thread_wf_thread_at(iter_k.ctn_mp, iter_k.thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
                killed_thread_reclaim_step_pre_from_k(&iter_k, old(krnl), cpu_id, processes, containers);
                killed_thread_reclaim_link_trace(steps.view(), old(steps).view().len() as int, iter_steps, kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(iter_k), cpu_id, processes, containers,
                    old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            };
        }
        if let Some(caller_ptr) = next {
            cur = caller_ptr;
            proof {
                cur_perm = next_perm.tracked_unwrap();
            }
        } else {
            break;
        }
    }
}
} // verus!
