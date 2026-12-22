use vstd::prelude::*;
use crate::*;
use super::reclaim_dangling_thread::reclaim_dangling_thread;
use super::reclaim_killed_thread_chain::release_killed_thread_caller;
use super::reclaim_killed_thread_descriptors::release_killed_thread_descriptors;
#[cfg(verus_keep_ghost)]
use super::reclaim_killed_thread_chain_trace::{
    killed_thread_reclaim_partial_trace, killed_thread_reclaim_chain_trace, killed_thread_reclaim_step_pre_from_k, empty_steps_implies_killed_thread_reclaim_partial_trace,
};

verus! {
/// Reclaim one link of a killed thread chain: release every descriptor of the write-held killed thread `thrd_ptr`,
/// release its caller, and reclaim the thread; returns no thread.
pub(super) fn reclaim_killed_thread_link(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    Tracked(thread_lock_perm): Tracked<LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (ret: (Option<RwLockThreadPtr>, Tracked<Option<LockPerm>>))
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
        old(steps).view().len() < final(steps).view().len() <= old(steps).view().len() + 35,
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
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_quota_4k_lock_map() == old(lctx).allocator_quota_4k_lock_map(),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map(),
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        ret.0 is None,
        ret.0 is None ==> final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(thrd_ptr),
        ret.0 matches Some(caller_ptr) ==> {
            &&& ret.1.view() is Some
            &&& !old(lctx).thread_lock_map().dom().contains(caller_ptr)
            &&& final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(thrd_ptr).insert(caller_ptr, final(lctx).thread_lock_map()[caller_ptr])
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write)
            &&& final(krnl).thrd_mp.dom().contains(caller_ptr)
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().state is KILLED
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().callee is None
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn
            &&& final(krnl).thrd_mp.spec_index(caller_ptr).view().caller is None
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
            &&& forall|held_thread: RwLockThreadPtr| #![trigger final(lctx).thread_lock_map().dom().contains(held_thread)] final(lctx).thread_lock_map().dom().contains(held_thread)
                ==> !(final(krnl).thrd_mp.spec_index(held_thread).view().state is KILLED) || final(krnl).thrd_mp.spec_index(held_thread).being_killed() || held_thread == caller_ptr
        },
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    hide(Set::is_empty);
    let ghost iter_steps = steps.view();
    proof { thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); }
    release_killed_thread_descriptors(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(&thread_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost caller_k = *krnl;
    let ghost desc_steps = steps.view();
    release_killed_thread_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(&thread_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost caller_steps = steps.view();
    proof { krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr); }
    reclaim_dangling_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_lock_perm), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost reclaim_snap = steps.snapshot_k();
    let ghost reclaimed_k = *krnl;
    proof {
        if let Some(killer_prc_ptr) = killer_prc_ptr {
            assert(reclaim_snap.prc_mp.spec_index(killer_prc_ptr).wlocked_by_thread(cpu_id)
                && reclaim_snap.ctn_mp.dom().contains(reclaim_snap.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)) by {
                krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), killer_prc_ptr);
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, killer_prc_ptr);
                reveal(kernel_dangling_thread_reclaimed_fields);
            };
        }
        kernel_dangling_thread_reclaimed_implies_u_step(&reclaim_snap, &*krnl, cpu_id, thrd_ptr, killer_prc_ptr);
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(*old(krnl)), cpu_id, old(lctx).process_lock_map().dom(), old(lctx).container_lock_map().dom(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn)) by {
            let processes = old(lctx).process_lock_map().dom();
            let containers = old(lctx).container_lock_map().dom();
            held_kernel_objects_unchanged_reflexive(old(krnl), old(lctx)); cpu_trap_frame_wf_at(old(krnl).cpu_trap_frame.view().view(), old(krnl).cpu_arr, cpu_id);
            container_thread_wf_thread_at(caller_k.ctn_mp, caller_k.thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
            killed_thread_reclaim_step_pre_from_k(&caller_k, old(krnl), cpu_id, processes, containers);
            container_thread_wf_thread_at(reclaimed_k.ctn_mp, reclaimed_k.thrd_mp, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
            killed_thread_reclaim_step_pre_from_k(&reclaim_snap, old(krnl), cpu_id, processes, containers);
            empty_steps_implies_killed_thread_reclaim_partial_trace(iter_steps, kernel_k_to_kernel_u(*old(krnl)), cpu_id, processes, containers, old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
            killed_thread_reclaim_chain_trace(steps.view(), old(steps).view().len() as int, iter_steps, desc_steps, caller_steps, kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(caller_k), cpu_id, processes, containers, old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
        };
    }
    (None, Tracked(None))
}
} // verus!
