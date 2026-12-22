use vstd::prelude::*;
use crate::*;
use super::free_dead_caller::free_dead_caller;
use super::wake_waiting_reply_caller::wake_waiting_reply_caller;
#[cfg(verus_keep_ghost)]
use super::reclaim_killed_thread_chain_trace::{
    killed_thread_reclaim_partial_trace, killed_thread_reclaim_step_pre_from_k, empty_steps_implies_killed_thread_reclaim_partial_trace,
    reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace,
};

verus! {
/// `release_killed_thread_caller` from the state after the caller `caller_ptr` of the write-held killed thread `thrd_ptr`, dangling
/// (`caller_dangling`) or waiting for its reply, was write-locked; `pre_k` and `pre_lctx` are the state and context before that lock.
#[inline(always)]
pub(super) fn release_killed_thread_locked_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    caller_ptr: RwLockThreadPtr, caller_dangling: bool, caller_in_interrupt: bool, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>,
)
    requires
        pre_k.inv(),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            && pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            && pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            ==> pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& pre_k.prc_mp.dom().contains(killer_prc_ptr)
            &&& pre_k.prc_mp.spec_index(killer_prc_ptr).view().state.view() is Running
            &&& pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& typed_lock_map_contains_mode(pre_lctx.process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == pre_lctx.thread_id()
            &&& killer_process_perm->Some_0.token() == pre_k.prc_mp.spec_index(killer_prc_ptr).locking_thread()->Write_lock_id
            &&& pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& pre_k.thrd_mp.dom().contains(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
            &&& pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
        },
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        pre_lctx.lock_phase() is Acquire,
        cpu_id == pre_lctx.cpu_id(),
        old(steps).snapshot_k() == pre_k,
        killed_thread_reclaim_lock_context(pre_k, pre_lctx),
        pre_k.cpu_op.view().view()[cpu_id as int] is InStep,
        pre_k.thrd_mp.dom().contains(thrd_ptr),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == pre_lctx.thread_id(),
        thread_lock_perm.token() == pre_k.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        forall|held_thread: RwLockThreadPtr| #![trigger pre_lctx.thread_lock_map().dom().contains(held_thread)]
            pre_lctx.thread_lock_map().dom().contains(held_thread) ==> !(pre_k.thrd_mp.spec_index(held_thread).view().state is KILLED) || pre_k.thrd_mp.spec_index(held_thread).being_killed() || held_thread == thrd_ptr,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() is Acquire,
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..pre_k }),
        old(krnl).thrd_mp.unchanged_except(&pre_k.thrd_mp, caller_ptr),
        old(krnl).thrd_mp.perms_wf(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        wlock_ensures(pre_k.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), pre_k.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_lock_perm),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::Thread(caller_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write }),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre_k.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        pre_k.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        pre_k.thrd_mp.spec_index(caller_ptr).view().owning_ctn == pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        !pre_lctx.thread_lock_map().dom().contains(caller_ptr),
        !pre_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        caller_dangling ==> old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        !caller_dangling ==> old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: caller_in_interrupt }),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == pre_lctx.cpu_id(),
        final(lctx).thread_id() == pre_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 2,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == pre_k.cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == pre_k.cpu_op.view().view()[cpu_id as int],
        pre_k.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == pre_k.cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view()[cpu_id as int] == pre_k.cpu_fp.view().view()[cpu_id as int],
        held_cpus_unchanged(pre_k.cpu_arr, final(krnl).cpu_arr, &pre_lctx),
        forall|p: RwLockProcessPtr| #![trigger pre_lctx.process_lock_map().dom().contains(p)] pre_lctx.process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
            let before = pre_k.prc_mp.spec_index(p);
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
            let before = pre_k.prc_mp.spec_index(killer_prc_ptr);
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
        forall|c: RwLockContainerPtr| #![trigger pre_lctx.container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] pre_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == pre_k.ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == pre_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == pre_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == pre_k.ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == pre_k.ctn_mp.spec_index(c).killer_info()
        },
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(pre_k.thrd_mp, final(krnl).thrd_mp, &pre_lctx, set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, call_depth: Ghost(0), ..pre_k.thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == pre_k.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == pre_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        typed_lock_maps_unchanged(&pre_lctx, final(lctx)),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(pre_k), cpu_id, pre_lctx.process_lock_map().dom(), pre_lctx.container_lock_map().dom(), pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    if caller_dangling {
        release_killed_thread_dead_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, caller_ptr, Tracked(thread_lock_perm), Tracked(caller_lock_perm),
            killer_prc_ptr, Tracked(killer_process_perm), Ghost(pre_k), Ghost(pre_lctx));
    } else {
        release_killed_thread_waiting_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, caller_ptr, caller_in_interrupt, Tracked(thread_lock_perm),
            Tracked(caller_lock_perm), killer_prc_ptr, Ghost(pre_k), Ghost(pre_lctx));
    }
}

/// The dangling branch of `release_killed_thread_caller`, from the state after the dead caller `caller_ptr` of the write-held killed
/// thread `thrd_ptr` was write-locked; `pre_k` and `pre_lctx` are the state and context before that lock.
#[inline(always)]
fn release_killed_thread_dead_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    caller_ptr: RwLockThreadPtr, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>,
)
    requires
        pre_k.inv(),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            && pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            && pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            ==> pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& pre_k.prc_mp.dom().contains(killer_prc_ptr)
            &&& pre_k.prc_mp.spec_index(killer_prc_ptr).view().state.view() is Running
            &&& pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& typed_lock_map_contains_mode(pre_lctx.process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == pre_lctx.thread_id()
            &&& killer_process_perm->Some_0.token() == pre_k.prc_mp.spec_index(killer_prc_ptr).locking_thread()->Write_lock_id
            &&& pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& pre_k.thrd_mp.dom().contains(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
            &&& pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
        },
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        pre_lctx.lock_phase() is Acquire,
        cpu_id == pre_lctx.cpu_id(),
        old(steps).snapshot_k() == pre_k,
        killed_thread_reclaim_lock_context(pre_k, pre_lctx),
        pre_k.cpu_op.view().view()[cpu_id as int] is InStep,
        pre_k.thrd_mp.dom().contains(thrd_ptr),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == pre_lctx.thread_id(),
        thread_lock_perm.token() == pre_k.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        forall|held_thread: RwLockThreadPtr| #![trigger pre_lctx.thread_lock_map().dom().contains(held_thread)]
            pre_lctx.thread_lock_map().dom().contains(held_thread) ==> !(pre_k.thrd_mp.spec_index(held_thread).view().state is KILLED) || pre_k.thrd_mp.spec_index(held_thread).being_killed() || held_thread == thrd_ptr,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() is Acquire,
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..pre_k }),
        old(krnl).thrd_mp.unchanged_except(&pre_k.thrd_mp, caller_ptr),
        old(krnl).thrd_mp.perms_wf(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        wlock_ensures(pre_k.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), pre_k.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_lock_perm),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::Thread(caller_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write }),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre_k.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        pre_k.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        pre_k.thrd_mp.spec_index(caller_ptr).view().owning_ctn == pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        !pre_lctx.thread_lock_map().dom().contains(caller_ptr),
        !pre_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == pre_lctx.cpu_id(),
        final(lctx).thread_id() == pre_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 2,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == pre_k.cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == pre_k.cpu_op.view().view()[cpu_id as int],
        pre_k.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == pre_k.cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view().spec_index(cpu_id as int) == pre_k.cpu_fp.view().view().spec_index(cpu_id as int),
        held_cpus_unchanged(pre_k.cpu_arr, final(krnl).cpu_arr, &pre_lctx),
        forall|p: RwLockProcessPtr| #![trigger pre_lctx.process_lock_map().dom().contains(p)] pre_lctx.process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
            let before = pre_k.prc_mp.spec_index(p);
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
            let before = pre_k.prc_mp.spec_index(killer_prc_ptr);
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
        forall|c: RwLockContainerPtr| #![trigger pre_lctx.container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] pre_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == pre_k.ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == pre_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == pre_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == pre_k.ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == pre_k.ctn_mp.spec_index(c).killer_info()
        },
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(pre_k.thrd_mp, final(krnl).thrd_mp, &pre_lctx, set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, call_depth: Ghost(0), ..pre_k.thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == pre_k.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == pre_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        typed_lock_maps_unchanged(&pre_lctx, final(lctx)),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(pre_k), cpu_id, pre_lctx.process_lock_map().dom(), pre_lctx.container_lock_map().dom(), pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    proof {
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        held_kernel_objects_unchanged_reflexive(&pre_k, &pre_lctx);
        thread_objects_wf_implies_map_perms_wf(pre_k.thrd_mp); thread_objects_wf_at(pre_k.thrd_mp, thrd_ptr); thread_objects_wf_at(krnl.thrd_mp, caller_ptr);
        pre_k.thrd_mp.typed_lock_map_aligned_write_at(pre_lctx.thread_lock_map(), pre_lctx.thread_id(), thrd_ptr);
        if let Some(killer_prc_ptr) = killer_prc_ptr { process_objects_wf_at(krnl.prc_mp, killer_prc_ptr); }
    }
    let ghost before_free = steps.view();
    let ghost free_k = *krnl;
    let Ghost(entry) = free_dead_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, caller_ptr, Tracked(thread_lock_perm), Tracked(caller_lock_perm),
        killer_prc_ptr, Tracked(killer_process_perm));
    proof {
        let processes = pre_lctx.process_lock_map().dom();
        let containers = pre_lctx.container_lock_map().dom();
        let container = pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
        thread_cpu_wf_cpu_at(pre_k.thrd_mp, pre_k.cpu_arr, cpu_id);
        container_thread_wf_thread_at(pre_k.ctn_mp, pre_k.thrd_mp, pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
        killed_thread_reclaim_step_pre_from_k(&pre_k, &pre_k, cpu_id, processes, containers);
        empty_steps_implies_killed_thread_reclaim_partial_trace(before_free, kernel_k_to_kernel_u(pre_k), cpu_id, processes, containers, container);
        if steps.view() != before_free {
            kernel_killed_thread_dead_caller_locked_implies_u_step(&pre_k, &free_k, cpu_id, thrd_ptr, caller_ptr);
            reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before_free, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(pre_k),
                cpu_id, processes, containers, container);
        }
        let snap = steps.snapshot_k();
        cpu_trap_frame_wf_at(pre_k.cpu_trap_frame.view().view(), pre_k.cpu_arr, cpu_id);
        container_thread_wf_thread_at(entry.ctn_mp, entry.thrd_mp, pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
        if let Some(killer_prc_ptr) = killer_prc_ptr { container_process_wf_process_at(entry.ctn_mp, entry.prc_mp, killer_prc_ptr); }
        killed_thread_reclaim_step_pre_from_k(&snap, &pre_k, cpu_id, processes, containers);
        kernel_killed_thread_dead_caller_freed_implies_u_step(&snap, &entry, &*krnl, cpu_id, thrd_ptr, caller_ptr, killer_prc_ptr);
        let before = steps.view();
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(pre_k), cpu_id,
            processes, containers, container);
        assert(typed_lock_maps_unchanged(&pre_lctx, &*lctx)) by { broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged; };
    }
}

/// The waiting branch of `release_killed_thread_caller`, from the state after the caller `caller_ptr` of the write-held killed thread
/// `thrd_ptr`, waiting for its reply, was write-locked; `pre_k` and `pre_lctx` are the state and context before that lock.
#[inline(always)]
fn release_killed_thread_waiting_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    caller_ptr: RwLockThreadPtr, caller_in_interrupt: bool, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(caller_lock_perm): Tracked<LockPerm>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>,
)
    requires
        pre_k.inv(),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            && pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            && pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            ==> pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc,
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& pre_k.prc_mp.dom().contains(killer_prc_ptr)
            &&& pre_k.prc_mp.spec_index(killer_prc_ptr).view().state.view() is Running
            &&& pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& typed_lock_map_contains_mode(pre_lctx.process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
            &&& pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& pre_k.thrd_mp.dom().contains(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
            &&& pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& pre_k.thrd_mp.spec_index(pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
        },
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        pre_lctx.lock_phase() is Acquire,
        cpu_id == pre_lctx.cpu_id(),
        old(steps).snapshot_k() == pre_k,
        killed_thread_reclaim_lock_context(pre_k, pre_lctx),
        pre_k.cpu_op.view().view()[cpu_id as int] is InStep,
        pre_k.thrd_mp.dom().contains(thrd_ptr),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == pre_lctx.thread_id(),
        thread_lock_perm.token() == pre_k.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        forall|held_thread: RwLockThreadPtr| #![trigger pre_lctx.thread_lock_map().dom().contains(held_thread)]
            pre_lctx.thread_lock_map().dom().contains(held_thread) ==> !(pre_k.thrd_mp.spec_index(held_thread).view().state is KILLED) || pre_k.thrd_mp.spec_index(held_thread).being_killed() || held_thread == thrd_ptr,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() is Acquire,
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..pre_k }),
        old(krnl).thrd_mp.unchanged_except(&pre_k.thrd_mp, caller_ptr),
        old(krnl).thrd_mp.perms_wf(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        wlock_ensures(pre_k.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), pre_k.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_lock_perm),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::Thread(caller_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write }),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre_k.thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        pre_k.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        pre_k.thrd_mp.spec_index(caller_ptr).view().owning_ctn == pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        !pre_lctx.thread_lock_map().dom().contains(caller_ptr),
        !pre_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: caller_in_interrupt }),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == pre_lctx.cpu_id(),
        final(lctx).thread_id() == pre_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 1,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == pre_k.cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == pre_k.cpu_op.view().view()[cpu_id as int],
        pre_k.cpu_trap_frame.view().view().dom().contains(cpu_id) ==> final(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id) && final(krnl).cpu_trap_frame.view().view()[cpu_id] == pre_k.cpu_trap_frame.view().view()[cpu_id],
        final(krnl).cpu_fp.view().view().spec_index(cpu_id as int) == pre_k.cpu_fp.view().view().spec_index(cpu_id as int),
        held_cpus_unchanged(pre_k.cpu_arr, final(krnl).cpu_arr, &pre_lctx),
        forall|p: RwLockProcessPtr| #![trigger pre_lctx.process_lock_map().dom().contains(p)] pre_lctx.process_lock_map().dom().contains(p) && killer_prc_ptr != Some(p) ==> {
            let before = pre_k.prc_mp.spec_index(p);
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
            let before = pre_k.prc_mp.spec_index(killer_prc_ptr);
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
        forall|c: RwLockContainerPtr| #![trigger pre_lctx.container_lock_map().dom().contains(c)] #![trigger final(krnl).ctn_mp.spec_index(c)] pre_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == pre_k.ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == pre_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == pre_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).being_killed() == pre_k.ctn_mp.spec_index(c).being_killed()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == pre_k.ctn_mp.spec_index(c).killer_info()
        },
        killed_thread_reclaim_lock_context(*final(krnl), *final(lctx)),
        held_threads_unchanged_except(pre_k.thrd_mp, final(krnl).thrd_mp, &pre_lctx, set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, call_depth: Ghost(0), ..pre_k.thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == pre_k.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == pre_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        typed_lock_maps_unchanged(&pre_lctx, final(lctx)),
        killed_thread_reclaim_partial_trace(final(steps).view(), old(steps).view().len() as int, kernel_k_to_kernel_u(pre_k), cpu_id, pre_lctx.process_lock_map().dom(), pre_lctx.container_lock_map().dom(), pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
{
    proof {
        assert(kernel_steps_prefix_unchanged(old(steps).view(), steps.view())) by { reveal(kernel_steps_prefix_unchanged); };
        held_kernel_objects_unchanged_reflexive(&pre_k, &pre_lctx);
        thread_objects_wf_implies_map_perms_wf(pre_k.thrd_mp); thread_objects_wf_at(pre_k.thrd_mp, thrd_ptr); thread_objects_wf_at(krnl.thrd_mp, caller_ptr);
        pre_k.thrd_mp.typed_lock_map_aligned_write_at(pre_lctx.thread_lock_map(), pre_lctx.thread_id(), thrd_ptr);
        container_thread_wf_thread_at(pre_k.ctn_mp, pre_k.thrd_mp, caller_ptr);
    }
    let ctn_ptr = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).owning_ctn;
    let result = if caller_in_interrupt { RetValueType::EndThread } else { RetValueType::ErrorIpcCalleeExited };
    wake_waiting_reply_caller(krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, thrd_ptr, caller_ptr, result, Tracked(thread_lock_perm), Tracked(caller_lock_perm));
    proof {
        let processes = pre_lctx.process_lock_map().dom();
        let containers = pre_lctx.container_lock_map().dom();
        let container = pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
        kernel_killed_thread_caller_woken_implies_u_step(&pre_k, &*krnl, cpu_id, thrd_ptr, caller_ptr);
        assert(lctx.thread_lock_map() =~= pre_lctx.thread_lock_map());
        let before = steps.view();
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        assert(killed_thread_reclaim_partial_trace(steps.view(), old(steps).view().len() as int, kernel_k_to_kernel_u(pre_k), cpu_id, processes, containers, container)) by {
            thread_cpu_wf_cpu_at(pre_k.thrd_mp, pre_k.cpu_arr, cpu_id);
            container_thread_wf_thread_at(pre_k.ctn_mp, pre_k.thrd_mp, pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
            killed_thread_reclaim_step_pre_from_k(&pre_k, &pre_k, cpu_id, processes, containers);
            empty_steps_implies_killed_thread_reclaim_partial_trace(before, kernel_k_to_kernel_u(pre_k), cpu_id, processes, containers, container);
            reclaim_step_pushed_implies_killed_thread_reclaim_partial_trace(steps.view(), before, old(steps).view().len() as int, steps.view().last(), kernel_k_to_kernel_u(pre_k), cpu_id,
                processes, containers, container);
        };
    }
}
} // verus!
