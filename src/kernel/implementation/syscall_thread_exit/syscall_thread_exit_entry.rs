use vstd::prelude::*;
use crate::*;
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_entry_helpers::{thread_exit_lock_running_thread, thread_exit_enter_with_caller};

verus! {
pub(super) struct ThreadExitEntered {
    pub ctn_ptr: RwLockContainerPtr, pub prc_ptr: RwLockProcessPtr, pub thrd_ptr: RwLockThreadPtr, pub root: bool,
    pub cpu_lock_perm: Tracked<LockPerm>, pub ctn_lock_perm: Tracked<Option<LockPerm>>, pub prc_lock_perm: Tracked<LockPerm>, pub thrd_lock_perm: Tracked<LockPerm>,
}

/// Write-locks cpu `cpu_id`, for its container's root process (`root`, of depth 0) the container, recorded as the container lock
/// step, the process, the running thread, and the caller the thread serves, rejecting an idle or killed cpu with no step and a refused
/// exit with the zombie step of `thread_exit_running_to_zombie` (none for a thread its killer marked), with every lock released;
/// otherwise wakes the caller with `callee_exited_result` of its state (EndThread for a caller blocked by the page-fault entry, else
/// ErrorIpcCalleeExited) or frees the dead thread of a killed caller, records the entering step, after the dead caller's lock step when
/// freeing it drained the 4K cache first, and returns the locks held.
pub(super) fn thread_exit_lock_entry(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
    -> (ret: Result<ThreadExitEntered, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& r == thread_exit_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& !(r is CpuIdle && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed())
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& thread_exit_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, thread_exit_step_bound())
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thrd_ptr).view();
            &&& thread_exit_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id) == RetValueType::CpuIdle
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(lctx).lock_phase() is Acquire
            &&& !e.root ==> thread_exit_partial_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                cpu_id)
            &&& !e.root ==> thread_exit_reclaim_count(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id) == 0
            &&& final(steps).view().len() <= old(steps).view().len() + if e.root { 3int } else { 2int }
            &&& e.root ==> {
                let n = old(steps).view().len() as int;
                &&& n + 1 <= final(steps).view().len()
                &&& final(steps).view()[n].old_u == kernel_k_to_kernel_u(*old(krnl))
                &&& container_lock_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
                &&& container_lock_step(kernel_k_to_kernel_u(*old(krnl)), final(steps).view()[n].new_u, cpu_id)
                &&& thread_exit_partial_trace(final(steps).view().subrange(n + 1, final(steps).view().len() as int), final(steps).view()[n + 1].old_u, cpu_id)
                &&& thread_exit_reclaim_count(final(steps).view().subrange(n + 1, final(steps).view().len() as int), cpu_id) == 0
                &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).control() == LockControl::WriteOwner(LockOwnerId::Some(0))
            }
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(e.prc_ptr)
            &&& old(krnl).prc_mp.dom().contains(e.prc_ptr)
            &&& e.root == (old(krnl).prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth == 0)
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& e.root == (final(krnl).prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth == 0)
            &&& final(lctx).container_lock_map().dom() =~= if e.root { set![e.ctn_ptr] } else { Set::empty() }
            &&& final(lctx).process_lock_map().dom() =~= set![e.prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thrd_ptr]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.cpu_lock_perm.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& e.root ==> {
                let perm = e.ctn_lock_perm.view();
                &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.ctn_ptr, TypedLockMode::Write)
                &&& perm is Some && perm->Some_0.state() is WriteLock && perm->Some_0.thread_id() == final(lctx).thread_id()
                &&& perm->Some_0.token() == final(krnl).ctn_mp.spec_index(e.ctn_ptr).locking_thread()->Write_lock_id
            }
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.prc_ptr, TypedLockMode::Write)
            &&& e.prc_lock_perm.view().state() is WriteLock && e.prc_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.prc_lock_perm.view().token() == final(krnl).prc_mp.spec_index(e.prc_ptr).locking_thread()->Write_lock_id
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thrd_ptr, TypedLockMode::Write)
            &&& e.thrd_lock_perm.view().state() is WriteLock && e.thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.thrd_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(e.thrd_ptr).locking_thread()->Write_lock_id
            &&& cpu.state is Running && cpu.current_prc == Some(e.prc_ptr) && cpu.current_thrd == Some(e.thrd_ptr) && cpu.owning_ctn == e.ctn_ptr
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& e.root ==> final(krnl).ctn_mp.dom().contains(e.ctn_ptr) && !final(krnl).ctn_mp.spec_index(e.ctn_ptr).being_killed()
            &&& final(krnl).prc_mp.dom().contains(e.prc_ptr) && !final(krnl).prc_mp.spec_index(e.prc_ptr).being_killed()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view().state.view() is Running
            &&& final(krnl).thrd_mp.dom().contains(e.thrd_ptr) && !final(krnl).thrd_mp.spec_index(e.thrd_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr && thread.owning_ctn == e.ctn_ptr
            &&& thread.caller is None && thread.callee is None && thread.temp_alloc_empty() && thread.reserved_pcid.view() is None && thread.free_quota_pending_empty()
            &&& thread.syscall_progress.view() == Some(SyscallProgress::ThreadExit { next: 0 })
            &&& final(krnl).cpu_op.view().view()[cpu_id as int] is InStep
        }),
{
    hide(Set::is_empty);
    match thread_exit_lock_running_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Err(r) => Err(r),
        Ok(locked) => {
            let ctn_ptr = locked.ctn_ptr;
            let prc_ptr = locked.prc_ptr;
            let thrd_ptr = locked.thrd_ptr;
            let Tracked(cpu_lock_perm) = locked.cpu_lock_perm;
            let Tracked(container_lock_perm) = locked.ctn_lock_perm;
            let Tracked(process_lock_perm) = locked.prc_lock_perm;
            let Tracked(thread_lock_perm) = locked.thrd_lock_perm;
            proof { assert(krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
            let root = locked.root;
            let ghost locked_steps = steps.view();
            let ghost pk = steps.snapshot_k();
            thread_exit_enter_with_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, Tracked(&thread_lock_perm), Ghost(pk),
                Ghost(root));
            proof {
                assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
                if root {
                    let n = old(steps).view().len() as int;
                    assert(kernel_steps_prefix_unchanged(locked_steps, locked_steps)) by { reveal(kernel_steps_prefix_unchanged); };
                    kernel_steps_prefix_unchanged_index(locked_steps, steps.view(), n);
                    assert(steps.view()[n + 1].old_u == kernel_k_to_kernel_u(pk)) by {
                        reveal(thread_exit_partial_trace);
                        assert(steps.view().subrange(n + 1, steps.view().len() as int)[0] == steps.view()[n + 1]);
                    };
                }
            }
            Ok(ThreadExitEntered {
                ctn_ptr, prc_ptr, thrd_ptr, root, cpu_lock_perm: Tracked(cpu_lock_perm), ctn_lock_perm: Tracked(container_lock_perm),
                prc_lock_perm: Tracked(process_lock_perm), thrd_lock_perm: Tracked(thread_lock_perm),
            })
        },
    }
}
} // verus!
