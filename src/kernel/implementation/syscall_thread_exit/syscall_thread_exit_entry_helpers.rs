use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept};
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;
use super::syscall_thread_exit_entry::ThreadExitEntered;
use super::syscall_thread_exit_entry_progress::thread_exit_enter_record_progress;
use super::syscall_thread_exit_zombie::thread_exit_running_to_zombie;

verus! {
/// Lock phase of the entry of thread exit: write-locks cpu `cpu_id`, for its container's root process (`root`, of depth 0) the
/// container, the process, and the running thread. An idle or killed cpu is rejected with no step; a refused exit (the killed container
/// of a root process, or the killed process of any other) makes the thread a zombie, or leaves it running when its killer has already
/// marked it; every lock is released.
pub(super) fn thread_exit_lock_running_thread(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
    -> (ret: Result<ThreadExitEntered, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& r == thread_exit_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& !(r is CpuIdle && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed())
            &&& final(lctx).kernel_view_locking_state() is Release
            &&& final(lctx).no_locks_held()
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& thread_exit_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, thread_exit_step_bound(*old(krnl), cpu_id))
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thread_ptr).view();
            &&& *final(steps) == *old(steps)
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(lctx).kernel_view_locking_state() is Acquire
            &&& e.root == (old(krnl).prc_mp.spec_index(e.process_ptr).view_rodata().view().depth == 0)
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() is None && (e.root ==> old(krnl).ctn_mp.spec_index(e.container_ptr).locking_thread() is None)
            &&& old(krnl).prc_mp.spec_index(e.process_ptr).locking_thread() is None && old(krnl).thrd_mp.spec_index(e.thread_ptr).locking_thread() is None
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= if e.root { set![e.container_ptr] } else { Set::empty() }
            &&& final(lctx).process_lock_map().dom() =~= set![e.process_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thread_ptr]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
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
            &&& e.cpu_lock_perm.view().lock_id() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& e.root ==> {
                let perm = e.container_lock_perm.view();
                &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.container_ptr, TypedLockMode::Write)
                &&& perm is Some && perm->Some_0.state() is WriteLock && perm->Some_0.thread_id() == final(lctx).thread_id()
                &&& perm->Some_0.lock_id() == final(krnl).ctn_mp.spec_index(e.container_ptr).locking_thread()->Write_lock_id
            }
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.process_ptr, TypedLockMode::Write)
            &&& e.process_lock_perm.view().state() is WriteLock && e.process_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.process_lock_perm.view().lock_id() == final(krnl).prc_mp.spec_index(e.process_ptr).locking_thread()->Write_lock_id
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thread_ptr, TypedLockMode::Write)
            &&& e.thread_lock_perm.view().state() is WriteLock && e.thread_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.thread_lock_perm.view().lock_id() == final(krnl).thrd_mp.spec_index(e.thread_ptr).locking_thread()->Write_lock_id
            &&& cpu.state is Running && cpu.current_process == Some(e.process_ptr) && cpu.current_thread == Some(e.thread_ptr) && cpu.owning_container == e.container_ptr
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& final(krnl).ctn_mp.dom().contains(e.container_ptr) && final(krnl).prc_mp.dom().contains(e.process_ptr) && final(krnl).thrd_mp.dom().contains(e.thread_ptr)
            &&& final(krnl).thrd_mp.perms_wf()
            &&& !final(krnl).ctn_mp.spec_index(e.container_ptr).view_ghost().owned_processes.view().is_empty()
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view().state.view() is Running
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_proc == e.process_ptr && thread.owning_container == e.container_ptr
            &&& thread.temp_alloc_clean() && thread.free_quota_pending_clean() && thread.syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.thread_ptr).view().exited.view()
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).ctn_mp.unchanged_except(&old(krnl).ctn_mp, e.container_ptr)
            &&& !e.root ==> final(krnl).ctn_mp == old(krnl).ctn_mp
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, e.process_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.thread_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info()
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).view() == old(krnl).ctn_mp.spec_index(e.container_ptr).view()
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(e.container_ptr).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).view_ghost() == old(krnl).ctn_mp.spec_index(e.container_ptr).view_ghost()
            &&& e.root ==> !old(krnl).ctn_mp.spec_index(e.container_ptr).being_killed()
            &&& e.root ==> final(krnl).ctn_mp.spec_index(e.container_ptr).lock_process_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(e.process_ptr).view_rodata().view().depth))
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view() == old(krnl).prc_mp.spec_index(e.process_ptr).view()
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view_rodata() == old(krnl).prc_mp.spec_index(e.process_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view_ghost() == old(krnl).prc_mp.spec_index(e.process_ptr).view_ghost()
            &&& !final(krnl).prc_mp.spec_index(e.process_ptr).being_killed() && !old(krnl).prc_mp.spec_index(e.process_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(e.thread_ptr).view() == old(krnl).thrd_mp.spec_index(e.thread_ptr).view()
            &&& !final(krnl).thrd_mp.spec_index(e.thread_ptr).being_killed() && !old(krnl).thrd_mp.spec_index(e.thread_ptr).being_killed()
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
            &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, final(krnl).ep_mp)
        }),
{
    hide(Set::is_empty);
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            thread_exit_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), old(krnl), cpu_id, thread_exit_step_bound(*old(krnl), cpu_id));
            thread_exit_syscall_result_from_k(&*old(krnl), cpu_id, RetValueType::CpuIdle);
        }
        return Err(RetValueType::CpuIdle);
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view();
        &&& cpu.current_process() is Some
        &&& cpu.current_thread() is Some
        &&& krnl.ctn_mp.dom().contains(cpu.owning_container())
        &&& krnl.prc_mp.dom().contains(cpu.current_process().unwrap())
        &&& krnl.thrd_mp.dom().contains(cpu.current_thread().unwrap())
        &&& krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view_rodata().view().owning_container == cpu.owning_container()
        &&& krnl.ctn_mp.spec_index(cpu.owning_container()).view_ghost().owned_processes.view().contains(cpu.current_process().unwrap())
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().owning_proc == cpu.current_process().unwrap()
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().owning_container == cpu.owning_container()
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().state == (ThreadState::RUNNING { cpu_id })
        &&& krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view().owned_threads.view().len() != 0
        &&& !krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view().zombie
        &&& krnl.ctn_mp.spec_index(cpu.owning_container()).view_rodata().view().depth == cpu.view().container_depth
        &&& krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view_rodata().view().container_depth == cpu.view().container_depth
        &&& krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view_rodata().view().depth == cpu.view().process_depth
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().container_depth == cpu.view().container_depth
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().process_depth == cpu.view().process_depth
    }) by {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread.unwrap());
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_process.unwrap());
    };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let prc_ptr = cpu.current_process().unwrap();
    let thrd_ptr = cpu.current_thread().unwrap();
    let ctn_ptr = cpu.owning_container();
    let root = cpu.process_depth() == 0;
    let tracked mut container_lock_perm: Option<LockPerm> = None;
    if root {
        let container_res = krnl.wlock_container_unless_killed(ctn_ptr, LockOwnerId::Some(0), Tracked(&mut *lctx));
        match container_res {
            DynamicWLockResult::Acquired(perm) => {
                let Tracked(perm) = perm;
                proof { container_lock_perm = Some(perm); }
            },
            DynamicWLockResult::Killed(_) => {
                proof {
                    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                    assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                    assert(kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
                }
                proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                let result = thread_exit_running_to_zombie(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, root, Tracked(cpu_lock_perm),
                    Ghost(thread_exit_step_bound(*old(krnl), cpu_id)));
                proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
                return Err(result);
            },
            DynamicWLockResult::DepthConflict { .. } => {
                proof { container_perms_wf_at(krnl.ctn_mp, ctn_ptr); }
                return vstd::pervasive::unreached();
            },
        }
    }
    let process_res = krnl.wlock_process_unless_killed(prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        proof {
            if root {
                let tree = krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view();
                let root_ptr = krnl.ctn_mp.spec_index(ctn_ptr).view().root_process;
                process_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); per_container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, ctn_ptr);
                process_children_parent_wf_parent_at(root_ptr, tree, krnl.prc_mp, prc_ptr);
                if let Some(parent_ptr) = krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().parent { process_children_parent_wf_at(root_ptr, tree, krnl.prc_mp, parent_ptr, prc_ptr); }
            }
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        let result = thread_exit_running_to_zombie(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, root, Tracked(cpu_lock_perm),
            Ghost(thread_exit_step_bound(*old(krnl), cpu_id)));
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        return Err(result);
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        proof { process_thread_wf_killed_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); }
        return vstd::pervasive::unreached();
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
    }
    proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    Ok(ThreadExitEntered {
        container_ptr: ctn_ptr, process_ptr: prc_ptr, thread_ptr: thrd_ptr, root, cpu_lock_perm: Tracked(cpu_lock_perm), container_lock_perm: Tracked(container_lock_perm),
        process_lock_perm: Tracked(process_lock_perm), thread_lock_perm: Tracked(thread_lock_perm),
    })
}

/// Enter step of thread exit with cpu `cpu_id`, for the container's root process (`root`) the container, the process, and the running
/// thread write-locked since `pre`: write-locks the caller the thread serves, which no killer has marked, wakes it with
/// `callee_exited_result` of its state (EndThread for a caller blocked by the page-fault entry, else ErrorIpcCalleeExited) or takes over
/// the dangling thread of a killed caller, records the thread's progress and the enter step on `pre`, and returns the dangling thread
/// with its lock perm.
pub(super) fn thread_exit_enter_with_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(pre): Ghost<KernelK>, Ghost(root): Ghost<bool>,
) -> (ret: (Option<RwLockThreadPtr>, Tracked<Option<LockPerm>>))
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k() == pre,
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        root == (pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() },
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root ==> typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(krnl).ctn_mp.dom().contains(ctn_ptr) && old(krnl).prc_mp.dom().contains(prc_ptr) && old(krnl).thrd_mp.dom().contains(thrd_ptr),
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == ctn_ptr,
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr && old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean() && old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None && !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, ..pre }),
        old(krnl).cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        !(pre.cpu_op.view().view()[cpu_id as int] is User),
        old(krnl).cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        !root ==> old(krnl).ctn_mp == pre.ctn_mp,
        old(krnl).prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, old(krnl).ep_mp),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().locking_thread() is None && (root ==> pre.ctn_mp.spec_index(ctn_ptr).locking_thread() is None),
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is None && pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        root ==> !pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        !pre.prc_mp.spec_index(prc_ptr).being_killed() && !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        root ==> old(krnl).ctn_mp.spec_index(ctn_ptr).lock_process_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
    ensures
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ({
            let d = ret.0;
            let dp = ret.1.view();
            let thread = final(krnl).thrd_mp.spec_index(thrd_ptr).view();
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view().len() <= old(steps).view().len() + 1
            &&& thread_exit_partial_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(pre), cpu_id)
            &&& thread_exit_reclaim_count(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id) == 0
            &&& thread_exit_syscall_result(kernel_k_to_kernel_u(pre), cpu_id) == RetValueType::CpuIdle
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() }
            &&& final(lctx).process_lock_map().dom() =~= set![prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= match d { Some(dangling_ptr) => set![thrd_ptr, dangling_ptr], None => set![thrd_ptr] }
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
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
            &&& root ==> typed_lock_map_contains_mode(final(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view()
            &&& final(krnl).ctn_mp.dom().contains(ctn_ptr)
            &&& root ==> {
                let post_container = final(krnl).ctn_mp.spec_index(ctn_ptr);
                let pre_container = old(krnl).ctn_mp.spec_index(ctn_ptr);
                &&& post_container.view() == pre_container.view()
                &&& post_container.view_rodata() == pre_container.view_rodata()
                &&& post_container.locking_thread() == pre_container.locking_thread()
                &&& post_container.control() == pre_container.control()
            }
            &&& final(krnl).prc_mp.dom().contains(prc_ptr) && ({
                let post_process = final(krnl).prc_mp.spec_index(prc_ptr);
                let pre_process = old(krnl).prc_mp.spec_index(prc_ptr);
                &&& post_process.view() == pre_process.view()
                &&& post_process.view_rodata() == pre_process.view_rodata()
                &&& post_process.locking_thread() == pre_process.locking_thread()
                &&& post_process.control() == pre_process.control()
            })
            &&& final(krnl).thrd_mp.dom().contains(thrd_ptr) && final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()
            &&& !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_proc == prc_ptr && thread.owning_container == ctn_ptr
            &&& thread.caller is None && thread.callee is None && thread.temp_alloc_clean() && thread.free_quota_pending_clean()
            &&& thread.syscall_progress.view() == Some(SyscallProgress::ThreadExit { next: 0 })
            &&& d matches Some(dangling_ptr) ==> {
                let dangling = final(krnl).thrd_mp.spec_index(dangling_ptr).view();
                &&& killed_thread_reclaim_lock_context(*final(krnl), *final(lctx))
                &&& final(krnl).thrd_mp.dom().contains(dangling_ptr)
                &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), dangling_ptr, TypedLockMode::Write)
                &&& dp is Some && dp->Some_0.state() is WriteLock && dp->Some_0.thread_id() == final(lctx).thread_id()
                &&& dp->Some_0.lock_id() == final(krnl).thrd_mp.spec_index(dangling_ptr).locking_thread()->Write_lock_id
                &&& dangling.state is KILLED && dangling.callee is None && dangling.proc_linkedlist_node.is_init()
                &&& dangling.owning_container == ctn_ptr
                &&& dangling.temp_alloc_clean() && dangling.free_quota_pending_clean() && dangling.quota_4k == 0 && dangling.quota_2m == 0 && dangling.quota_1g == 0
                &&& dangling.call_depth.view() + 1 == pre.thrd_mp.spec_index(thrd_ptr).view().call_depth.view()
            }
        }),
{
    let ghost held_k = *krnl;
    let ghost held_lctx = *lctx;
    proof { thread_perms_wf_at(krnl.thrd_mp, thrd_ptr); }
    let caller = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm)).caller;
    proof {
        assert(krnl.thrd_mp.spec_index(thrd_ptr).view().callee is None && (caller matches Some(caller_ptr) ==> {
            &&& krnl.thrd_mp.dom().contains(caller_ptr)
            &&& caller_ptr != thrd_ptr
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().state.is_reply_waiting()
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr)
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().owning_container == ctn_ptr
            &&& krnl.thrd_mp.spec_index(thrd_ptr).view().call_depth.view() == krnl.thrd_mp.spec_index(caller_ptr).view().call_depth.view() + 1
        })) by { thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr); };
    }
    let mut dangling: Option<RwLockThreadPtr> = None;
    let tracked mut dangling_lock_perm: Option<LockPerm> = None;
    if let Some(caller_ptr) = caller {
        let caller_res = krnl.wlock_reply_waiting_caller_unless_killed(caller_ptr, Tracked(&mut *lctx));
        if caller_res.is_none() {
            proof { process_thread_wf_killed_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); }
            return vstd::pervasive::unreached();
        }
        let Tracked(caller_lock_perm) = caller_res.unwrap();
        proof { thread_perms_wf_at(krnl.thrd_mp, caller_ptr); }
        let (caller_dangling, caller_in_interrupt) = match krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).state {
            ThreadState::DANGLING => (true, false),
            ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
            _ => (false, false),
        };
        if caller_dangling {
            take_over_dangling_caller(krnl, Tracked(&mut *lctx), thrd_ptr, caller_ptr, Tracked(&thread_lock_perm), Tracked(&caller_lock_perm));
            dangling = Some(caller_ptr);
            proof { dangling_lock_perm = Some(caller_lock_perm); }
        } else {
            let result = if caller_in_interrupt { RetValueType::EndThread } else { RetValueType::ErrorIpcCalleeExited };
            wake_waiting_reply_caller(krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, thrd_ptr, caller_ptr, result, Tracked(&thread_lock_perm), Tracked(caller_lock_perm));
        }
    } else {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); }
    }
    proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    thread_exit_enter_record_progress(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), thrd_ptr, Ghost(cpu_id), Ghost(ctn_ptr), Ghost(prc_ptr), Tracked(thread_lock_perm),
        Ghost(pre), Ghost(held_k), Ghost(held_lctx), Ghost(caller), Ghost(dangling is Some), Ghost(root));
    proof { thread_exit_syscall_result_from_k(&pre, cpu_id, RetValueType::CpuIdle); }
    (dangling, Tracked(dangling_lock_perm))
}
} // verus!
