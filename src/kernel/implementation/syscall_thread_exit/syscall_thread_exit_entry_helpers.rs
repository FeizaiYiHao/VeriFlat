use vstd::prelude::*;
use crate::*;
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;
use super::syscall_thread_exit_entry::ThreadExitEntered;
use super::syscall_thread_exit_entry_progress::{thread_exit_enter_record_progress, thread_exit_enter_free_dead_caller};
use super::syscall_thread_exit_zombie::thread_exit_running_to_zombie;

verus! {
/// Lock phase of the entry of thread exit: write-locks cpu `cpu_id`, for its container's root process (`root`, of depth 0) the
/// container, which ends the first section with the container lock step, then the process and the running thread. An idle or killed
/// cpu is rejected with no step; a refused exit (the killed container of a root process, or the killed process of any other) makes the
/// thread a zombie, or leaves it running when its killer has already marked it; every lock is released. On success the facts are
/// stated from the snapshot the enter section starts from: the entry state, or for a root process the state after the boundary of
/// its container lock step.
pub(super) fn thread_exit_lock_running_thread(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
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
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& r == thread_exit_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& !(r is CpuIdle && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed())
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& thread_exit_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
                kernel_k_to_kernel_u(*final(krnl)), cpu_id, thread_exit_step_bound())
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thrd_ptr).view();
            let pk = final(steps).snapshot_k();
            &&& !e.root ==> *final(steps) == *old(steps)
            &&& e.root ==> {
                &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: final(steps).view().last().new_u })
                &&& container_lock_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
                &&& container_lock_step(kernel_k_to_kernel_u(*old(krnl)), final(steps).view().last().new_u, cpu_id)
                &&& pk.inv()
                &&& pk.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id) && pk.cpu_op.view().view()[cpu_id as int] is InStep
                &&& pk.ctn_mp.spec_index(e.ctn_ptr).wlocked_by_thread(cpu_id)
                &&& pk.ctn_mp.spec_index(e.ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(0))
                &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).control() == LockControl::WriteOwner(LockOwnerId::Some(0))
            }
            &&& forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view())
            &&& thread_exit_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id) == RetValueType::CpuIdle
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(e.prc_ptr)
            &&& old(krnl).prc_mp.dom().contains(e.prc_ptr)
            &&& final(lctx).lock_phase() is Acquire
            &&& e.root == (old(krnl).prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth == 0)
            &&& e.root == (pk.prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth == 0)
            &&& !e.root ==> pk.cpu_arr.spec_index(cpu_id).view().locking_thread() is None
            &&& pk.prc_mp.spec_index(e.prc_ptr).locking_thread() is None && pk.thrd_mp.spec_index(e.thrd_ptr).locking_thread() is None
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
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
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& final(krnl).ctn_mp.dom().contains(e.ctn_ptr) && final(krnl).prc_mp.dom().contains(e.prc_ptr) && final(krnl).thrd_mp.dom().contains(e.thrd_ptr)
            &&& final(krnl).thrd_mp.perms_wf()
            &&& !final(krnl).ctn_mp.spec_index(e.ctn_ptr).view_ghost().owned_prcs.view().is_empty()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view().state.view() is Running
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr && thread.owning_ctn == e.ctn_ptr
            &&& thread.temp_alloc_empty() && thread.reserved_pcid.view() is None && thread.free_quota_pending_empty() && thread.syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.thrd_ptr).view().exited.view()
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..pk })
            &&& final(krnl).cpu_op.view().view() == pk.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& !(pk.cpu_op.view().view()[cpu_id as int] is User)
            &&& final(krnl).cpu_arr.entries_unchanged_except(&pk.cpu_arr, cpu_id)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == pk.cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).ctn_mp == pk.ctn_mp
            &&& final(krnl).prc_mp.unchanged_except(&pk.prc_mp, e.prc_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&pk.thrd_mp, e.thrd_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == pk.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == pk.cpu_arr.spec_index(cpu_id).view().killer_info()
            &&& pk.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pk.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& e.root ==> !pk.ctn_mp.spec_index(e.ctn_ptr).being_killed()
            &&& e.root ==> final(krnl).ctn_mp.spec_index(e.ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(pk.prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth))
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view() == pk.prc_mp.spec_index(e.prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view_rodata() == pk.prc_mp.spec_index(e.prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view_ghost() == pk.prc_mp.spec_index(e.prc_ptr).view_ghost()
            &&& !final(krnl).prc_mp.spec_index(e.prc_ptr).being_killed() && !pk.prc_mp.spec_index(e.prc_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(e.thrd_ptr).view() == pk.thrd_mp.spec_index(e.thrd_ptr).view()
            &&& !final(krnl).thrd_mp.spec_index(e.thrd_ptr).being_killed() && !pk.thrd_mp.spec_index(e.thrd_ptr).being_killed()
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&pk, final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&pk, final(krnl))
            &&& kernel_endpoint_nonlock_fields_unchanged(pk.edp_mp, final(krnl).edp_mp)
        }),
{
    hide(Set::is_empty);
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            thread_exit_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), old(krnl), cpu_id, thread_exit_step_bound());
            thread_exit_syscall_result_from_k(&*old(krnl), cpu_id, RetValueType::CpuIdle);
        }
        return Err(RetValueType::CpuIdle);
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    // what the container lock needs; the facts about the process and the thread are stated once, after it
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view();
        &&& cpu.current_process() is Some
        &&& cpu.current_thread() is Some
        &&& krnl.ctn_mp.dom().contains(cpu.owning_container())
        &&& krnl.prc_mp.dom().contains(cpu.current_process().unwrap())
        &&& krnl.thrd_mp.dom().contains(cpu.current_thread().unwrap())
        &&& krnl.ctn_mp.spec_index(cpu.owning_container()).view_rodata().view().depth == cpu.view().ctn_depth
        &&& krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view_rodata().view().depth == cpu.view().prc_depth
    }) by {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
    };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let prc_ptr = cpu.current_process().unwrap();
    let thrd_ptr = cpu.current_thread().unwrap();
    let ctn_ptr = cpu.owning_container();
    let root = cpu.process_depth() == 0;
    let (Tracked(cpu_lock_perm), Tracked(container_lock_perm)) = match thread_exit_lock_own_container_if_root(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id,
        ctn_ptr, Ghost(prc_ptr), thrd_ptr, root, Tracked(cpu_lock_perm)) {
        Ok(perms) => perms,
        Err(r) => return Err(r),
    };
    let ghost pk = steps.snapshot_k();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view();
        &&& krnl.prc_mp.dom().contains(prc_ptr)
        &&& krnl.thrd_mp.dom().contains(thrd_ptr)
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr
        &&& krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
        &&& krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() != 0
        &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
        &&& krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == cpu.view().ctn_depth
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().ctn_depth == cpu.view().ctn_depth
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == cpu.view().prc_depth
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth == cpu.view().ctn_depth
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().prc_depth == cpu.view().prc_depth
    }) by {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
        process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
    };
    let process_res = krnl.wlock_process_unless_killed(prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        proof {
            if root {
                let tree = krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
                let root_ptr = krnl.ctn_mp.spec_index(ctn_ptr).view().root_prc;
                process_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, ctn_ptr);
                process_children_parent_wf_parent_at(root_ptr, tree, krnl.prc_mp, prc_ptr);
                if let Some(parent_ptr) = krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().parent { process_children_parent_wf_at(root_ptr, tree, krnl.prc_mp, parent_ptr, prc_ptr); }
            }
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pk, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pk, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(pk.edp_mp, krnl.edp_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        }
        return Err(thread_exit_running_to_zombie(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, root, Tracked(cpu_lock_perm),
            Ghost(thread_exit_step_bound())));
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        proof { process_thread_wf_killed_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); }
        return vstd::pervasive::unreached();
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pk, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pk, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(pk.edp_mp, krnl.edp_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        assert(thread_exit_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id) == RetValueType::CpuIdle) by {
            thread_exit_syscall_result_from_k(&*old(krnl), cpu_id, RetValueType::CpuIdle);
        };
        assert(krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == (krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
    }
    Ok(ThreadExitEntered {
        ctn_ptr, prc_ptr, thrd_ptr, root, cpu_lock_perm: Tracked(cpu_lock_perm), ctn_lock_perm: Tracked(container_lock_perm),
        prc_lock_perm: Tracked(process_lock_perm), thrd_lock_perm: Tracked(thread_lock_perm),
    })
}

/// For the container's root process (`root`) running thread `thrd_ptr` of `prc_ptr` on the write-held cpu `cpu_id`: write-locks its
/// container `ctn_ptr`, which ends the first section with the container lock step, or makes the thread a zombie when a killer marked
/// the container (`thread_exit_running_to_zombie`, every lock released); any other process changes nothing. On success the state is
/// stated against the snapshot `final(steps).snapshot_k()` the enter section starts from: the boundary of the container lock step for
/// a root process, else the entry state of the call.
#[inline(always)]
fn thread_exit_lock_own_container_if_root(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    Ghost(prc_ptr): Ghost<RwLockProcessPtr>, thrd_ptr: RwLockThreadPtr, root: bool, Tracked(cpu_lock_perm): Tracked<LockPerm>,
) -> (ret: Result<(Tracked<LockPerm>, Tracked<Option<LockPerm>>), RetValueType>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).lock_phase() is Acquire,
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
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
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(steps).snapshot_k().inv(),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ..old(steps).snapshot_k() }),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view()
            == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        ({
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            &&& cpu.state is Running && cpu.owning_ctn == ctn_ptr && cpu.current_prc == Some(prc_ptr) && cpu.current_thrd == Some(thrd_ptr)
            &&& old(krnl).ctn_mp.dom().contains(ctn_ptr) && old(krnl).prc_mp.dom().contains(prc_ptr) && old(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == cpu.ctn_depth
            &&& old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == cpu.prc_depth
            &&& root == (cpu.prc_depth == 0)
        }),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& r == thread_exit_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id)
            &&& !(r is CpuIdle)
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& thread_exit_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, thread_exit_step_bound())
        }),
        ret is Ok ==> ({
            let pk = final(steps).snapshot_k();
            let ctn_perm = ret->Ok_0.1.view();
            &&& ret->Ok_0.0.view() == cpu_lock_perm
            &&& final(lctx).lock_phase() is Acquire
            &&& !root ==> *final(steps) == *old(steps) && *final(krnl) == *old(krnl) && ctn_perm is None
            &&& root ==> {
                &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: final(steps).view().last().new_u })
                &&& container_lock_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id)
                &&& container_lock_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), final(steps).view().last().new_u, cpu_id)
                &&& pk == *final(krnl)
                &&& pk.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id) && pk.cpu_op.view().view()[cpu_id as int] is InStep
                &&& pk.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id)
                &&& pk.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(0))
                &&& final(krnl).ctn_mp.spec_index(ctn_ptr).control() == LockControl::WriteOwner(LockOwnerId::Some(0))
                &&& !final(krnl).ctn_mp.spec_index(ctn_ptr).being_killed() && !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed()
                &&& final(lctx).container_lock_map().index(ctn_ptr) == (TypedHeldLock {
                    lock_id: dynamic_container_lock_id(ctn_ptr, old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth, LockOwnerId::Some(0)), mode: TypedLockMode::Write })
                &&& ctn_perm is Some && ctn_perm->Some_0.state() is WriteLock && ctn_perm->Some_0.thread_id() == final(lctx).thread_id()
                &&& ctn_perm->Some_0.token() == final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id
            }
            &&& !root ==> pk.cpu_arr.spec_index(cpu_id).view().locking_thread() is None && pk.cpu_op.view().view()[cpu_id as int] is Trap
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ..pk })
            &&& final(krnl).ctn_mp.dom().contains(ctn_ptr)
            &&& final(krnl).cpu_op.view().view() == pk.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& final(krnl).cpu_arr.entries_unchanged_except(&pk.cpu_arr, cpu_id)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == pk.cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == pk.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == pk.cpu_arr.spec_index(cpu_id).view().killer_info()
            &&& pk.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pk.cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&pk, final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&pk, final(krnl))
            &&& kernel_endpoint_nonlock_fields_unchanged(pk.edp_mp, final(krnl).edp_mp)
            &&& final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map()
            &&& final(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() }
            &&& final(lctx).process_lock_map().dom().is_empty()
            &&& final(lctx).thread_lock_map().dom().is_empty()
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
        }),
{
    let tracked mut container_lock_perm: Option<LockPerm> = None;
    if root {
        let container_res = wlock_own_container_and_end_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, LockOwnerId::Some(0));
        match container_res {
            DynamicWLockResult::Acquired(perm) => {
                let Tracked(perm) = perm;
                proof {
                    container_lock_perm = Some(perm);
                    // the enter section starts at the boundary of the container lock step; the cpu and the container stay held across it
                    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
                    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
                    assert(krnl.cpu_op.view().view() =~= krnl.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep));
                }
            },
            DynamicWLockResult::Killed(_) => {
                proof {
                    thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
                    process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
                    process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
                    let snap = steps.snapshot_k();
                    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&snap, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
                    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                    assert(kernel_endpoint_nonlock_fields_unchanged(snap.edp_mp, krnl.edp_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
                }
                return Err(thread_exit_running_to_zombie(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(ctn_ptr), Ghost(prc_ptr), thrd_ptr, root, Tracked(cpu_lock_perm),
                    Ghost(thread_exit_step_bound())));
            },
            DynamicWLockResult::DepthConflict { .. } => {
                proof { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); }
                return vstd::pervasive::unreached();
            },
        }
    }
    Ok((Tracked(cpu_lock_perm), Tracked(container_lock_perm)))
}

/// Enter step of thread exit with cpu `cpu_id`, the process, and the running thread write-locked since `pre`, which for the
/// container's root process (`root`) already holds the cpu and the container since the container lock step: write-locks the
/// caller the thread serves, which no killer has marked, wakes it with `callee_exited_result` of its state (EndThread for a caller
/// blocked by the page-fault entry, else ErrorIpcCalleeExited) or frees the dead thread of a killed caller, and records the
/// thread's progress and the enter step on `pre`, after the dead caller's lock step when freeing it drained the 4K cache first.
pub(super) fn thread_exit_enter_with_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, Tracked(thread_lock_perm): Tracked<&LockPerm>, Ghost(pre): Ghost<KernelK>, Ghost(root): Ghost<bool>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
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
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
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
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        root ==> !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == pre.prc_mp.spec_index(prc_ptr).view_rodata(),
        !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr && old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty() && old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None && !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, ..pre }),
        old(krnl).cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        !(pre.cpu_op.view().view()[cpu_id as int] is User),
        old(krnl).cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).ctn_mp == pre.ctn_mp,
        old(krnl).prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, old(krnl).edp_mp),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running && !pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        if root {
            &&& pre.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id) && pre.cpu_op.view().view()[cpu_id as int] is InStep
            &&& pre.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id) && pre.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(0))
        } else { pre.cpu_arr.spec_index(cpu_id).view().locking_thread() is None },
        pre.prc_mp.spec_index(prc_ptr).locking_thread() is None && pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        root ==> !pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        !pre.prc_mp.spec_index(prc_ptr).being_killed() && !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        root ==> old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ({
            let thread = final(krnl).thrd_mp.spec_index(thrd_ptr).view();
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view().len() <= old(steps).view().len() + 2
            &&& thread_exit_partial_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(pre), cpu_id)
            &&& thread_exit_reclaim_count(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id) == 0
            &&& thread_exit_syscall_result(kernel_k_to_kernel_u(pre), cpu_id) == RetValueType::CpuIdle
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() }
            &&& final(lctx).process_lock_map().dom() =~= set![prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![thrd_ptr]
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
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == prc_ptr && thread.owning_ctn == ctn_ptr
            &&& thread.caller is None && thread.callee is None && thread.temp_alloc_empty() && thread.reserved_pcid.view() is None && thread.free_quota_pending_empty()
            &&& thread.syscall_progress.view() == Some(SyscallProgress::ThreadExit { next: 0 })
        }),
{
    let ghost held_k = *krnl;
    let ghost held_lctx = *lctx;
    proof { thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); }
    let caller = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm)).caller;
    proof {
        assert(krnl.thrd_mp.spec_index(thrd_ptr).view().callee is None && (caller matches Some(caller_ptr) ==> {
            &&& krnl.thrd_mp.dom().contains(caller_ptr)
            &&& caller_ptr != thrd_ptr
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().state.is_reply_waiting()
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr)
            &&& krnl.thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr
        })) by { thread_caller_callee_wf_at(krnl.thrd_mp, thrd_ptr); };
    }
    if let Some(caller_ptr) = caller {
        let caller_res = krnl.wlock_reply_waiting_caller_unless_killed(caller_ptr, Tracked(&mut *lctx));
        if caller_res.is_none() {
            proof { process_thread_wf_killed_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); }
            return vstd::pervasive::unreached();
        }
        let Tracked(caller_lock_perm) = caller_res.unwrap();
        proof { thread_objects_wf_at(krnl.thrd_mp, caller_ptr); }
        let (caller_dangling, caller_in_interrupt) = match krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm)).state {
            ThreadState::DANGLING => (true, false),
            ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
            _ => (false, false),
        };
        if caller_dangling {
            thread_exit_enter_free_dead_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, caller_ptr, Ghost(ctn_ptr), Ghost(prc_ptr),
                Tracked(&thread_lock_perm), Tracked(caller_lock_perm), Ghost(pre), Ghost(held_k), Ghost(held_lctx), Ghost(root));
            proof { thread_exit_syscall_result_from_k(&pre, cpu_id, RetValueType::CpuIdle); }
            return;
        }
        let result = if caller_in_interrupt { RetValueType::EndThread } else { RetValueType::ErrorIpcCalleeExited };
        wake_waiting_reply_caller(krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, thrd_ptr, caller_ptr, result, Tracked(&thread_lock_perm), Tracked(caller_lock_perm));
    } else {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); }
    }
    thread_exit_enter_record_progress(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), thrd_ptr, Ghost(cpu_id), Ghost(ctn_ptr), Ghost(prc_ptr), Tracked(thread_lock_perm),
        Ghost(pre), Ghost(held_k), Ghost(held_lctx), Ghost(caller), Ghost(root));
    proof { thread_exit_syscall_result_from_k(&pre, cpu_id, RetValueType::CpuIdle); }
}
} // verus!
