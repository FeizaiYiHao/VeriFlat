use vstd::prelude::*;
use crate::*;
use super::super::syscall_kill_process::syscall_kill_process_spec::*;
use super::syscall_kill_container_cpus::kill_container_cpus;
use super::syscall_kill_container_pages::kill_container_pages;
use super::syscall_kill_container_retire::kill_container_retire;
use super::syscall_kill_container_walk_processes::kill_container_kill_processes;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_cpus_trace::kill_container_cpus_pre_from_k;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_walk_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_walk_trace::*;

verus! {
/// Walk the marked child container `child_ptr` of the killer's container `owner_ptr` until every container below it is
/// retired, then clear the kill and unlock the cpu, the killer's container, the process, and the thread.
pub(crate) fn kill_container_walk_and_finish(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, child_ptr: RwLockContainerPtr, Ghost(killer_info): Ghost<KillerInfo>, Tracked(cpu_perm): Tracked<LockPerm>,
    Tracked(process_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>, Tracked(owner_perm): Tracked<LockPerm>,
    Tracked(chain_perms): Tracked<Map<RwLockContainerPtr, LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(child_index): Ghost<usize>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, KillTraceCtx::Container { child_index }),
        kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= 3 * process_tables_step_bound() * kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) <= (NUM_CPUS + 6) * kill_container_ctn_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) <= 3 * NUM_PAGES * kill_container_ctn_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= 2 * kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + 3 * kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_walk_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, seq![child_ptr], cpu_perm, process_perm, thread_perm, owner_perm,
            chain_perms),
        !old(krnl).ctn_mp.spec_index(child_ptr).view().root_process_removed.view(),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_container_syscall_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, kernel_k_to_kernel_u(*final(krnl)), cpu_id, child_index, true),
{
    let ghost ctx = KillTraceCtx::Container { child_index };
    let tracked mut chain_perms = chain_perms;
    let ghost mut chain: Seq<RwLockContainerPtr> = seq![child_ptr];
    let mut target = child_ptr;
    let mut processes_left = true;
    let mut walking = true;
    while walking
        invariant
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.kernel_view_locking_state() is Acquire,
            steps.snapshot_k() == *krnl,
            0 <= start <= old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= 3 * process_tables_step_bound() * kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
            kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) + 1
                <= (NUM_CPUS + 6) * kill_container_ctn_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) + chain.len() + if walking && !processes_left { 1int } else { 0int },
            kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= 3 * NUM_PAGES * kill_container_ctn_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
            kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                <= 2 * kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                + 3 * kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                + kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
            ctx == (KillTraceCtx::Container { child_index }),
            kill_container_walk_state(*krnl, *lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm, process_perm, thread_perm, owner_perm, chain_perms),
            old(lctx).cpu_id() == cpu_id,
            chain.len() <= MAX_CONTAINER_TREE_DEPTH,
            walking == (0 < chain.len()),
            walking ==> target == chain[chain.len() - 1],
            walking ==> processes_left == !krnl.ctn_mp.spec_index(target).view().root_process_removed.view(),
            walking && !processes_left ==> krnl.ctn_mp.spec_index(target).view().children.view().len() == 0,
        decreases kill_container_walk_remaining(krnl.ctn_mp, chain, walking), if processes_left { 1int } else { 0int },
    {
        let ghost iter_k = *krnl;
        let ghost iter_lctx = *lctx;
        let ghost iter_perms = chain_perms;
        let ghost iter_steps = steps.view();
        if processes_left {
            proof { container_perms_wf_implies_map_perms_wf(krnl.ctn_mp); container_perms_wf_at(krnl.ctn_mp, target); krnl.ctn_mp.spec_index(target).view().children.wf_implies_view_len_eq_len(); }
            let has_children = {
                let tracked target_perm = chain_perms.tracked_borrow(target);
                krnl.ctn_mp.borrow_typed(target, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(target_perm)).children.len() != 0
            };
            if has_children {
                let next = kill_container_mark_child(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, owner_ptr, target, Ghost(killer_info), Ghost(chain),
                    Tracked(&mut chain_perms), Tracked(&cpu_perm), Tracked(&process_perm), Tracked(&thread_perm), Tracked(&owner_perm), Ghost(start), Ghost(pre), Ghost(ctx));
                proof {
                    kill_container_chain_held_unchanged_implies_walk_remaining_push_smaller(iter_k, iter_lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm,
                        process_perm, thread_perm, owner_perm, iter_perms, krnl.ctn_mp, next);
                    chain = chain.push(next);
                }
                target = next;
            } else {
                kill_container_kill_processes(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, owner_ptr, target, Ghost(killer_info), Ghost(chain),
                    Tracked(&chain_perms), Tracked(&cpu_perm), Tracked(&process_perm), Tracked(&thread_perm), Tracked(&owner_perm), Ghost(start), Ghost(pre), Ghost(ctx));
                proof {
                    kill_container_chain_children_unchanged_implies_walk_remaining_unchanged(iter_k, iter_lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm,
                        process_perm, thread_perm, owner_perm, iter_perms, krnl.ctn_mp);
                }
                processes_left = false;
            }
        } else {
            let parent = kill_container_retire_target(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, owner_ptr, target, Ghost(killer_info), Ghost(chain),
                Tracked(&mut chain_perms), Tracked(&cpu_perm), Tracked(&process_perm), Tracked(&thread_perm), Tracked(&owner_perm), Ghost(start), Ghost(pre), Ghost(ctx));
            proof {
                kill_container_chain_parent_child_removed_implies_walk_remaining_pop_smaller(iter_k, iter_lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm,
                    process_perm, thread_perm, owner_perm, iter_perms, krnl.ctn_mp, parent, target);
                chain = chain.drop_last();
            }
            if parent == owner_ptr { walking = false; } else { target = parent; processes_left = true; }
        }
        proof {
            assert(kernel_steps_prefix_unchanged(iter_steps, iter_steps)) by { reveal(kernel_steps_prefix_unchanged); };
            steps_extended_implies_kill_container_retire_count_monotone(iter_steps, steps.view(), start, cpu_id);
            steps_extended_implies_kill_container_ctn_retire_count_monotone(iter_steps, steps.view(), start, cpu_id);
            steps_extended_implies_kill_container_thread_count_monotone(iter_steps, steps.view(), start, cpu_id);
            steps_extended_implies_kill_container_reclaim_count_monotone(iter_steps, steps.view(), start, cpu_id);
            let ri = kill_container_retire_count(iter_steps.subrange(start, iter_steps.len() as int), cpu_id);
            let rc = kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id);
            assert(3 * process_tables_step_bound() * ri <= 3 * process_tables_step_bound() * rc) by (nonlinear_arith) requires ri <= rc;
            let ci = kill_container_ctn_retire_count(iter_steps.subrange(start, iter_steps.len() as int), cpu_id);
            let cc = kill_container_ctn_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id);
            assert((NUM_CPUS + 6) * ci <= (NUM_CPUS + 6) * cc) by (nonlinear_arith) requires ci <= cc;
            assert(ci < cc ==> (NUM_CPUS + 6) * ci + (NUM_CPUS + 6) <= (NUM_CPUS + 6) * cc) by (nonlinear_arith);
            assert(3 * NUM_PAGES * ci <= 3 * NUM_PAGES * cc) by (nonlinear_arith) requires ci <= cc;
            assert(ci < cc ==> 3 * NUM_PAGES * ci + 3 * NUM_PAGES <= 3 * NUM_PAGES * cc) by (nonlinear_arith);
        }
    }
    proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); }
    let ghost walk_k = *krnl;
    let ghost walk_lctx = *lctx;
    let ghost finish_before = steps.view();
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_perm));
    let ghost cleared_k = *krnl;
    proof {
        assert(krnl.prc_mp.spec_index(prc_ptr).view().owned_threads.view().len() != 0) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); };
        assert(!krnl.ctn_mp.spec_index(owner_ptr).view_ghost().owned_processes.view().is_empty()) by {
            process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        };
    }
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_perm));
    krnl.wunlock_container(owner_ptr, Tracked(&mut *lctx), Tracked(owner_perm));
    assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
    proof {
        steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, thrd_ptr);
        kill_container_finish_pre_from_k(&walk_k, &walk_lctx, cpu_id, owner_ptr, prc_ptr, thrd_ptr);
        kernel_thread_syscall_progress_changed_implies_u_step(&walk_k, &cleared_k, thrd_ptr);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&cleared_k, krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&cleared_k, krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(cleared_k.ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        kernel_cpu_process_thread_endpoint_lock_modes_changed_implies_u_step(&cleared_k, &*krnl, &*lctx, cpu_id, prc_ptr, thrd_ptr, None, false, Some(owner_ptr), false, None);
        kill_container_finish_step_from_u(kernel_k_to_kernel_u(walk_k), kernel_k_to_kernel_u(cleared_k), kernel_k_to_kernel_u(*krnl), cpu_id, owner_ptr, prc_ptr, thrd_ptr);
        kill_container_trace_finish_step(&*steps, finish_before, start, pre, kernel_k_to_kernel_u(walk_k), kernel_k_to_kernel_u(*krnl), cpu_id, child_index);
        no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx);
    }
}

/// Descend from the target `target` into its first child container: mark and write-lock the child and record its walk.
/// The child of the write-held target carries no mark of another killer and still owns processes.
pub(crate) fn kill_container_mark_child(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, target: RwLockContainerPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockContainerPtr>>,
    Tracked(chain_perms): Tracked<&mut Map<RwLockContainerPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
) -> (ret: RwLockContainerPtr)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        kill_container_walk_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, *cpu_perm, *process_perm, *thread_perm, *owner_perm,
            *old(chain_perms)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        0 < old(krnl).ctn_mp.spec_index(target).view().children.view().len(),
        !old(krnl).ctn_mp.spec_index(target).view().root_process_removed.view(),
    ensures
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) <= kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_walk_state(*final(krnl), *final(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain.push(ret), *cpu_perm, *process_perm, *thread_perm,
            *owner_perm, *final(chain_perms)),
        !final(krnl).ctn_mp.spec_index(ret).view().root_process_removed.view(),
        chain.len() < MAX_CONTAINER_TREE_DEPTH,
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof { container_perms_wf_implies_map_perms_wf(krnl.ctn_mp); container_perms_wf_at(krnl.ctn_mp, target); krnl.ctn_mp.spec_index(target).view().children.wf_implies_view_len_eq_len(); }
    let child_ptr = {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        krnl.ctn_mp.borrow_typed(target, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(target_perm)).children.get(0)
    };
    proof {
        let target_depth = krnl.ctn_mp.spec_index(target).view_rodata().view().depth;
        let owner_depth = krnl.ctn_mp.spec_index(owner_ptr).view_rodata().view().depth;
        let child_uppers = krnl.ctn_mp.spec_index(child_ptr).view().uppertree_seq.view();
        assert({
            let child_ro = krnl.ctn_mp.spec_index(child_ptr).view_rodata().view();
            &&& krnl.ctn_mp.dom().contains(child_ptr)
            &&& child_ro.parent == Some(target)
            &&& child_ro.depth == target_depth + 1
            &&& child_ro.depth <= MAX_CONTAINER_TREE_DEPTH
            &&& child_uppers.contains(owner_ptr)
        }) by {
            container_children_parent_wf_at(krnl.rt_ctn, krnl.ctn_mp, target, child_ptr); container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, child_ptr);
            container_perms_wf_at(krnl.ctn_mp, child_ptr); container_uppertree_seq_parent_wf_at(krnl.rt_ctn, krnl.ctn_mp, child_ptr);
            container_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, target, owner_ptr); container_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, child_ptr, target);
        };
        assert(!krnl.ctn_mp.spec_index(child_ptr).being_killed()) by {
            container_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, child_ptr); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), target);
            krnl.ctn_mp.typed_lock_map_aligned_locked_at(lctx.container_lock_map(), lctx.thread_id(), child_ptr);
        };
    }
    let Tracked(child_perm) = krnl.try_wlock_container_and_mark_kill(child_ptr, Ghost(killer_info), Tracked(&mut *lctx)).unwrap();
    proof { container_perms_wf_at(before.ctn_mp, child_ptr); }
    let ghost marked_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_container_progress(child_ptr, ContainerKillStage::Walk)), Tracked(&*lctx), Tracked(thread_perm));
    let ghost entered_k = *krnl;
    proof {
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        let before_u = kernel_k_to_kernel_u(before);
        kill_container_cpus_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, ContainerKillStage::Walk);
        kill_container_mark_child_pre_from_k(&before, child_ptr);
        kernel_container_locked_and_marked_implies_u_step(&before, &marked_k, child_ptr, cpu_id);
        kernel_thread_syscall_progress_changed_implies_u_step(&marked_k, &entered_k, thrd_ptr);
        kill_container_mark_child_step_from_u(before_u, kernel_k_to_kernel_u(marked_k), kernel_k_to_kernel_u(entered_k), cpu_id, thrd_ptr, target, child_ptr);
        kill_container_trace_push(&*steps, before_steps, start, pre, before_u, kernel_k_to_kernel_u(entered_k), cpu_id, ctx);
        chain_perms.tracked_insert(child_ptr, child_perm);
    }
    child_ptr
}

/// Retire the target `target`, which has no child container and no process left: move its cpus and free pages to the
/// killer's container `owner_ptr`, retire it, and walk its parent, which is returned.
pub(crate) fn kill_container_retire_target(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, target: RwLockContainerPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockContainerPtr>>,
    Tracked(chain_perms): Tracked<&mut Map<RwLockContainerPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
) -> (parent: RwLockContainerPtr)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        kill_container_walk_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, *cpu_perm, *process_perm, *thread_perm, *owner_perm,
            *old(chain_perms)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).ctn_mp.spec_index(target).view().children.view().len() == 0,
        old(krnl).ctn_mp.spec_index(target).view().root_process_removed.view(),
    ensures
        final(krnl).ctn_mp.spec_index(parent).view().children.view() == old(krnl).ctn_mp.spec_index(parent).view().children.view().remove_value(target),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)]
            old(lctx).container_lock_map().dom().contains(c) && c != target && c != parent ==> final(krnl).ctn_mp.dom().contains(c)
                && final(krnl).ctn_mp.spec_index(c).view().children.view() == old(krnl).ctn_mp.spec_index(c).view().children.view(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) <= kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + NUM_CPUS + 4,
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            <= kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 3 * NUM_PAGES,
        kill_container_ctn_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1 <= kill_container_ctn_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_container_walk_state(*final(krnl), *final(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain.drop_last(), *cpu_perm, *process_perm, *thread_perm,
            *owner_perm, *final(chain_perms)),
        parent == if chain.len() == 1 { owner_ptr } else { chain[chain.len() - 2] },
        chain.len() > 1 ==> parent != owner_ptr,
        chain.len() > 1 ==> !final(krnl).ctn_mp.spec_index(parent).view().root_process_removed.view(),
{
    proof {
        container_perms_wf_at(krnl.ctn_mp, target); container_root_removed_implies_no_owned_processes(*krnl, target); container_without_children_and_processes_owns_no_threads(*krnl, target);
        if chain.len() > 1 { assert(krnl.ctn_mp.spec_index(chain[chain.len() - 1]).view_rodata().view().parent == Some(chain[chain.len() - 2])); }
    }
    let parent = krnl.ctn_mp.borrow_rodata(target).borrow().parent.unwrap();
    let tracked container_perm = chain_perms.tracked_remove(target);
    let (cpu_set_ptr, Tracked(cpu_set_perm)) = kill_container_cpus(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, owner_ptr,
        Ghost(killer_info), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(&container_perm), Ghost(start), Ghost(pre), Ghost(ctx));
    proof {
        container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, target); cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, cpu_set_ptr);
        process_perms_wf_implies_map_perms_wf(krnl.prc_mp); krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
        krnl.ctn_mp.typed_lock_map_aligned_held_in_dom(lctx.container_lock_map(), lctx.thread_id());
        assert(krnl.ctn_mp.spec_index(target).view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty()
            && krnl.ctn_mp.spec_index(target).view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty()) by {
                container_root_removed_implies_no_owned_processes(*krnl, target); container_without_children_and_processes_owns_no_threads(*krnl, target);
            };
    }
    kill_container_pages(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, owner_ptr, Tracked(cpu_perm), Tracked(process_perm),
        Tracked(thread_perm), Tracked(&container_perm), Tracked(owner_perm), Ghost(start), Ghost(pre), Ghost(ctx));
    proof {
        assert(kernel_steps_prefix_unchanged(old(steps).view(), old(steps).view())) by { reveal(kernel_steps_prefix_unchanged); };
        steps_extended_implies_kill_container_ctn_retire_count_monotone(old(steps).view(), steps.view(), start, cpu_id);
    }
    if parent == owner_ptr {
        kill_container_retire(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, parent, owner_ptr, cpu_set_ptr, Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Tracked(container_perm), Tracked(owner_perm), Tracked(owner_perm), Tracked(cpu_set_perm), Ghost(start), Ghost(pre),
            Ghost(ctx));
    } else {
        let tracked parent_perm = chain_perms.tracked_borrow(parent);
        kill_container_retire(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, parent, owner_ptr, cpu_set_ptr, Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Tracked(container_perm), Tracked(parent_perm), Tracked(owner_perm), Tracked(cpu_set_perm), Ghost(start), Ghost(pre),
            Ghost(ctx));
    }
    proof {
        assert(kill_container_walk_state(*krnl, *lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain.drop_last(), *cpu_perm, *process_perm, *thread_perm, *owner_perm,
            *chain_perms)) by { process_perms_wf_implies_map_perms_wf(krnl.prc_mp); reveal(LockedMap::typed_lock_map_aligned); };
    }
    parent
}
/// A walk step that keeps the children of every held container keeps the remaining container walk of `chain`.
pub proof fn kill_container_chain_children_unchanged_implies_walk_remaining_unchanged(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, killer_info: KillerInfo,
    chain: Seq<RwLockContainerPtr>, cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, owner_perm: LockPerm, chain_perms: Map<RwLockContainerPtr, LockPerm>,
    after: ContainerLockedMap,
)
    requires
        kill_container_walk_state(k, lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm, process_perm, thread_perm, owner_perm, chain_perms),
        forall|c: RwLockContainerPtr| #![trigger lctx.container_lock_map().dom().contains(c)]
            lctx.container_lock_map().dom().contains(c) ==> after.dom().contains(c) && after.spec_index(c).view().children == k.ctn_mp.spec_index(c).view().children,
    ensures
        kill_container_walk_remaining(after, chain, true) == kill_container_walk_remaining(k.ctn_mp, chain, true),
{
    reveal(kill_container_walk_remaining);
    vstd::assert_seqs_equal!(kill_container_walk_digits(after, chain), kill_container_walk_digits(k.ctn_mp, chain));
}

/// Descending into `next` while every held container stays unchanged lowers the remaining container walk.
pub proof fn kill_container_chain_held_unchanged_implies_walk_remaining_push_smaller(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, killer_info: KillerInfo,
    chain: Seq<RwLockContainerPtr>, cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, owner_perm: LockPerm, chain_perms: Map<RwLockContainerPtr, LockPerm>,
    after: ContainerLockedMap, next: RwLockContainerPtr,
)
    requires
        kill_container_walk_state(k, lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm, process_perm, thread_perm, owner_perm, chain_perms),
        chain.len() < MAX_CONTAINER_TREE_DEPTH,
        held_containers_unchanged(k.ctn_mp, after, &lctx),
    ensures
        kill_container_walk_remaining(after, chain.push(next), true) < kill_container_walk_remaining(k.ctn_mp, chain, true),
{
    reveal(kill_container_walk_remaining);
    seq_first_difference_smaller_implies_seq_to_nat_smaller(kill_container_walk_digits(k.ctn_mp, chain), kill_container_walk_digits(after, chain.push(next)),
        MAX_CONTAINER_TREE_DEPTH as nat + 1, (NUM_PAGES / 512) as nat + 2, chain.len());
}

/// Retiring the target `target` from the children of its parent `parent`, while the children of every other held container stay unchanged, lowers the remaining container walk; the walk stops once the chain is empty.
pub proof fn kill_container_chain_parent_child_removed_implies_walk_remaining_pop_smaller(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, killer_info: KillerInfo,
    chain: Seq<RwLockContainerPtr>, cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, owner_perm: LockPerm, chain_perms: Map<RwLockContainerPtr, LockPerm>,
    after: ContainerLockedMap, parent: RwLockContainerPtr, target: RwLockContainerPtr,
)
    requires
        kill_container_walk_state(k, lctx, cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, cpu_perm, process_perm, thread_perm, owner_perm, chain_perms),
        0 < chain.len() <= MAX_CONTAINER_TREE_DEPTH,
        target == chain[chain.len() - 1],
        chain.len() > 1 ==> parent == chain[chain.len() - 2],
        k.inv(),
        after.spec_index(parent).view().children.view() == k.ctn_mp.spec_index(parent).view().children.view().remove_value(target),
        forall|c: RwLockContainerPtr| #![trigger lctx.container_lock_map().dom().contains(c)]
            lctx.container_lock_map().dom().contains(c) && c != target && c != parent ==> after.dom().contains(c)
                && after.spec_index(c).view().children.view() == k.ctn_mp.spec_index(c).view().children.view(),
    ensures
        kill_container_walk_remaining(after, chain.drop_last(), chain.len() > 1) < kill_container_walk_remaining(k.ctn_mp, chain, true),
{
    reveal(kill_container_walk_remaining);
    if chain.len() > 1 {
        let parent_children = k.ctn_mp.spec_index(parent).view().children.view();
        assert(parent_children.len() <= NUM_PAGES / 512 && parent_children.remove_value(target).len() + 1 == parent_children.len()) by {
            container_perms_wf_at(k.ctn_mp, parent); k.ctn_mp.spec_index(parent).view().children.wf_implies_view_len_eq_len();
            container_root_wf_at(k.rt_ctn, k.ctn_mp, target); container_linkedlist_wf_at(k.rt_ctn, k.ctn_mp, target);
            reveal(container_children_parent_wf); container_pages_wf_distinct_ptrs_implies_seq_len_le_num_pages_div_512(k.ctn_mp, k.pg_arr, parent_children);
            parent_children.index_of_first_ensures(target);
        };
        seq_first_difference_smaller_implies_seq_to_nat_smaller(kill_container_walk_digits(k.ctn_mp, chain), kill_container_walk_digits(after, chain.drop_last()),
            MAX_CONTAINER_TREE_DEPTH as nat + 1, (NUM_PAGES / 512) as nat + 2, (chain.len() - 2) as nat);
    }
}

/// Containers sit on distinct 2M-aligned pages, so a duplicate-free sequence of containers holds at most `NUM_PAGES / 512`.
pub proof fn container_pages_wf_distinct_ptrs_implies_seq_len_le_num_pages_div_512(ctn_mp: ContainerLockedMap, pg_arr: PageLockedArray, ptrs: Seq<RwLockContainerPtr>)
    requires
        container_pages_wf(ctn_mp, pg_arr),
        ptrs.no_duplicates(),
        forall|c: RwLockContainerPtr| #[trigger] ptrs.contains(c) ==> ctn_mp.dom().contains(c),
    ensures
        ptrs.len() <= NUM_PAGES / 512,
{
    broadcast use Set::lemma_map_contains;
    reveal(container_pages_wf);
    let g = |c: RwLockContainerPtr| (c / 0x200000) as int;
    assert(forall|c1: usize, c2: usize| #![trigger c1 / 0x200000, c2 / 0x200000] c1 % 0x200000 == 0 && c2 % 0x200000 == 0 && c1 / 0x200000 == c2 / 0x200000 ==> c1 == c2) by (bit_vector);
    ptrs.unique_seq_to_set();
    vstd::set_lib::lemma_map_size(ptrs.to_set(), ptrs.to_set().map(g), g);
    vstd::set_lib::lemma_int_range(0, (NUM_PAGES / 512) as int);
    vstd::set_lib::lemma_len_subset(ptrs.to_set().map(g), vstd::set_lib::set_int_range(0, (NUM_PAGES / 512) as int));
}
} // verus!
