use vstd::prelude::*;
use crate::*;
use super::super::syscall_kill_process::syscall_kill_process_spec::*;
use super::super::syscall_kill_process::syscall_kill_process_walk::*;
use super::super::syscall_kill_process::syscall_kill_process_walk_spec::*;
use super::super::syscall_kill_process::syscall_kill_process_reclaim::{kill_reclaim_target, kill_retire_zombie, kill_reclaim_live};
use super::syscall_kill_container_retire_root::kill_container_retire_root;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_trace::kill_container_trace_push;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_cpus_trace::kill_container_cpus_pre_from_k;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_walk_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_walk_trace::*;

verus! {
/// Kill every process of the target `target`, which has no child container: mark its root process, walk the process
/// tree below it as a process kill scoped to the container, and retire the emptied root.
pub(crate) fn kill_container_kill_processes(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, target: RwLockContainerPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockContainerPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockContainerPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        kill_container_walk_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, *cpu_perm, *process_perm, *thread_perm, *owner_perm,
            *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).ctn_mp.spec_index(target).view().children.view().len() == 0,
        !old(krnl).ctn_mp.spec_index(target).view().root_process_removed.view(),
    ensures
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
            &&& c != target ==> final(krnl).ctn_mp.spec_index(c).view().root_process_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_process_removed.view()
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + 3 * process_tables_step_bound() * kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                + 3 * process_tables_step_bound() * kill_container_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) <= kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + 2 * kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + 3 * kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                + 2 * kill_container_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
                + 3 * kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
                + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_container_walk_state(*final(krnl), *final(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, *cpu_perm, *process_perm, *thread_perm, *owner_perm,
            *chain_perms),
        final(krnl).ctn_mp.spec_index(target).view().root_process_removed.view(),
        final(krnl).ctn_mp.spec_index(target).view().children.view().len() == 0,
{
    let ghost scope = KillScope::Container { container: target };
    let tracked container_perm = chain_perms.tracked_borrow(target);
    let (root_ptr, Tracked(pchain_perms)) = kill_container_mark_root(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, owner_ptr, target,
        Ghost(killer_info), Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(owner_perm), Ghost(start), Ghost(pre), Ghost(ctx));
    let tracked mut pchain_perms = pchain_perms;
    let ghost marked_k = *krnl;
    let ghost marked_lctx = *lctx;
    proof {
        assert(kernel_steps_prefix_unchanged(old(steps).view(), old(steps).view())) by { reveal(kernel_steps_prefix_unchanged); };
        steps_extended_implies_kill_container_retire_count_monotone(old(steps).view(), steps.view(), start, cpu_id);
        steps_extended_implies_kill_container_thread_count_monotone(old(steps).view(), steps.view(), start, cpu_id);
        steps_extended_implies_kill_container_reclaim_count_monotone(old(steps).view(), steps.view(), start, cpu_id);
        let ri = kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id);
        let rc = kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id);
        assert(3 * process_tables_step_bound() * ri <= 3 * process_tables_step_bound() * rc) by (nonlinear_arith) requires ri <= rc;
    }
    let ghost mut pchain: Seq<RwLockProcessPtr> = seq![root_ptr];
    let mut ptarget = root_ptr;
    let mut done = false;
    while !done
        invariant
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.kernel_view_locking_state() is Acquire,
            steps.snapshot_k() == *krnl,
            0 <= start <= old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            kill_container_table_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                + 3 * process_tables_step_bound() * kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                <= kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                    + 3 * process_tables_step_bound() * kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id),
            kill_container_own_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) <= kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
            kill_container_page_move_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
            kill_container_other_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                + 2 * kill_container_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                + 3 * kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
                <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
                    + 2 * kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                    + 3 * kill_container_thread_count(steps.view().subrange(start, steps.view().len() as int), cpu_id)
                    + kill_container_reclaim_count(steps.view().subrange(start, steps.view().len() as int), cpu_id) + pchain.len(),
            ctx is Container,
            scope == (KillScope::Container { container: target }),
            kill_walk_state(*krnl, *lctx, cpu_id, scope, prc_ptr, thrd_ptr, pchain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, pchain_perms),
            0 < pchain.len(),
            ptarget == pchain[pchain.len() - 1],
            pchain.len() <= usize::MAX as nat + 1,
            pchain[0] == root_ptr,
            done ==> pchain.len() == 1,
            done ==> krnl.prc_mp.spec_index(ptarget).view().children.view().len() == 0 && krnl.prc_mp.spec_index(ptarget).view().owned_threads.view().len() == 0,
            killer_info.process == prc_ptr,
            lctx.container_lock_map() == marked_lctx.container_lock_map(),
            krnl.cpu_arr.spec_index(cpu_id).view().view().view() == marked_k.cpu_arr.spec_index(cpu_id).view().view().view(),
            forall|c: RwLockContainerPtr| #![trigger marked_lctx.container_lock_map().dom().contains(c)] marked_lctx.container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.dom().contains(c)
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == marked_k.ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == marked_k.ctn_mp.spec_index(c).killer_info()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == marked_k.ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).view().uppertree_seq == marked_k.ctn_mp.spec_index(c).view().uppertree_seq
                &&& krnl.ctn_mp.spec_index(c).view().children == marked_k.ctn_mp.spec_index(c).view().children
                &&& typed_lock_map_contains_mode(marked_lctx.container_lock_map(), c, TypedLockMode::Write) ==> krnl.ctn_mp.spec_index(c).view().root_process_removed.view() == marked_k.ctn_mp.spec_index(c).view().root_process_removed.view()
            },
        decreases
            kill_process_walk_remaining(krnl.prc_mp, pchain, !done),
            if done { 0 } else { krnl.prc_mp.spec_index(ptarget).view().owned_threads.view().len() },
    {
        let ghost iter_k = *krnl;
        let ghost iter_lctx = *lctx;
        let ghost iter_perms = pchain_perms;
        let ghost iter_steps = steps.view();
        proof {
            process_perms_wf_implies_map_perms_wf(krnl.prc_mp);
            process_perms_wf_at(krnl.prc_mp, ptarget);
            krnl.prc_mp.spec_index(ptarget).view().children.wf_implies_view_len_eq_len(); krnl.prc_mp.spec_index(ptarget).view().owned_threads.wf_implies_view_len_eq_len();
        }
        let (has_children, has_threads) = {
            let tracked ptarget_perm = pchain_perms.tracked_borrow(ptarget);
            let process = krnl.prc_mp.borrow_typed(ptarget, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(ptarget_perm));
            (process.children.len() != 0, process.owned_threads.len() != 0)
        };
        if has_children {
            let next = kill_mark_child(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ptarget, Ghost(killer_info), Ghost(pchain),
                Tracked(&mut pchain_perms), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
            proof {
                kill_chain_children_unchanged_implies_walk_remaining_push_smaller(iter_k, iter_lctx, cpu_id, scope, prc_ptr, thrd_ptr, pchain, KillStage::Walk, *cpu_perm, *process_perm,
                    *thread_perm, iter_perms, krnl.prc_mp, next);
                pchain = pchain.push(next);
            }
            ptarget = next;
        } else if has_threads {
            kill_first_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ptarget, Ghost(killer_info), Ghost(pchain), Tracked(&pchain_perms),
                Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
            proof {
                kill_chain_children_unchanged_implies_walk_remaining_unchanged(iter_k, iter_lctx, cpu_id, scope, prc_ptr, thrd_ptr, pchain, KillStage::Walk, *cpu_perm, *process_perm,
                    *thread_perm, iter_perms, krnl.prc_mp);
            }
        } else if ptarget == root_ptr {
            done = true;
            assert(kill_process_walk_remaining(krnl.prc_mp, pchain, false) < kill_process_walk_remaining(krnl.prc_mp, pchain, true)) by { reveal(kill_process_walk_remaining); };
        } else {
            let parent = kill_reclaim_target(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ptarget, Ghost(pchain), Tracked(&mut pchain_perms),
                Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
            proof {
                kill_chain_parent_child_removed_implies_walk_remaining_pop_smaller(iter_k, iter_lctx, cpu_id, scope, prc_ptr, thrd_ptr, pchain, KillStage::Walk, *cpu_perm, *process_perm,
                    *thread_perm, iter_perms, krnl.prc_mp, parent, ptarget);
                pchain = pchain.drop_last();
            }
            ptarget = parent;
        }
        proof {
            assert(kernel_steps_prefix_unchanged(iter_steps, iter_steps)) by { reveal(kernel_steps_prefix_unchanged); };
            steps_extended_implies_kill_container_retire_count_monotone(iter_steps, steps.view(), start, cpu_id);
            steps_extended_implies_kill_container_thread_count_monotone(iter_steps, steps.view(), start, cpu_id);
            steps_extended_implies_kill_container_reclaim_count_monotone(iter_steps, steps.view(), start, cpu_id);
            let ri = kill_container_retire_count(iter_steps.subrange(start, iter_steps.len() as int), cpu_id);
            let rc = kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id);
            assert(3 * process_tables_step_bound() * ri <= 3 * process_tables_step_bound() * rc) by (nonlinear_arith) requires ri <= rc;
            assert(ri < rc ==> 3 * process_tables_step_bound() * ri + 3 * process_tables_step_bound() <= 3 * process_tables_step_bound() * rc) by (nonlinear_arith);
        }
    }
    let ghost loop_steps = steps.view();
    proof {
        process_perms_wf_implies_map_perms_wf(krnl.prc_mp); process_perms_wf_at(krnl.prc_mp, ptarget);
        assert(kernel_steps_prefix_unchanged(loop_steps, loop_steps)) by { reveal(kernel_steps_prefix_unchanged); };
    }
    let zombie = {
        let tracked ptarget_perm = pchain_perms.tracked_borrow(ptarget);
        krnl.prc_mp.borrow_typed(ptarget, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(ptarget_perm)).zombie
    };
    if zombie {
        kill_retire_zombie(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ptarget, Ghost(pchain), Tracked(&pchain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    } else {
        kill_reclaim_live(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ptarget, Ghost(pchain), Tracked(&pchain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    }
    proof {
        process_perms_wf_at(krnl.prc_mp, ptarget); steps_extended_implies_kill_container_retire_count_monotone(loop_steps, steps.view(), start, cpu_id);
        steps_extended_implies_kill_container_thread_count_monotone(loop_steps, steps.view(), start, cpu_id); steps_extended_implies_kill_container_reclaim_count_monotone(loop_steps, steps.view(), start, cpu_id);
    }
    let ghost root_steps = steps.view();
    kill_container_retire_root(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ptarget, Ghost(pchain), Tracked(&mut pchain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(container_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    proof {
        steps_extended_implies_kill_container_table_count_le_len_added(loop_steps, steps.view(), start, cpu_id);
        assert(kernel_steps_prefix_unchanged(root_steps, root_steps)) by { reveal(kernel_steps_prefix_unchanged); };
        steps_extended_implies_kill_container_thread_count_monotone(root_steps, steps.view(), start, cpu_id);
        steps_extended_implies_kill_container_reclaim_count_monotone(root_steps, steps.view(), start, cpu_id);
        let ri = kill_container_retire_count(loop_steps.subrange(start, loop_steps.len() as int), cpu_id);
        let rc = kill_container_retire_count(steps.view().subrange(start, steps.view().len() as int), cpu_id);
        assert(3 * process_tables_step_bound() * ri + 3 * process_tables_step_bound() <= 3 * process_tables_step_bound() * rc) by (nonlinear_arith) requires ri < rc;
        process_perms_wf_implies_map_perms_wf(krnl.prc_mp); krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    }
}

/// Mark and write-lock the root process of the target `target`, which has no child container but owns processes, and
/// walk that process as a process kill scoped to the container. The killer's own process marks no root, so the root
/// carries no mark.
pub(crate) fn kill_container_mark_root(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner_ptr: RwLockContainerPtr, target: RwLockContainerPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockContainerPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockContainerPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
) -> (ret: (RwLockProcessPtr, Tracked<Map<RwLockProcessPtr, LockPerm>>))
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        kill_container_walk_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, owner_ptr, killer_info, chain, *cpu_perm, *process_perm, *thread_perm, *owner_perm,
            *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).ctn_mp.spec_index(target).view().children.view().len() == 0,
        !old(krnl).ctn_mp.spec_index(target).view().root_process_removed.view(),
    ensures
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
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, KillScope::Container { container: target }, prc_ptr, thrd_ptr, seq![ret.0], None, KillStage::Walk, *cpu_perm,
            *process_perm, *thread_perm, ret.1.view()),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof { container_perms_wf_implies_map_perms_wf(krnl.ctn_mp); container_perms_wf_at(krnl.ctn_mp, target); }
    let root_ptr = {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        krnl.ctn_mp.borrow_typed(target, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(target_perm)).root_process
    };
    proof {
        let tree = krnl.ctn_mp.spec_index(target).view_ghost().owned_processes.view();
        container_process_wf_root_at(krnl.ctn_mp, krnl.prc_mp, target); container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, target, root_ptr);
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, root_ptr); per_container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, target);
        process_root_wf_at(root_ptr, tree, krnl.prc_mp, root_ptr); process_children_parent_wf_parent_at(root_ptr, tree, krnl.prc_mp, root_ptr);
        if let Some(parent_ptr) = krnl.prc_mp.spec_index(root_ptr).view_rodata().view().parent { process_children_parent_wf_at(root_ptr, tree, krnl.prc_mp, parent_ptr, root_ptr); }
        assert(krnl.prc_mp.spec_index(root_ptr).view_rodata().view().owning_container != krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container) by {
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        };
        assert(!krnl.prc_mp.spec_index(root_ptr).being_killed()) by {
            process_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, root_ptr); krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr);
            krnl.prc_mp.typed_lock_map_aligned_locked_at(lctx.process_lock_map(), lctx.thread_id(), root_ptr);
        };
    }
    let Tracked(root_perm) = krnl.try_wlock_process_and_mark_kill(root_ptr, prc_ptr, thrd_ptr, Ghost(killer_info), Tracked(&mut *lctx)).unwrap();
    let ghost marked_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(KillScope::Container { container: target }, root_ptr, KillStage::Walk)), Tracked(&*lctx),
        Tracked(thread_perm));
    let ghost entered_k = *krnl;
    proof {
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        let before_u = kernel_k_to_kernel_u(before);
        kill_container_cpus_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, ContainerKillStage::Walk);
        kill_container_mark_root_pre_from_k(&before, target, root_ptr);
        kernel_process_locked_and_marked_implies_u_step(&before, &marked_k, root_ptr, cpu_id);
        kernel_thread_syscall_progress_changed_implies_u_step(&marked_k, &entered_k, thrd_ptr);
        kill_container_mark_root_step_from_u(before_u, kernel_k_to_kernel_u(marked_k), kernel_k_to_kernel_u(entered_k), cpu_id, thrd_ptr, target, root_ptr);
        kill_container_trace_push(&*steps, before_steps, start, pre, before_u, kernel_k_to_kernel_u(entered_k), cpu_id, ctx);
    }
    let tracked mut pchain_perms = Map::<RwLockProcessPtr, LockPerm>::tracked_empty();
    proof { pchain_perms.tracked_insert(root_ptr, root_perm); }
    (root_ptr, Tracked(pchain_perms))
}
} // verus!
