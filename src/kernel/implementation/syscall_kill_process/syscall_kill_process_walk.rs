use vstd::prelude::*;
use crate::*;
use super::syscall_kill_process_spec::*;
use super::syscall_kill_process_trace::*;
use super::syscall_kill_process_victim::*;
use super::syscall_kill_process_cut::*;
use super::syscall_kill_process_walk_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::{
    kill_container_table_count, kill_container_page_move_count, kill_container_own_count,
    kill_container_other_count, kill_container_thread_count, kill_container_reclaim_count
};
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_trace::steps_extended_implies_kill_container_thread_count_monotone;

verus! {
/// Descend from the target into its first child: mark and write-lock the child and record its walk. The child of the
/// write-held target carries no mark of another killer.
pub(crate) fn kill_mark_child(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&mut Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
) -> (ret: RwLockProcessPtr)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *old(chain_perms)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        0 < old(krnl).prc_mp.spec_index(target).view().children.view().len(),
        killer_info.prc_ptr == prc_ptr,
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain.push(ret), None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *final(chain_perms)),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); krnl.prc_mp.spec_index(target).view().children.wf_implies_view_len_eq_len(); }
    let child_ptr = {
        let tracked target_perm = chain_perms.tracked_borrow(target);
        krnl.prc_mp.borrow_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm)).children.get(0)
    };
    proof {
        let target_ro = krnl.prc_mp.spec_index(target).view_rodata().view();
        assert({
            let child_ro = krnl.prc_mp.spec_index(child_ptr).view_rodata().view();
            &&& krnl.prc_mp.dom().contains(child_ptr)
            &&& child_ro.parent == Some(target)
            &&& child_ro.depth == target_ro.depth + 1
            &&& child_ro.owning_ctn == target_ro.owning_ctn
            &&& child_ro.ctn_depth == target_ro.ctn_depth
        }) by {
            let tree = krnl.ctn_mp.spec_index(target_ro.owning_ctn).view_ghost().owned_prcs.view();
            let root = krnl.ctn_mp.spec_index(target_ro.owning_ctn).view().root_prc;
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target); container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, target_ro.owning_ctn);
            process_children_parent_wf_at(root, tree, krnl.prc_mp, target, child_ptr); process_root_wf_at(root, tree, krnl.prc_mp, child_ptr);
            container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, target_ro.owning_ctn, child_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, child_ptr);
        };
        assert(!krnl.prc_mp.spec_index(child_ptr).wlocked_by_thread(lctx.thread_id())) by { krnl.prc_mp.typed_lock_map_aligned_locked_at(lctx.process_lock_map(), lctx.thread_id(), child_ptr); };
        if scope is Subtree {
            assert(krnl.prc_mp.spec_index(child_ptr).view().uppertree_seq.view().contains(prc_ptr)) by {
                let uppers = krnl.prc_mp.spec_index(child_ptr).view().uppertree_seq.view();
                let tree = krnl.ctn_mp.spec_index(target_ro.owning_ctn).view_ghost().owned_prcs.view();
                let root = krnl.ctn_mp.spec_index(target_ro.owning_ctn).view().root_prc;
                process_objects_wf_at(krnl.prc_mp, child_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, child_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target); container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, target_ro.owning_ctn); process_root_wf_at(root, tree, krnl.prc_mp, child_ptr);
                process_uppertree_seq_wf_at(root, tree, krnl.prc_mp, child_ptr, target); process_uppertree_seq_wf_at(root, tree, krnl.prc_mp, target, prc_ptr);
                assert(uppers.contains(target)) by { process_uppertree_seq_parent_wf_at(root, tree, krnl.prc_mp, child_ptr); };
            };
        } else {
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, child_ptr);
            assert(krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); };
        }
        assert(!krnl.prc_mp.spec_index(child_ptr).being_killed()) by { process_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, child_ptr); };
    }
    let Tracked(child_perm) = krnl.try_wlock_process_and_mark_kill(child_ptr, prc_ptr, thrd_ptr, Ghost(killer_info), Tracked(&mut *lctx)).unwrap();
    let ghost marked_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, child_ptr, KillStage::Walk)), Tracked(&*lctx), Tracked(thread_perm));
    let ghost entered_k = *krnl;
    proof {
        chain_perms.tracked_insert(child_ptr, child_perm);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        let before_u = kernel_k_to_kernel_u(before);
        kill_step_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope); kill_mark_child_pre_from_k(&before, target, child_ptr);
        kernel_process_locked_and_marked_implies_u_step(&before, &marked_k, child_ptr, cpu_id);
        kernel_thread_syscall_progress_changed_implies_u_step(&marked_k, &entered_k, thrd_ptr);
        kill_mark_child_step_from_u(before_u, kernel_k_to_kernel_u(marked_k), kernel_k_to_kernel_u(entered_k), cpu_id, thrd_ptr, target, child_ptr, scope);
        kill_trace_push(&*steps, before_steps, start, pre, before_u, kernel_k_to_kernel_u(entered_k), cpu_id, ctx);
    }
    child_ptr
}

/// Work on the first thread of the childless target. A thread waiting for a reply leaves the target as an unlocked
/// dangling thread. Any other thread is marked, taken off the scheduler shard, endpoint queue, or remote cpu it occupies (a zombie
/// is killed in place), releases its caller, is unlinked from the target, and is reclaimed.
pub(crate) fn kill_first_thread(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + 35 * kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + 35 * kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let tracked target_perm = chain_perms.tracked_borrow(target);
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); krnl.prc_mp.spec_index(target).view().owned_thrds.wf_implies_view_len_eq_len(); }
    let victim_ptr = krnl.prc_mp.borrow_typed(target, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(target_perm)).owned_thrds.get(0);
    proof {
        let target_ro = krnl.prc_mp.spec_index(target).view_rodata().view();
        assert({
            let victim = krnl.thrd_mp.spec_index(victim_ptr).view();
            &&& krnl.thrd_mp.dom().contains(victim_ptr)
            &&& victim.owning_prc == target
            &&& victim.owning_ctn == target_ro.owning_ctn
            &&& victim.ctn_depth == target_ro.ctn_depth
            &&& victim.prc_depth == target_ro.depth
            &&& !victim.prc_linkedlist_node.is_init()
        }) by { process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, target, victim_ptr); process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, target, victim_ptr); };
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        assert(!krnl.thrd_mp.spec_index(victim_ptr).being_killed()) by {
            assert(!krnl.thrd_mp.spec_index(victim_ptr).wlocked_by_thread(lctx.thread_id())) by { krnl.thrd_mp.typed_lock_map_aligned_locked_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr); };
            process_thread_wf_killed_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr);
        };
        assert(typed_lock_map_ids_lt(lctx.container_lock_map(), LockId {
            ctn_owner: krnl.thrd_mp.spec_index(victim_ptr).container_depth(), prc_owner: krnl.thrd_mp.spec_index(victim_ptr).process_depth(),
            major: krnl.thrd_mp.spec_index(victim_ptr).view().current_lock_major(), minor: krnl.thrd_mp.spec_index(victim_ptr).view().lock_minor_prefix().push(victim_ptr) }))
            by { container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); reveal(LockedMap::typed_lock_map_aligned); };
    }
    let Tracked(victim_perm) = krnl.wlock_kill_victim_thread(victim_ptr, Tracked(&mut *lctx)).unwrap();
    proof {
        assert(!(before.thrd_mp.spec_index(victim_ptr).view().state is IPC_TRANSIT || before.thrd_mp.spec_index(victim_ptr).view().state is KILLED)) by {
            thread_killed_only_when_wlocked_at(before.thrd_mp, victim_ptr); thread_ipc_transit_wf_at(before.thrd_mp, victim_ptr);
        };
    }
    let waiting_reply = match krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&victim_perm)).state {
        ThreadState::WAITING_REPLY { .. } => true,
        _ => false,
    };
    if waiting_reply {
        kill_first_thread_waiting_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
            Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(before), Ghost(before_lctx));
    } else {
        kill_first_thread_other_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(killer_info), Ghost(chain),
            Tracked(chain_perms), Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx),
            Ghost(before), Ghost(before_lctx));
    }
}

/// `kill_first_thread` for a first thread `victim_ptr` waiting for a reply, from the state after it was write-locked; `pre_k` and
/// `pre_lctx` are the state and context before that lock: its descriptors are dropped and it leaves the target as an unlocked
/// dangling thread.
#[inline(always)]
fn kill_first_thread_waiting_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>,
)
    requires
        pre_k == old(steps).snapshot_k(),
        pre_k.inv(),
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        pre_lctx.lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(pre_k, pre_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        pre_k.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < pre_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        pre_k.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        pre_k.thrd_mp.dom().contains(victim_ptr),
        pre_k.thrd_mp.spec_index(victim_ptr).view().owning_prc == target,
        pre_k.thrd_mp.spec_index(victim_ptr).view().owning_ctn == pre_k.prc_mp.spec_index(target).view_rodata().view().owning_ctn,
        pre_k.thrd_mp.spec_index(victim_ptr).view().ctn_depth == pre_k.prc_mp.spec_index(target).view_rodata().view().ctn_depth,
        pre_k.thrd_mp.spec_index(victim_ptr).view().prc_depth == pre_k.prc_mp.spec_index(target).view_rodata().view().depth,
        !pre_k.thrd_mp.spec_index(victim_ptr).being_killed(),
        !(pre_k.thrd_mp.spec_index(victim_ptr).view().state is IPC_TRANSIT || pre_k.thrd_mp.spec_index(victim_ptr).view().state is KILLED),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() is Acquire,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..pre_k }),
        old(krnl).thrd_mp.unchanged_except(&pre_k.thrd_mp, victim_ptr),
        old(krnl).thrd_mp.perms_wf(),
        wlock_ensures(pre_k.thrd_mp.spec_index(victim_ptr), old(krnl).thrd_mp.spec_index(victim_ptr), pre_k.thrd_mp.lock_id_by_key(victim_ptr), old(lctx), victim_perm),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
    ensures
        forall|p: RwLockProcessPtr| #![trigger pre_lctx.process_lock_map().dom().contains(p)]
            pre_lctx.process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == pre_k.prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == pre_lctx.process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == pre_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + 35 * kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + 35 * kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == pre_k.prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == pre_k.prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..pre_k.prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= pre_k.prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == pre_k.prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == pre_k.prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == pre_k.prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < pre_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger pre_lctx.container_lock_map().dom().contains(c)] pre_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == pre_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == pre_k.ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == pre_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == pre_k.ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(pre_lctx.container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == pre_k.ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == pre_k.ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == pre_lctx.container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == pre_k.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == pre_k.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == pre_k.cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost drop_steps = steps.view();
    kill_drop_waiting_victim_descriptors(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(&victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(pre_lctx));
    let ghost cut_steps = steps.view();
    kill_cut_waiting_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(pre_lctx));
    proof {
        assert(drop_steps == old(steps).view());
        kill_steps_added_outside_tables_trans(drop_steps, cut_steps, steps.view(), start, cpu_id, MAX_NUM_ENDPOINT_DESCRIPTORS as nat, 2, (MAX_NUM_ENDPOINT_DESCRIPTORS + 2) as nat);
        reveal(kill_steps_added_outside_tables);
        assert(kill_container_thread_count(drop_steps.subrange(start, drop_steps.len() as int), cpu_id) <= kill_container_thread_count(cut_steps.subrange(start, cut_steps.len() as int), cpu_id));
    }
}

/// `kill_first_thread` for a first thread `victim_ptr` not waiting for a reply, from the state after it was write-locked; `pre_k`
/// and `pre_lctx` are the state and context before that lock: it is marked, taken off its queue or cpu, releases its caller, is
/// unlinked from the target, and is reclaimed.
#[inline(always)]
fn kill_first_thread_other_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>,
)
    requires
        pre_k == old(steps).snapshot_k(),
        pre_k.inv(),
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        pre_lctx.lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(pre_k, pre_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        pre_k.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < pre_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        pre_k.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        pre_k.thrd_mp.dom().contains(victim_ptr),
        pre_k.thrd_mp.spec_index(victim_ptr).view().owning_prc == target,
        pre_k.thrd_mp.spec_index(victim_ptr).view().owning_ctn == pre_k.prc_mp.spec_index(target).view_rodata().view().owning_ctn,
        pre_k.thrd_mp.spec_index(victim_ptr).view().ctn_depth == pre_k.prc_mp.spec_index(target).view_rodata().view().ctn_depth,
        pre_k.thrd_mp.spec_index(victim_ptr).view().prc_depth == pre_k.prc_mp.spec_index(target).view_rodata().view().depth,
        !pre_k.thrd_mp.spec_index(victim_ptr).being_killed(),
        !(pre_k.thrd_mp.spec_index(victim_ptr).view().state is IPC_TRANSIT || pre_k.thrd_mp.spec_index(victim_ptr).view().state is KILLED),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() is Acquire,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..pre_k }),
        old(krnl).thrd_mp.unchanged_except(&pre_k.thrd_mp, victim_ptr),
        old(krnl).thrd_mp.perms_wf(),
        wlock_ensures(pre_k.thrd_mp.spec_index(victim_ptr), old(krnl).thrd_mp.spec_index(victim_ptr), pre_k.thrd_mp.lock_id_by_key(victim_ptr), old(lctx), victim_perm),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().state.is_reply_waiting(),
    ensures
        forall|p: RwLockProcessPtr| #![trigger pre_lctx.process_lock_map().dom().contains(p)]
            pre_lctx.process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == pre_k.prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == pre_lctx.process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == pre_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        scope is Container ==> kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + 35 * kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + 35 * kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == pre_k.prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == pre_k.prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..pre_k.prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= pre_k.prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == pre_k.prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == pre_k.prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == pre_k.prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < pre_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger pre_lctx.container_lock_map().dom().contains(c)] pre_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == pre_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == pre_k.ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == pre_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == pre_k.ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(pre_lctx.container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == pre_k.ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == pre_k.ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == pre_lctx.container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == pre_k.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == pre_k.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == pre_k.cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before_steps = steps.view();
    proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); }
    krnl.mark_thread_kill(victim_ptr, target, Ghost(killer_info), Tracked(&mut *lctx));
    let ghost marked_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, target, KillStage::Thread { thrd_ptr: victim_ptr })), Tracked(&*lctx), Tracked(thread_perm));
    let ghost entered_k = *krnl;
    proof {
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        let before_u = kernel_k_to_kernel_u(pre_k);
        kill_step_pre_from_k(&pre_k, &pre_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope); kill_mark_thread_pre_from_k(&pre_k, target, victim_ptr);
        kernel_thread_locked_and_marked_implies_u_step(&pre_k, &marked_k, victim_ptr, cpu_id);
        kernel_thread_syscall_progress_changed_implies_u_step(&marked_k, &entered_k, thrd_ptr);
        kill_mark_thread_step_from_u(before_u, kernel_k_to_kernel_u(marked_k), kernel_k_to_kernel_u(entered_k), cpu_id, thrd_ptr, target, victim_ptr, scope);
        kill_trace_push(&*steps, before_steps, start, pre, before_u, kernel_k_to_kernel_u(entered_k), cpu_id, ctx);
    }
    let ghost marked_steps = steps.view();
    kill_finish_marked_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(killer_info), Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    proof {
        assert(kernel_steps_prefix_unchanged(marked_steps, marked_steps)) by { reveal(kernel_steps_prefix_unchanged); };
        steps_extended_implies_kill_container_thread_count_monotone(marked_steps, steps.view(), start, cpu_id);
    }
}

/// Kill the marked first thread `victim_ptr` of the target, release its caller, unlink it from the target, and reclaim it.
pub(crate) fn kill_finish_marked_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().contains(victim_ptr),
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().callee is None,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().ctn_depth == old(krnl).prc_mp.spec_index(target).view_rodata().view().ctn_depth,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().prc_depth == old(krnl).prc_mp.spec_index(target).view_rodata().view().depth,
        ({
            let state = old(krnl).thrd_mp.spec_index(victim_ptr).view().state;
            state is SCHEDULED || state.is_endpoint_waiting() || state is RUNNING || state is ZOMBIE
        }),
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 3
            + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    kill_victim_off_cpu_or_queue(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(killer_info), Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(&victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    kill_release_victim_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(&victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    kill_unlink_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(&victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    kill_reclaim_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
        Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
}

/// Force the remote cpu that runs the marked first thread `victim_ptr` of the target from running to idle and kill the thread, in
/// two recorded steps: the first write-locks and marks that cpu, the second sends the running-to-idle IPI, unmarks the cpu, and
/// leaves it idle and released.
#[inline(always)]
fn kill_running_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>,
    Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().contains(victim_ptr),
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().ctn_depth == old(krnl).prc_mp.spec_index(target).view_rodata().view().ctn_depth,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().prc_depth == old(krnl).prc_mp.spec_index(target).view_rodata().view().depth,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is RUNNING,
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 2,
        kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        ({
            &&& final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock()
            &&& final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init()
            &&& final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view()
            &&& final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata()
            &&& final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread()
            &&& final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control()
        }),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).thrd_mp.dom().contains(victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread {
            state: ThreadState::KILLED, pending_ret: final(krnl).thrd_mp.spec_index(victim_ptr).view().pending_ret, trap_frame: final(krnl).thrd_mp.spec_index(victim_ptr).view().trap_frame,
            blocking_edp_ptr: final(krnl).thrd_mp.spec_index(victim_ptr).view().blocking_edp_ptr,
            blocking_edp_idx: final(krnl).thrd_mp.spec_index(victim_ptr).view().blocking_edp_idx,
            sched_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().sched_linkedlist_node,
            edp_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_linkedlist_node, ..old(krnl).thrd_mp.spec_index(victim_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write)
                ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr);
        kill_step_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Thread { thrd_ptr: victim_ptr }, scope);
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, target); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
    }
    // The section that marks the remote cpu ends at the mark; the next one opens with the running-to-idle IPI and the unmark.
    let (remote_cpu_id, default_cr3, Tracked(cpu_lock_perm)) = kill_mark_running_victim_cpu(krnl, Tracked(&mut *lctx), victim_ptr, Tracked(victim_perm));
    let ghost marked_k = *krnl;
    proof {
        let victim = before.thrd_mp.spec_index(victim_ptr).view();
        kill_victim_pre_from_k(&before, &before_lctx, cpu_id, target, victim_ptr, victim.state, victim.owning_ctn, victim.blocking_edp_ptr);
        kernel_remote_cpu_wlocked_and_marked_implies_u_step(&before, &marked_k, remote_cpu_id, cpu_id);
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        kill_process_mark_running_victim_cpu_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(marked_k), cpu_id, victim_ptr, remote_cpu_id);
        kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(marked_k), cpu_id, ctx);
    }
    let ghost mid = *krnl;
    let ghost mid_lctx = *lctx;
    let ghost mid_steps = steps.view();
    proof {
        assert(kill_walk_state(mid, before_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms));
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
        assert(lctx.cpu_lock_map().dom() =~= set![cpu_id, remote_cpu_id]);
    }
    kill_running_victim_cpu_to_idle(krnl, Tracked(&mut *lctx), victim_ptr, remote_cpu_id, default_cr3, Tracked(victim_perm), Tracked(cpu_lock_perm));
    let ghost killed_k = *krnl;
    proof {
        let victim = mid.thrd_mp.spec_index(victim_ptr).view();
        kill_step_pre_from_k(&mid, &mid_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Thread { thrd_ptr: victim_ptr }, scope);
        kill_victim_pre_from_k(&mid, &mid_lctx, cpu_id, target, victim_ptr, victim.state, victim.owning_ctn, victim.blocking_edp_ptr);
        kill_running_victim_cpu_held_pre_from_k(&mid, cpu_id, remote_cpu_id);
        kernel_running_thread_cpu_to_idle_implies_u_step(&mid, &killed_k, victim_ptr, remote_cpu_id);
        assert(lctx.cpu_lock_map() =~= before_lctx.cpu_lock_map());
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        kill_process_kill_running_victim_step_from_u(kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(killed_k), cpu_id, victim_ptr, remote_cpu_id);
        kill_trace_push(&*steps, mid_steps, start, pre, kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(killed_k), cpu_id, ctx);
    }
}

/// Take the marked first thread `victim_ptr` of the target off the scheduler shard or endpoint queue it waits in, or
/// force the remote cpu it runs on from running to idle, and kill it; a zombie is killed in place.
pub(crate) fn kill_victim_off_cpu_or_queue(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(killer_info): Ghost<KillerInfo>, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().contains(victim_ptr),
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().ctn_depth == old(krnl).prc_mp.spec_index(target).view_rodata().view().ctn_depth,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().prc_depth == old(krnl).prc_mp.spec_index(target).view_rodata().view().depth,
        ({
            let state = old(krnl).thrd_mp.spec_index(victim_ptr).view().state;
            state is SCHEDULED || state.is_endpoint_waiting() || state is RUNNING || state is ZOMBIE
        }),
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 2,
        kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        ({
            &&& final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock()
            &&& final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init()
            &&& final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view()
            &&& final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata()
            &&& final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread()
            &&& final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control()
        }),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).thrd_mp.dom().contains(victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread {
            state: ThreadState::KILLED, pending_ret: final(krnl).thrd_mp.spec_index(victim_ptr).view().pending_ret, trap_frame: final(krnl).thrd_mp.spec_index(victim_ptr).view().trap_frame,
            blocking_edp_ptr: final(krnl).thrd_mp.spec_index(victim_ptr).view().blocking_edp_ptr,
            blocking_edp_idx: final(krnl).thrd_mp.spec_index(victim_ptr).view().blocking_edp_idx,
            sched_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().sched_linkedlist_node,
            edp_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_linkedlist_node, ..old(krnl).thrd_mp.spec_index(victim_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr); }
    let (scheduled, running, zombie) = match krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_perm)).state {
        ThreadState::SCHEDULED { .. } => (true, false, false),
        ThreadState::RUNNING { .. } => (false, true, false),
        ThreadState::ZOMBIE => (false, false, true),
        _ => (false, false, false),
    };
    proof { kill_step_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Thread { thrd_ptr: victim_ptr }, scope); }
    if scheduled {
        kill_dequeue_scheduled_victim(krnl, Tracked(&mut *lctx), victim_ptr, Tracked(victim_perm));
        let ghost killed_k = *krnl;
        proof {
            let victim = before.thrd_mp.spec_index(victim_ptr).view();
            let ctn_ptr = victim.owning_ctn;
            kill_victim_pre_from_k(&before, &before_lctx, cpu_id, target, victim_ptr, victim.state, victim.owning_ctn, victim.blocking_edp_ptr);
            let shard = victim.state->SCHEDULED_cpu_id;
            kernel_scheduled_thread_killed_implies_u_step(&before, &killed_k, victim_ptr, ctn_ptr, before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr, shard);
            assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kill_process_kill_scheduled_victim_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(killed_k), cpu_id, victim_ptr, ctn_ptr, shard);
            kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(killed_k), cpu_id, ctx);
        }
    } else if running {
        kill_running_victim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
            Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    } else if zombie {
        kill_zombie_victim(krnl, Tracked(&mut *lctx), victim_ptr, Tracked(victim_perm));
        let ghost killed_k = *krnl;
        proof {
            let victim = before.thrd_mp.spec_index(victim_ptr).view();
            kill_victim_pre_from_k(&before, &before_lctx, cpu_id, target, victim_ptr, victim.state, victim.owning_ctn, victim.blocking_edp_ptr);
            kernel_zombie_thread_killed_implies_u_step(&before, &killed_k, victim_ptr);
            assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kill_process_kill_zombie_victim_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(killed_k), cpu_id, victim_ptr);
            kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(killed_k), cpu_id, ctx);
        }
    } else {
        kill_dequeue_endpoint_victim(krnl, Tracked(&mut *lctx), victim_ptr, Tracked(victim_perm));
        let ghost killed_k = *krnl;
        proof {
            let victim = before.thrd_mp.spec_index(victim_ptr).view();
            let edp_ptr = victim.blocking_edp_ptr->Some_0;
            kill_victim_pre_from_k(&before, &before_lctx, cpu_id, target, victim_ptr, victim.state, victim.owning_ctn, victim.blocking_edp_ptr);
            kernel_endpoint_waiter_killed_implies_u_step(&before, &killed_k, victim_ptr, edp_ptr);
            assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            kill_process_kill_waiting_victim_step_from_u(kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(killed_k), cpu_id, victim_ptr, edp_ptr);
            kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(before), kernel_k_to_kernel_u(killed_k), cpu_id, ctx);
        }
    }
}

/// Release the caller of the killed first thread `victim_ptr`, still linked to the target: wake a caller waiting for the reply, or
/// take over the dangling thread of a killed caller and reclaim it with the dangling threads it serves.
pub(crate) fn kill_release_victim_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is KILLED,
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock()
            &&& final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init()
            &&& final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view()
            &&& final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata()
            &&& final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread()
            &&& final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control()
        }),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).thrd_mp.dom().contains(victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread { caller: None, call_depth: final(krnl).thrd_mp.spec_index(victim_ptr).view().call_depth, ..old(krnl).thrd_mp.spec_index(victim_ptr).view() }),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof {
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    }
    proof { process_objects_wf_at(krnl.prc_mp, target); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); }
    let killer_prc_ptr = if krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn == krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn {
        Some(prc_ptr)
    } else { None };
    let tracked killer_process_perm = if killer_prc_ptr.is_some() { Some(process_perm) } else { None };
    release_killed_thread_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, victim_ptr, Tracked(victim_perm), killer_prc_ptr, Tracked(killer_process_perm));
    proof {
        let victim_container = before.thrd_mp.spec_index(victim_ptr).view().owning_ctn;
        process_thread_wf_thread_at(before.prc_mp, before.thrd_mp, thrd_ptr);
        kill_step_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Thread { thrd_ptr: victim_ptr }, scope); kill_refund_pre_from_k(&before, target, victim_container);
        kill_trace_from_killed_thread_reclaim(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(before), cpu_id, ctx, prc_ptr, target, victim_container, KillStage::Thread { thrd_ptr: victim_ptr }, scope,
            before_lctx.process_lock_map().dom(), before_lctx.container_lock_map().dom());
    }
}

/// Unlink the killed first thread `victim_ptr` from the target, which absorbs its quota, and walk the target again.
pub(crate) fn kill_unlink_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Thread { thrd_ptr: victim_ptr }, *cpu_perm, *process_perm,
            *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().contains(victim_ptr),
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().caller is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
        kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        final(krnl).thrd_mp.dom().contains(victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread {
            quota_4k: 0, quota_2m: 0, quota_1g: 0, prc_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node, ..old(krnl).thrd_mp.spec_index(victim_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.is_init(),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost before = *krnl;
    let ghost before_lctx = *lctx;
    let ghost before_steps = steps.view();
    let tracked target_perm = chain_perms.tracked_borrow(target);
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(krnl.prc_mp.spec_index(target).view().state.view() is Killing) by { process_objects_wf_at(krnl.prc_mp, target); };
    }
    kill_leave_process(krnl, Tracked(&mut *lctx), target, victim_ptr, Tracked(target_perm), Tracked(victim_perm));
    let ghost left_k = *krnl;
    proof {
        thread_objects_wf_implies_map_perms_wf(before.thrd_mp); before.thrd_mp.typed_lock_map_aligned_write_at(before_lctx.thread_lock_map(), before_lctx.thread_id(), victim_ptr);
        assert(lctx.thread_lock_map() =~= before_lctx.thread_lock_map());
        reveal(kill_leave_process_eof_transition_framing);
        assert(krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() < before.prc_mp.spec_index(target).view().owned_thrds.view().len()) by {
            before.prc_mp.spec_index(target).view().owned_thrds.view().index_of_first_ensures(victim_ptr);
        };
    }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(kill_scope_progress(scope, target, KillStage::Walk)), Tracked(&*lctx), Tracked(thread_perm));
    let ghost entered_k = *krnl;
    proof {
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        let before_u = kernel_k_to_kernel_u(before);
        let victim = before.thrd_mp.spec_index(victim_ptr).view();
        kill_step_pre_from_k(&before, &before_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Thread { thrd_ptr: victim_ptr }, scope);
        kill_victim_pre_from_k(&before, &before_lctx, cpu_id, target, victim_ptr, victim.state, victim.owning_ctn, victim.blocking_edp_ptr);
        kernel_thread_left_process_implies_u_step(&before, &left_k, target, victim_ptr);
        kernel_thread_syscall_progress_changed_implies_u_step(&left_k, &entered_k, thrd_ptr);
        kill_unlink_step_from_u(before_u, kernel_k_to_kernel_u(left_k), kernel_k_to_kernel_u(entered_k), cpu_id, thrd_ptr, target, victim_ptr, scope);
        kill_trace_push(&*steps, before_steps, start, pre, before_u, kernel_k_to_kernel_u(entered_k), cpu_id, ctx);
    }
}

/// Reclaim the killed first thread `victim_ptr`, unlinked from the target, and the dangling threads it serves.
pub(crate) fn kill_reclaim_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), *old(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, Some(victim_ptr), KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().owning_ctn == old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        ({
            let victim = old(krnl).thrd_mp.spec_index(victim_ptr).view();
            &&& victim.state is KILLED
            &&& victim.callee is None
            &&& victim.prc_linkedlist_node.is_init()
            &&& victim.temp_alloc_empty()
            &&& victim.reserved_pcid.view() is None
            &&& victim.free_quota_pending_empty()
            &&& victim.quota_4k == 0
            &&& victim.quota_2m == 0
            &&& victim.quota_1g == 0
        }),
    ensures
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)]
            old(lctx).process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.dom().contains(p)
                && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            + kill_container_reclaim_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_process_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_process_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id)
            == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_process_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id)
            <= kill_process_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        ({
            &&& final(krnl).prc_mp.spec_index(target).view_lock() == old(krnl).prc_mp.spec_index(target).view_lock()
            &&& final(krnl).prc_mp.spec_index(target).is_init() == old(krnl).prc_mp.spec_index(target).is_init()
            &&& final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view()
            &&& final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata()
            &&& final(krnl).prc_mp.spec_index(target).locking_thread() == old(krnl).prc_mp.spec_index(target).locking_thread()
            &&& final(krnl).prc_mp.spec_index(target).control() == old(krnl).prc_mp.spec_index(target).control()
        }),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view().uppertree_seq == old(krnl).ctn_mp.spec_index(c).view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> final(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view() == old(krnl).ctn_mp.spec_index(c).view().root_prc_removed.view()
            &&& final(krnl).ctn_mp.spec_index(c).view().children == old(krnl).ctn_mp.spec_index(c).view().children
        },
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost reclaim_k = *krnl;
    let ghost reclaim_lctx = *lctx;
    let ghost reclaim_before = steps.view();
    proof {
        assert(kernel_steps_prefix_unchanged(reclaim_before, reclaim_before)) by { reveal(kernel_steps_prefix_unchanged); };
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    }
    proof { process_objects_wf_at(krnl.prc_mp, target); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); }
    let killer_prc_ptr = if krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn == krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn {
        Some(prc_ptr)
    } else { None };
    let tracked killer_process_perm = if killer_prc_ptr.is_some() { Some(process_perm) } else { None };
    reclaim_killed_thread_chain(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, victim_ptr, Tracked(victim_perm), killer_prc_ptr, Tracked(killer_process_perm));
    proof {
        let victim_container = reclaim_k.thrd_mp.spec_index(victim_ptr).view().owning_ctn;
        process_thread_wf_thread_at(reclaim_k.prc_mp, reclaim_k.thrd_mp, thrd_ptr);
        kill_step_pre_from_k(&reclaim_k, &reclaim_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope); kill_refund_pre_from_k(&reclaim_k, target, victim_container);
        kill_trace_from_killed_thread_reclaim(&*steps, reclaim_before, start, pre, kernel_k_to_kernel_u(reclaim_k), cpu_id, ctx, prc_ptr, target, victim_container, KillStage::Walk, scope,
            reclaim_lctx.process_lock_map().dom(), reclaim_lctx.container_lock_map().dom());
    }
}

/// A walk step that keeps the children of every held process keeps the remaining walk of `chain`.
pub proof fn kill_chain_children_unchanged_implies_walk_remaining_unchanged(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, scope: KillScope, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, chain: Seq<RwLockProcessPtr>, stage: KillStage,
    cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, chain_perms: Map<RwLockProcessPtr, LockPerm>, after: ProcessLockedMap,
)
    requires
        kill_chain_state(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms),
        forall|p: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(p)]
            lctx.process_lock_map().dom().contains(p) ==> after.dom().contains(p) && after.spec_index(p).view().children == k.prc_mp.spec_index(p).view().children,
    ensures
        kill_process_walk_remaining(after, chain, true) == kill_process_walk_remaining(k.prc_mp, chain, true),
{
    reveal(kill_process_walk_remaining);
    vstd::assert_seqs_equal!(kill_process_walk_digits(after, chain), kill_process_walk_digits(k.prc_mp, chain));
}

/// Descending into `next` while the children of every held process stay unchanged lowers the remaining walk.
pub proof fn kill_chain_children_unchanged_implies_walk_remaining_push_smaller(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, scope: KillScope, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, chain: Seq<RwLockProcessPtr>, stage: KillStage,
    cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, chain_perms: Map<RwLockProcessPtr, LockPerm>, after: ProcessLockedMap, next: RwLockProcessPtr,
)
    requires
        kill_chain_state(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms),
        k.inv(),
        forall|p: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(p)]
            lctx.process_lock_map().dom().contains(p) ==> after.dom().contains(p) && after.spec_index(p).view().children == k.prc_mp.spec_index(p).view().children,
    ensures
        kill_process_walk_remaining(after, chain.push(next), true) < kill_process_walk_remaining(k.prc_mp, chain, true),
{
    reveal(kill_process_walk_remaining);
    assert(chain.len() <= NUM_PAGES) by { kill_chain_state_implies_chain_len_le_num_pages(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms); };
    seq_first_difference_smaller_implies_seq_to_nat_smaller(kill_process_walk_digits(k.prc_mp, chain), kill_process_walk_digits(after, chain.push(next)),
        NUM_PAGES as nat + 1, NUM_PAGES as nat + 2, chain.len());
}

/// Retiring the target `target` from the children of its parent `parent`, while the children of every other held process stay unchanged, lowers the remaining walk; the walk stops once the chain is empty.
pub proof fn kill_chain_parent_child_removed_implies_walk_remaining_pop_smaller(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, scope: KillScope, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, chain: Seq<RwLockProcessPtr>, stage: KillStage,
    cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, chain_perms: Map<RwLockProcessPtr, LockPerm>, after: ProcessLockedMap, parent: RwLockProcessPtr,
    target: RwLockProcessPtr,
)
    requires
        kill_chain_state(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        chain.len() > 1 ==> parent == chain[chain.len() - 2],
        k.inv(),
        after.spec_index(parent).view().children.view() == k.prc_mp.spec_index(parent).view().children.view().remove_value(target),
        forall|p: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(p)]
            lctx.process_lock_map().dom().contains(p) && p != parent && p != target ==> after.dom().contains(p)
                && after.spec_index(p).view().children == k.prc_mp.spec_index(p).view().children,
    ensures
        kill_process_walk_remaining(after, chain.drop_last(), chain.len() > 1) < kill_process_walk_remaining(k.prc_mp, chain, true),
{
    reveal(kill_process_walk_remaining);
    if chain.len() > 1 {
        let parent_children = k.prc_mp.spec_index(parent).view().children.view();
        let ctn = k.prc_mp.spec_index(target).view_rodata().view().owning_ctn;
        assert(parent_children.len() <= NUM_PAGES && parent_children.remove_value(target).len() + 1 == parent_children.len()) by {
            let root = k.ctn_mp.spec_index(ctn).view().root_prc;
            let tree = k.ctn_mp.spec_index(ctn).view_ghost().owned_prcs.view();
            process_objects_wf_at(k.prc_mp, parent); k.prc_mp.spec_index(parent).view().children.wf_implies_view_len_eq_len();
            container_process_wf_process_at(k.ctn_mp, k.prc_mp, target); container_process_wf_container_at(k.ctn_mp, k.prc_mp, ctn, target); container_process_tree_wf_at(k.ctn_mp, k.prc_mp, ctn);
            process_children_parent_wf_parent_at(root, tree, k.prc_mp, target); process_children_parent_wf_implies_children_in_tree(root, tree, k.prc_mp, parent);
            distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages(&k, parent_children);
            parent_children.index_of_first_ensures(target);
        };
        assert(chain.len() <= NUM_PAGES) by { kill_chain_state_implies_chain_len_le_num_pages(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms); };
        seq_first_difference_smaller_implies_seq_to_nat_smaller(kill_process_walk_digits(k.prc_mp, chain), kill_process_walk_digits(after, chain.drop_last()),
            NUM_PAGES as nat + 1, NUM_PAGES as nat + 2, (chain.len() - 2) as nat);
    }
}

/// The processes of a kill chain sit at distinct depths, so a well-formed kernel holds at most `NUM_PAGES` of them.
pub proof fn kill_chain_state_implies_chain_len_le_num_pages(
    k: KernelK, lctx: LocalContext, cpu_id: CpuId, scope: KillScope, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, chain: Seq<RwLockProcessPtr>, stage: KillStage,
    cpu_perm: LockPerm, process_perm: LockPerm, thread_perm: LockPerm, chain_perms: Map<RwLockProcessPtr, LockPerm>,
)
    requires
        k.inv(),
        kill_chain_state(k, lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, stage, cpu_perm, process_perm, thread_perm, chain_perms),
    ensures
        chain.len() <= NUM_PAGES,
{ distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages(&k, chain); }
} // verus!
