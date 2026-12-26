use vstd::prelude::*;
use crate::*;
use super::syscall_kill_process_spec::*;
use super::syscall_kill_process_trace::*;
use super::syscall_kill_process_walk_spec::*;
use super::syscall_kill_process_victim::kill_leave_process;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_spec::kill_leave_process_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_cut_eof::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_container::syscall_kill_container_spec::kill_container_thread_count;

verus! {
/// Drop every descriptor of the target's first thread `victim_ptr`, waiting for a reply and write-held by the killer outside its walk
/// context `entry_lctx`, one recorded step per descriptor holding an endpoint; the first of them also records the victim's lock.
pub(crate) fn kill_drop_waiting_victim_descriptors(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(entry_lctx): Ghost<LocalContext>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(old(steps).snapshot_k(), entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        entry_lctx.cpu_id() == old(lctx).cpu_id(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, MAX_NUM_ENDPOINT_DESCRIPTORS as nat),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        kill_walk_state(*final(krnl), entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: final(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr),
        final(krnl).thrd_mp.dom().contains(victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(victim_ptr).view() }),
        forall|j: int| #![trigger final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view(),
        *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, ..final(steps).snapshot_k() }),
        final(krnl).thrd_mp.unchanged_except(&final(steps).snapshot_k().thrd_mp, victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == final(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == final(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !final(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || final(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)]
            entry_lctx.process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    proof { process_objects_wf_at(krnl.prc_mp, target); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); }
    let killer_prc_ptr = if krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn == krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn {
        Some(prc_ptr)
    } else { None };
    let tracked killer_process_perm = if killer_prc_ptr.is_some() { Some(process_perm) } else { None };
    let ghost mut fresh = true;
    let mut index: EndpointIdx = 0;
    proof { kill_steps_added_outside_tables_refl(steps.view(), start, cpu_id); }
    while index < MAX_NUM_ENDPOINT_DESCRIPTORS
        invariant
            kill_steps_added_outside_tables(old(steps).view(), steps.view(), start, cpu_id, index as nat),
            old(krnl).inv(),
            typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
            *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
            old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
            old(krnl).thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
            old(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
            !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked(),
            index <= MAX_NUM_ENDPOINT_DESCRIPTORS,
            old(krnl).thrd_mp.dom().contains(victim_ptr),
            old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
            !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
            old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
            0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
            old(krnl).prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.lock_phase() is Acquire,
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.thread_id() == old(lctx).thread_id(),
            entry_lctx.cpu_id() == old(lctx).cpu_id(),
            entry_lctx.thread_id() == old(lctx).thread_id(),
            0 <= start <= steps.view().len(),
            kill_partial_trace(steps.view().subrange(start, steps.view().len() as int), pre, cpu_id, ctx),
            old(steps).view().len() <= steps.view().len(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            fresh ==> *steps == *old(steps) && *krnl == *old(krnl) && *lctx == *old(lctx),
            !fresh ==> steps.snapshot_k() == *krnl,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
            kill_walk_state(*krnl, entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
            typed_lock_maps_inserted(&entry_lctx, lctx, KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: krnl.thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
            krnl.thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr),
            0 < chain.len(),
            target == chain[chain.len() - 1],
            krnl.prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view(),
            krnl.thrd_mp.dom().contains(victim_ptr),
            krnl.thrd_mp.spec_index(victim_ptr).view() == (Thread { edp_descriptors: krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(victim_ptr).view() }),
            forall|j: int| #![trigger krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
                0 <= j < index ==> krnl.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
            krnl.thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(victim_ptr).being_killed() == old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
            typed_lock_map_contains_mode(lctx.thread_lock_map(), victim_ptr, TypedLockMode::Write),
            victim_perm.state() is WriteLock,
            victim_perm.thread_id() == lctx.thread_id(),
            victim_perm.token() == krnl.thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
            killer_prc_ptr == (if krnl.prc_mp.spec_index(target).view_rodata().view().owning_ctn == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn { Some(prc_ptr) } else { None }),
            (killer_prc_ptr is Some) == (killer_process_perm is Some),
            killer_prc_ptr matches Some(p) ==> killer_process_perm->Some_0 == *process_perm,
            scope is Subtree ==> killer_prc_ptr == Some(prc_ptr),
            scope is Container ==> killer_prc_ptr is None,
            krnl.prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: krnl.prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() }),
            krnl.prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k,
            krnl.prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
            krnl.prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
            krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
            krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
            krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
            forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)]
                entry_lctx.process_lock_map().dom().contains(p) ==> krnl.prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
            forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
                &&& krnl.ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
                &&& krnl.ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& krnl.ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
                &&& krnl.ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            },
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        decreases MAX_NUM_ENDPOINT_DESCRIPTORS - index,
    {
        let ghost iter_steps = steps.view();
        proof { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr); }
        let descriptor = *krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_perm)).edp_descriptors.get(index);
        if let Some(edp_ptr) = descriptor {
            proof { krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr); }
            kill_drop_waiting_victim_descriptor(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms),
                Tracked(cpu_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(entry_lctx), index, edp_ptr,
                killer_prc_ptr, Tracked(killer_process_perm));
            proof {
                kill_steps_added_outside_tables_trans(old(steps).view(), iter_steps, steps.view(), start, cpu_id, index as nat, 1, (index + 1) as nat);
                fresh = false;
            }
        }
        proof {
            if steps.view() == iter_steps {
                kill_steps_added_outside_tables_refl(iter_steps, start, cpu_id);
                kill_steps_added_outside_tables_trans(old(steps).view(), iter_steps, iter_steps, start, cpu_id, index as nat, 0, (index + 1) as nat);
            }
        }
        index = index + 1;
    }
    proof { krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr); }
}

/// Drop descriptor `index` of the target's first thread `victim_ptr`, which holds endpoint `edp_ptr`, waiting for a reply and write-held by the
/// killer outside its walk context `entry_lctx`, in one recorded step; `killer_prc_ptr` is the killer's process if it shares the target's container.
fn kill_drop_waiting_victim_descriptor(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<&LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(entry_lctx): Ghost<LocalContext>, index: EndpointIdx, edp_ptr: RwLockEndpointPtr, killer_prc_ptr: Option<RwLockProcessPtr>,
    Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        entry_lctx.cpu_id() == old(lctx).cpu_id(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        kill_walk_state(*old(krnl), entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        typed_lock_maps_inserted(&entry_lctx, old(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < index ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        killer_prc_ptr == (if old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn { Some(prc_ptr) } else { None }),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        killer_prc_ptr matches Some(p) ==> killer_process_perm->Some_0 == *process_perm,
        scope is Subtree ==> killer_prc_ptr == Some(prc_ptr),
        scope is Container ==> killer_prc_ptr is None,
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, 1),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kill_walk_state(*final(krnl), entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        typed_lock_maps_inserted(&entry_lctx, final(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: final(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr),
        final(krnl).prc_mp.spec_index(target).view() == old(krnl).prc_mp.spec_index(target).view(),
        final(krnl).prc_mp.spec_index(target).view_rodata() == old(krnl).prc_mp.spec_index(target).view_rodata(),
        final(krnl).thrd_mp.dom().contains(victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(victim_ptr).view() }),
        final(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view().update(index as int, None),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(prc_ptr).view() }),
        final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k,
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)]
            entry_lctx.process_lock_map().dom().contains(p) ==> final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost snap = steps.snapshot_k();
    let ghost drop_pre = *krnl;
    let ghost drop_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof {
        assert(krnl.edp_mp.dom().contains(edp_ptr)) by { thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, victim_ptr, index); };
        assert(lctx.thread_lock_map().dom() =~= entry_lctx.thread_lock_map().dom().insert(victim_ptr));
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        krnl.ctn_mp.typed_lock_map_aligned_held_in_dom(lctx.container_lock_map(), lctx.thread_id());
    }
    let released = drop_endpoint_descriptor(krnl, Tracked(&mut *lctx), cpu_id, victim_ptr, edp_ptr, index, Tracked(victim_perm), killer_prc_ptr, Tracked(killer_process_perm));
    proof {
        drop_pre.thrd_mp.typed_lock_map_aligned_write_at(drop_lctx.thread_lock_map(), drop_lctx.thread_id(), victim_ptr);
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
            kernel_killed_thread_last_descriptor_released_implies_u_step(&drop_pre, &*krnl, cpu_id, victim_ptr, edp_ptr, index, killer_prc_ptr);
        } else {
            kernel_killed_thread_descriptor_dropped_implies_u_step(&drop_pre, &*krnl, cpu_id, victim_ptr, edp_ptr, index);
        }
        kernel_thread_write_locked_implies_u_held(&snap, &drop_pre, cpu_id, victim_ptr);
        kill_step_pre_from_k(&drop_pre, &drop_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope);
        kill_waiting_victim_descriptor_pre_from_k(&snap, &*krnl, cpu_id, target, victim_ptr, index);
        let after_drop = *krnl;
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        kill_trace_push_waiting_victim_descriptor_dropped(&*steps, before_steps, start, pre, ctx, kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(drop_pre),
            kernel_k_to_kernel_u(after_drop), cpu_id, target, victim_ptr);
    }
}

/// Cut the target's first thread `victim_ptr`, waiting for a reply, write-held by the killer outside its walk context `entry_lctx` and
/// holding no descriptor, in one recorded step (a dead caller whose page's cache is drained first adds the step of its lock): without a
/// caller it leaves the target as a dangling thread; a live caller is woken; a dead caller is freed.
pub(crate) fn kill_cut_waiting_victim(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(entry_lctx): Ghost<LocalContext>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(&*old(krnl), &*old(lctx)),
        old(lctx).lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        entry_lctx.cpu_id() == old(lctx).cpu_id(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        typed_lock_maps_inserted(&entry_lctx, &*old(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, 2),
        kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
            <= kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)] entry_lctx.process_lock_map().dom().contains(p)
            ==> final(krnl).prc_mp.dom().contains(p) && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == entry_lctx.process_lock_map(),
        final(lctx).container_lock_map() == entry_lctx.container_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == entry_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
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
        forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
    }
    let caller = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&victim_perm)).caller;
    if caller.is_none() {
        kill_cut_victim_without_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(entry_lctx));
        return;
    }
    let caller_ptr = caller.unwrap();
    let ghost cut_k = *krnl;
    let ghost cut_lctx = *lctx;
    proof {
        assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        thread_caller_callee_wf_at(krnl.thrd_mp, victim_ptr); thread_objects_wf_at(krnl.thrd_mp, caller_ptr);
        assert(lctx.thread_lock_map().dom() =~= entry_lctx.thread_lock_map().dom().insert(victim_ptr));
    }
    let Tracked(caller_perm) = krnl.wlock_kill_victim_caller(victim_ptr, caller_ptr, Tracked(&mut *lctx)).unwrap();
    let live = match krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_perm)).state {
        ThreadState::WAITING_REPLY { .. } => true,
        _ => false,
    };
    if live {
        kill_cut_victim_live_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(entry_lctx),
            caller_ptr, Tracked(caller_perm), Ghost(cut_k), Ghost(cut_lctx));
    } else {
        kill_cut_victim_dead_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, Ghost(chain), Tracked(chain_perms), Tracked(cpu_perm),
            Tracked(process_perm), Tracked(thread_perm), Tracked(victim_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx), Ghost(entry_lctx),
            caller_ptr, Tracked(caller_perm), Ghost(cut_k), Ghost(cut_lctx));
    }
}

/// The cut of a waiting victim without a caller: it leaves the target as an unlocked dangling thread.
fn kill_cut_victim_without_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(entry_lctx): Ghost<LocalContext>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(&*old(krnl), &*old(lctx)),
        old(lctx).lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*old(krnl), entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        entry_lctx.cpu_id() == old(lctx).cpu_id(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        typed_lock_maps_inserted(&entry_lctx, &*old(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().caller is None,
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, 2),
        kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
            <= kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)] entry_lctx.process_lock_map().dom().contains(p)
            ==> final(krnl).prc_mp.dom().contains(p) && final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == entry_lctx.process_lock_map(),
        final(lctx).container_lock_map() == entry_lctx.container_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == entry_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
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
        forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == old(krnl).ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost snap = steps.snapshot_k();
    let ghost held = *krnl;
    let ghost held_lctx = *lctx;
    let ghost before_steps = steps.view();
    let tracked target_perm = chain_perms.tracked_borrow(target);
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target);
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
    }
    kill_leave_process(krnl, Tracked(&mut *lctx), target, victim_ptr, Tracked(target_perm), Tracked(&victim_perm));
    proof { reveal(kill_leave_process_eof_transition_framing); }
    krnl.wunlock_thread(victim_ptr, Tracked(&mut *lctx), Tracked(victim_perm));
    let ghost dangling_k = *krnl;
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &dangling_k)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &held)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        kernel_waiting_thread_left_process_implies_u_step(&snap, &dangling_k, target, victim_ptr);
        kill_step_pre_from_k(&held, &held_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope);
        kernel_threads_write_locked_implies_u_held(&snap, &held, cpu_id, victim_ptr, victim_ptr);
        kill_held_threads_step_pre_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(held), cpu_id, victim_ptr, victim_ptr);
        kill_dangling_pre_from_k(&snap, cpu_id, target, victim_ptr);
        kill_dangling_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(dangling_k), cpu_id, target, victim_ptr);
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(dangling_k), cpu_id, ctx);
        kill_steps_added_outside_tables_refl(steps.view(), start, cpu_id);
        kill_steps_added_outside_tables_trans(before_steps, steps.view(), steps.view(), start, cpu_id, 1, 0, 2);
        assert(lctx.thread_lock_map() =~= entry_lctx.thread_lock_map());
        assert(krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() < held.prc_mp.spec_index(target).view().owned_thrds.view().len()) by {
            held.prc_mp.spec_index(target).view().owned_thrds.view().index_of_first_ensures(victim_ptr);
        };
    }
}

/// The cut of a waiting victim from its live caller, write-held by the killer since `cut_k`: the caller is woken and the victim leaves
/// the target as an unlocked dangling thread.
fn kill_cut_victim_live_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(entry_lctx): Ghost<LocalContext>,
    caller_ptr: RwLockThreadPtr, Tracked(caller_perm): Tracked<LockPerm>, Ghost(cut_k): Ghost<KernelK>, Ghost(cut_lctx): Ghost<LocalContext>,
)
    requires
        cut_k.inv(),
        typed_lock_maps_aligned(&cut_k, &cut_lctx),
        cut_lctx.lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(cut_k, entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        entry_lctx.cpu_id() == cut_lctx.cpu_id(),
        entry_lctx.thread_id() == cut_lctx.thread_id(),
        typed_lock_maps_inserted(&entry_lctx, &cut_lctx, KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: cut_k.thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        cut_k == (KernelK { thrd_mp: cut_k.thrd_mp, ..old(steps).snapshot_k() }),
        cut_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
        cut_k.thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        cut_k.thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &cut_k),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, cut_k.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &cut_k),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        cut_k.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < cut_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        cut_k.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        cut_k.thrd_mp.dom().contains(victim_ptr),
        cut_k.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !cut_k.thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|j: int| #![trigger cut_k.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> cut_k.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        cut_k.thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        cut_k.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        cut_k.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        cut_k.thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !cut_k.thrd_mp.spec_index(victim_ptr).view().exited.view(),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == cut_lctx.thread_id(),
        victim_perm.token() == cut_k.thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).cpu_id() == cut_lctx.cpu_id(),
        old(lctx).thread_id() == cut_lctx.thread_id(),
        typed_lock_maps_inserted(&cut_lctx, old(lctx), KernelObjId::Thread(caller_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write }),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..cut_k }),
        old(krnl).thrd_mp.unchanged_except(&cut_k.thrd_mp, caller_ptr),
        caller_ptr != victim_ptr,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&cut_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(cut_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&cut_k, old(krnl)),
        cut_k.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        cut_k.thrd_mp.dom().contains(caller_ptr),
        !cut_k.thrd_mp.spec_index(caller_ptr).locked(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view() == cut_k.thrd_mp.spec_index(caller_ptr).view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == cut_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        !cut_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        cut_k.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        caller_perm.state() is WriteLock,
        caller_perm.thread_id() == old(lctx).thread_id(),
        caller_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, 2),
        kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
            <= kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)] entry_lctx.process_lock_map().dom().contains(p)
            ==> final(krnl).prc_mp.dom().contains(p) && final(krnl).prc_mp.spec_index(p).view().children == cut_k.prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == entry_lctx.process_lock_map(),
        final(lctx).container_lock_map() == entry_lctx.container_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == entry_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == cut_k.prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == cut_k.prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..cut_k.prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= cut_k.prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == cut_k.prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == cut_k.prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == cut_k.prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < cut_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == cut_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == cut_k.ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == cut_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view() == cut_k.ctn_mp.spec_index(c).view()
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == cut_k.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == cut_k.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == cut_k.cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost snap = steps.snapshot_k();
    let ghost before_steps = steps.view();
    let tracked target_perm = chain_perms.tracked_borrow(target);
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target);
        thread_objects_wf_implies_map_perms_wf(cut_k.thrd_mp); cut_k.thrd_mp.typed_lock_map_aligned_write_at(cut_lctx.thread_lock_map(), cut_lctx.thread_id(), victim_ptr);
        assert(lctx.thread_lock_map().dom() =~= entry_lctx.thread_lock_map().dom().insert(victim_ptr).insert(caller_ptr));
    }
    kill_cut_victim_caller(krnl, Tracked(&mut *lctx), cpu_id, target, victim_ptr, caller_ptr, Tracked(target_perm), Tracked(victim_perm), Tracked(caller_perm));
    let ghost dangling_k = *krnl;
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &cut_k)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        kill_step_pre_from_k(&cut_k, &cut_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope);
        kernel_threads_write_locked_implies_u_held(&snap, &cut_k, cpu_id, victim_ptr, victim_ptr);
        kill_held_threads_step_pre_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(cut_k), cpu_id, victim_ptr, victim_ptr);
        kill_dangling_caller_pre_from_k(&snap, cpu_id, target, victim_ptr, caller_ptr, snap.thrd_mp.spec_index(caller_ptr).view().state);
        kernel_thread_left_process_caller_woken_implies_u_step(&snap, &dangling_k, cpu_id, target, victim_ptr, caller_ptr);
        kill_dangling_caller_woken_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(dangling_k), cpu_id, target, victim_ptr, caller_ptr);
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(dangling_k), cpu_id, ctx);
        kill_steps_added_outside_tables_refl(steps.view(), start, cpu_id);
        kill_steps_added_outside_tables_trans(before_steps, steps.view(), steps.view(), start, cpu_id, 1, 0, 2);
        assert(lctx.thread_lock_map() =~= entry_lctx.thread_lock_map());
        assert(krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() < cut_k.prc_mp.spec_index(target).view().owned_thrds.view().len()) by {
            cut_k.prc_mp.spec_index(target).view().owned_thrds.view().index_of_first_ensures(victim_ptr);
        };
    }
}

/// The cut of a waiting victim from its dead caller, write-held by the killer since `cut_k`: the killer locks the caller's page, cache,
/// and quota (a drain of a full cache records the step of the two thread locks), then the caller is freed and the victim leaves the
/// target as an unlocked dangling thread.
fn kill_cut_victim_dead_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Ghost(chain): Ghost<Seq<RwLockProcessPtr>>,
    Tracked(chain_perms): Tracked<&Map<RwLockProcessPtr, LockPerm>>, Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(scope): Ghost<KillScope>,
    Ghost(ctx): Ghost<KillCall>, Ghost(entry_lctx): Ghost<LocalContext>,
    caller_ptr: RwLockThreadPtr, Tracked(caller_perm): Tracked<LockPerm>, Ghost(cut_k): Ghost<KernelK>, Ghost(cut_lctx): Ghost<LocalContext>,
)
    requires
        cut_k.inv(),
        typed_lock_maps_aligned(&cut_k, &cut_lctx),
        cut_lctx.lock_phase() is Acquire,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(cut_k, entry_lctx, cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        entry_lctx.cpu_id() == cut_lctx.cpu_id(),
        entry_lctx.thread_id() == cut_lctx.thread_id(),
        typed_lock_maps_inserted(&entry_lctx, &cut_lctx, KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: cut_k.thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        cut_k == (KernelK { thrd_mp: cut_k.thrd_mp, ..old(steps).snapshot_k() }),
        cut_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, victim_ptr),
        cut_k.thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        cut_k.thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &cut_k),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, cut_k.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &cut_k),
        0 < chain.len(),
        target == chain[chain.len() - 1],
        cut_k.prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < cut_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        cut_k.prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        cut_k.thrd_mp.dom().contains(victim_ptr),
        cut_k.thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        !cut_k.thrd_mp.spec_index(victim_ptr).being_killed(),
        forall|j: int| #![trigger cut_k.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> cut_k.thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        cut_k.thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        cut_k.thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        cut_k.thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        cut_k.thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !cut_k.thrd_mp.spec_index(victim_ptr).view().exited.view(),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == cut_lctx.thread_id(),
        victim_perm.token() == cut_k.thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).cpu_id() == cut_lctx.cpu_id(),
        old(lctx).thread_id() == cut_lctx.thread_id(),
        typed_lock_maps_inserted(&cut_lctx, old(lctx), KernelObjId::Thread(caller_ptr), TypedHeldLock { lock_id: old(krnl).thrd_mp.lock_id_by_key(caller_ptr), mode: TypedLockMode::Write }),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..cut_k }),
        old(krnl).thrd_mp.unchanged_except(&cut_k.thrd_mp, caller_ptr),
        caller_ptr != victim_ptr,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&cut_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(cut_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&cut_k, old(krnl)),
        cut_k.thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        cut_k.thrd_mp.dom().contains(caller_ptr),
        !cut_k.thrd_mp.spec_index(caller_ptr).locked(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view() == cut_k.thrd_mp.spec_index(caller_ptr).view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == cut_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        !cut_k.thrd_mp.spec_index(caller_ptr).being_killed(),
        cut_k.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        caller_perm.state() is WriteLock,
        caller_perm.thread_id() == old(lctx).thread_id(),
        caller_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, 2),
        kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
            <= kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        forall|p: RwLockProcessPtr| #![trigger entry_lctx.process_lock_map().dom().contains(p)] entry_lctx.process_lock_map().dom().contains(p)
            ==> final(krnl).prc_mp.dom().contains(p) && final(krnl).prc_mp.spec_index(p).view().children == cut_k.prc_mp.spec_index(p).view().children,
        final(lctx).process_lock_map() == entry_lctx.process_lock_map(),
        final(lctx).container_lock_map() == entry_lctx.container_lock_map(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == entry_lctx.thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_walk_state(*final(krnl), *final(lctx), cpu_id, scope, prc_ptr, thrd_ptr, chain, None, KillStage::Walk, *cpu_perm, *process_perm, *thread_perm, *chain_perms),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == cut_k.prc_mp.spec_index(prc_ptr).view_lock()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).is_init() == cut_k.prc_mp.spec_index(prc_ptr).is_init()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k, ..cut_k.prc_mp.spec_index(prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k >= cut_k.prc_mp.spec_index(prc_ptr).view().quota_4k
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == cut_k.prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == cut_k.prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == cut_k.prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < cut_k.prc_mp.spec_index(target).view().owned_thrds.view().len(),
        forall|c: RwLockContainerPtr| #![trigger entry_lctx.container_lock_map().dom().contains(c)] entry_lctx.container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == cut_k.ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).killer_info() == cut_k.ctn_mp.spec_index(c).killer_info()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == cut_k.ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).view() == cut_k.ctn_mp.spec_index(c).view()
        },
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == cut_k.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == cut_k.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == cut_k.cpu_arr.spec_index(cpu_id).view().control(),
{
    let ghost snap = steps.snapshot_k();
    let ghost locked_k = *krnl;
    let ghost locked_lctx = *lctx;
    let ghost before_steps = steps.view();
    let tracked target_perm = chain_perms.tracked_borrow(target);
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, target); process_objects_wf_at(krnl.prc_mp, prc_ptr);
        cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller_ptr);
        assert(lctx.thread_lock_map().dom() =~= entry_lctx.thread_lock_map().dom().insert(victim_ptr).insert(caller_ptr));
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&snap, &locked_k)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(snap.edp_mp, locked_k.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &locked_k)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    let killer_prc_ptr = if krnl.prc_mp.borrow_rodata(target).borrow().owning_ctn == krnl.prc_mp.borrow_rodata(prc_ptr).borrow().owning_ctn { Some(prc_ptr) } else { None };
    let tracked killer_process_perm = if killer_prc_ptr.is_some() { Some(process_perm) } else { None };
    let (pg_idx, owner, allc_ptr, to_killer_process, Tracked(page_perm), Tracked(cache_perm), Tracked(quota_perm)) =
        lock_dead_thread_page(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, caller_ptr, killer_prc_ptr);
    proof {
        if steps.view() != before_steps {
            kernel_threads_write_locked_implies_u_held(&snap, &locked_k, cpu_id, victim_ptr, caller_ptr);
            kill_step_pre_from_k(&locked_k, &locked_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope);
            kill_held_threads_step_pre_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(locked_k), cpu_id, victim_ptr, caller_ptr);
            kill_dangling_caller_pre_from_k(&snap, cpu_id, target, victim_ptr, caller_ptr, snap.thrd_mp.spec_index(caller_ptr).view().state);
            kill_lock_dead_caller_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(locked_k), cpu_id, target, victim_ptr, caller_ptr);
            kill_trace_push(&*steps, before_steps, start, pre, kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(locked_k), cpu_id, ctx);
        } else {
            kill_steps_added_outside_tables_refl(before_steps, start, cpu_id);
            kill_steps_added_outside_tables_trans(before_steps, before_steps, before_steps, start, cpu_id, 0, 0, 1);
        }
    }
    let ghost mid_steps = steps.view();
    kill_free_victim_dead_caller_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, caller_ptr, pg_idx, owner, allc_ptr,
        to_killer_process, Tracked(target_perm), Tracked(victim_perm), Tracked(caller_perm), Tracked(page_perm), Tracked(cache_perm), Tracked(quota_perm), killer_prc_ptr,
        Tracked(killer_process_perm), Ghost(start), Ghost(pre), Ghost(scope), Ghost(ctx));
    proof {
        kill_steps_added_outside_tables_trans(before_steps, mid_steps, steps.view(), start, cpu_id, 1, 1, 2);
        assert(kill_container_thread_count(before_steps.subrange(start, before_steps.len() as int), cpu_id) <= kill_container_thread_count(mid_steps.subrange(start, mid_steps.len() as int), cpu_id))
            by { reveal(kill_steps_added_outside_tables); };
        assert(lctx.thread_lock_map() =~= entry_lctx.thread_lock_map());
    }
}

/// With the waiting victim `victim_ptr` of the target, its dead caller `caller_ptr`, and the page, cache, and quota locks of
/// `lock_dead_thread_page` held, free the caller and cut the victim (`kill_free_victim_dead_caller`) in one recorded step.
fn kill_free_victim_dead_caller_step(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, target: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, pg_idx: PageIndex, owner: RwLockContainerPtr,
    allc_ptr: RwLockPageAllocatorPtr, to_killer_process: bool, Tracked(target_perm): Tracked<&LockPerm>, Tracked(victim_perm): Tracked<LockPerm>,
    Tracked(caller_perm): Tracked<LockPerm>, Tracked(page_perm): Tracked<LockPerm>, Tracked(cache_perm): Tracked<LockPerm>, Tracked(quota_perm): Tracked<Option<LockPerm>>,
    killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>, Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>,
    Ghost(scope): Ghost<KillScope>, Ghost(ctx): Ghost<KillCall>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        killer_prc_ptr != Some(target),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)]
            old(lctx).thread_lock_map().dom().contains(t) ==> t == victim_ptr || t == caller_ptr || old(krnl).thrd_mp.spec_index(t).view().state is RUNNING,
        old(krnl).prc_mp.dom().contains(target),
        old(krnl).prc_mp.spec_index(target).view().state.view() is Killing,
        old(krnl).prc_mp.spec_index(target).being_killed(),
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().contains(victim_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), target, TypedLockMode::Write),
        target_perm.state() is WriteLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        target_perm.token() == old(krnl).prc_mp.spec_index(target).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_perm.state() is WriteLock,
        victim_perm.thread_id() == old(lctx).thread_id(),
        victim_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(caller_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        caller_perm.state() is WriteLock,
        caller_perm.thread_id() == old(lctx).thread_id(),
        caller_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        pg_idx == page_ptr2page_index(caller_ptr),
        index_valid(NUM_PAGES, pg_idx),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().owning_ctn == owner,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_perm.state() is WriteLock,
        page_perm.thread_id() == old(lctx).thread_id(),
        page_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_perm.state() is WriteLock,
        cache_perm.thread_id() == old(lctx).thread_id(),
        cache_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        to_killer_process == (killer_prc_ptr matches Some(p) && old(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner),
        (quota_perm is Some) == !to_killer_process,
        !to_killer_process ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_perm->Some_0.state() is WriteLock
            &&& quota_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        killer_prc_ptr matches Some(p) ==> {
            &&& old(krnl).prc_mp.dom().contains(p)
            &&& !old(krnl).prc_mp.spec_index(p).view().zombie
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), p, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(p).locking_thread()->Write_lock_id
        },
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        thrd_ptr != victim_ptr,
        thrd_ptr != caller_ptr,
        prc_ptr != target,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_scope_progress(scope, target, KillStage::Walk),
        scope matches KillScope::Container { ctn_ptr: container } ==> old(krnl).ctn_mp.dom().contains(container) && typed_lock_map_contains_mode(old(lctx).container_lock_map(), container, TypedLockMode::Write),
        scope is Subtree ==> old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scope matches KillScope::Container { ctn_ptr: container } ==> old(krnl).prc_mp.spec_index(target).view_rodata().view().owning_ctn == container
            && old(krnl).ctn_mp.spec_index(container).view().uppertree_seq.view().contains(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
        scope is Subtree ==> killer_prc_ptr == Some(prc_ptr),
        scope is Container ==> killer_prc_ptr is None,
        old(krnl).prc_mp.spec_index(target).view().children.view().len() == 0,
        0 < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        old(krnl).prc_mp.spec_index(target).view().owned_thrds.view()[0] == victim_ptr,
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, ..old(steps).snapshot_k() }),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).thrd_mp.dom() == old(steps).snapshot_k().thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(t)] old(steps).snapshot_k().thrd_mp.dom().contains(t) && t != victim_ptr && t != caller_ptr
            ==> old(krnl).thrd_mp.spec_index(t) == old(steps).snapshot_k().thrd_mp.spec_index(t),
        old(krnl).thrd_mp.spec_index(victim_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).view(),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(victim_ptr).wlocked_by_thread(cpu_id),
        old(krnl).thrd_mp.spec_index(caller_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).being_killed(),
        !old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).locked() || old(steps).snapshot_k().thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id),
    ensures
        kill_steps_added_outside_tables(old(steps).view(), final(steps).view(), start, cpu_id, 1),
        kill_container_thread_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1
            <= kill_container_thread_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(caller_ptr).remove(victim_ptr),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().remove(pg_idx),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map().remove((allc_ptr, cpu_id)),
        final(lctx).allocator_quota_4k_lock_map() == if to_killer_process { old(lctx).allocator_quota_4k_lock_map() } else { old(lctx).allocator_quota_4k_lock_map().remove(allc_ptr) },
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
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
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        final(krnl).prc_mp.spec_index(target).view() == (Process {
            quota_4k: final(krnl).prc_mp.spec_index(target).view().quota_4k, quota_2m: final(krnl).prc_mp.spec_index(target).view().quota_2m,
            quota_1g: final(krnl).prc_mp.spec_index(target).view().quota_1g, owned_thrds: final(krnl).prc_mp.spec_index(target).view().owned_thrds, ..old(krnl).prc_mp.spec_index(target).view()
        }),
        final(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len() < old(krnl).prc_mp.spec_index(target).view().owned_thrds.view().len(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) && t != victim_ptr && t != caller_ptr ==> {
            &&& final(krnl).thrd_mp.dom().contains(t)
            &&& final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view()
            &&& final(krnl).thrd_mp.spec_index(t).locking_thread() == old(krnl).thrd_mp.spec_index(t).locking_thread()
            &&& final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed()
        },
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) ==> {
            &&& final(krnl).prc_mp.dom().contains(p)
            &&& final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children
            &&& final(krnl).prc_mp.spec_index(p).view_rodata() == old(krnl).prc_mp.spec_index(p).view_rodata()
            &&& final(krnl).prc_mp.spec_index(p).view_lock() == old(krnl).prc_mp.spec_index(p).view_lock()
            &&& final(krnl).prc_mp.spec_index(p).is_init() == old(krnl).prc_mp.spec_index(p).is_init()
            &&& final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread()
            &&& final(krnl).prc_mp.spec_index(p).control() == old(krnl).prc_mp.spec_index(p).control()
            &&& p != target && killer_prc_ptr != Some(p) ==> final(krnl).prc_mp.spec_index(p).view() == old(krnl).prc_mp.spec_index(p).view()
        },
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& final(krnl).prc_mp.spec_index(killer_prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(killer_prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(killer_prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(killer_prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(killer_prc_ptr).view().quota_4k
        },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).control() == old(krnl).ctn_mp.spec_index(c).control()
        },
{
    let ghost step_snap = steps.snapshot_k();
    let ghost committed_pre = *krnl;
    let ghost committed_lctx = *lctx;
    let ghost mid_steps = steps.view();
    proof {
        thread_objects_wf_implies_map_perms_wf(committed_pre.thrd_mp);
        committed_pre.thrd_mp.typed_lock_map_aligned_write_at(committed_lctx.thread_lock_map(), committed_lctx.thread_id(), victim_ptr);
        committed_pre.thrd_mp.typed_lock_map_aligned_write_at(committed_lctx.thread_lock_map(), committed_lctx.thread_id(), caller_ptr);
    }
    let Ghost(committed) = kill_free_victim_dead_caller(krnl, Tracked(&mut *lctx), cpu_id, target, victim_ptr, caller_ptr, pg_idx, owner, allc_ptr, to_killer_process, Tracked(target_perm),
        Tracked(victim_perm), Tracked(caller_perm), Tracked(page_perm), Tracked(cache_perm), Tracked(quota_perm), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost freed_k = *krnl;
    proof {
        kill_step_pre_from_k(&committed_pre, &committed_lctx, cpu_id, prc_ptr, thrd_ptr, target, KillStage::Walk, scope);
        container_process_wf_process_at(committed_pre.ctn_mp, committed_pre.prc_mp, prc_ptr);
        kernel_threads_write_locked_implies_u_held(&step_snap, &committed_pre, cpu_id, victim_ptr, caller_ptr);
        kill_held_threads_step_pre_from_u(kernel_k_to_kernel_u(step_snap), kernel_k_to_kernel_u(committed_pre), cpu_id, victim_ptr, caller_ptr);
        kill_dangling_caller_pre_from_k(&step_snap, cpu_id, target, victim_ptr, caller_ptr, step_snap.thrd_mp.spec_index(caller_ptr).view().state);
        kernel_dead_caller_freed_implies_u_step(&committed_pre, &committed, victim_ptr, caller_ptr, killer_prc_ptr);
        kernel_waiting_thread_left_process_implies_u_step(&committed, &freed_k, target, victim_ptr);
        kill_dangling_caller_freed_step_from_u(kernel_k_to_kernel_u(step_snap), kernel_k_to_kernel_u(committed_pre), kernel_k_to_kernel_u(committed), kernel_k_to_kernel_u(freed_k),
            cpu_id, prc_ptr, thrd_ptr, target, victim_ptr, caller_ptr, killer_prc_ptr, scope);
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        kill_trace_push(&*steps, mid_steps, start, pre, kernel_k_to_kernel_u(step_snap), kernel_k_to_kernel_u(freed_k), cpu_id, ctx);
        assert(krnl.prc_mp.spec_index(target).view().owned_thrds.view().len() < committed_pre.prc_mp.spec_index(target).view().owned_thrds.view().len()) by {
            committed_pre.prc_mp.spec_index(target).view().owned_thrds.view().index_of_first_ensures(victim_ptr);
        };
    }
}

/// Cut the write-held thread `victim_ptr` of the write-held marked process `prc_ptr`, waiting for a reply, from its write-held live caller
/// `caller_ptr` in one kernel section: the caller is scheduled on shard `cpu_id` of its container with `callee_exited_result` of its
/// state and released; the victim drops its caller and leaves `prc_ptr`, which absorbs its quota, as a dangling thread that keeps its
/// callee, and is released.
pub(crate) fn kill_cut_victim_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    Tracked(process_lock_perm): Tracked<&LockPerm>, Tracked(victim_lock_perm): Tracked<LockPerm>, Tracked(caller_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        cpu_id == old(lctx).cpu_id(),
        index_valid(NUM_CPUS, cpu_id),
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)]
            old(lctx).thread_lock_map().dom().contains(t) ==> t == victim_ptr || t == caller_ptr || old(krnl).thrd_mp.spec_index(t).view().state is RUNNING,
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)]
            old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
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
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Killing,
        old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        caller_perm.state() is WriteLock,
        caller_perm.thread_id() == old(lctx).thread_id(),
        caller_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(caller_ptr).remove(victim_ptr),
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
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, sched_mp: final(krnl).sched_mp, ..*old(krnl) }),
        victim_ptr != caller_ptr,
        final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process {
            quota_4k: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k + old(krnl).thrd_mp.spec_index(victim_ptr).view().quota_4k) as usize,
            quota_2m: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_2m + old(krnl).thrd_mp.spec_index(victim_ptr).view().quota_2m) as usize,
            quota_1g: (old(krnl).prc_mp.spec_index(prc_ptr).view().quota_1g + old(krnl).thrd_mp.spec_index(victim_ptr).view().quota_1g) as usize,
            owned_thrds: final(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds, ..old(krnl).prc_mp.spec_index(prc_ptr).view()
        }),
        final(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view() == old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().remove_value(victim_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_ghost() == old(krnl).prc_mp.spec_index(prc_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.lock_id_by_key(prc_ptr) == old(krnl).prc_mp.lock_id_by_key(prc_ptr),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)] old(krnl).thrd_mp.dom().contains(t) && t != victim_ptr && t != caller_ptr ==> {
            &&& final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view()
            &&& final(krnl).thrd_mp.spec_index(t).locking_thread() == old(krnl).thrd_mp.spec_index(t).locking_thread()
            &&& final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed()
        },
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread {
            state: ThreadState::DANGLING, caller: None, call_depth: Ghost(0), quota_4k: 0, quota_2m: 0, quota_1g: 0,
            prc_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node, ..old(krnl).thrd_mp.spec_index(victim_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() is None,
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(caller_ptr).view() == (Thread {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(old(krnl).thrd_mp.spec_index(caller_ptr).view().state)),
            sched_linkedlist_node: final(krnl).thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node, ..old(krnl).thrd_mp.spec_index(caller_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        final(krnl).thrd_mp.spec_index(caller_ptr).being_killed() == old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        final(krnl).sched_mp.dom() == old(krnl).sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger final(krnl).sched_mp.spec_index(s)] old(krnl).sched_mp.dom().contains(s) ==>
            scheduler_shards_of(final(krnl).sched_mp.spec_index(s)) == if s == old(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr {
                scheduler_shards_of(old(krnl).sched_mp.spec_index(s)).update(cpu_id as int, scheduler_shards_of(old(krnl).sched_mp.spec_index(s))[cpu_id as int].push(caller_ptr))
            } else { scheduler_shards_of(old(krnl).sched_mp.spec_index(s)) },
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_held_in_dom(lctx.thread_lock_map(), lctx.thread_id());
        thread_objects_wf_at(krnl.thrd_mp, victim_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, victim_ptr);
        thread_objects_wf_at(krnl.thrd_mp, caller_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, caller_ptr);
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, prc_ptr);
        process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, victim_ptr);
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, victim_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        container_process_thread_quota_sums_bounded(&*krnl, krnl.thrd_mp.spec_index(victim_ptr).view().owning_ctn, prc_ptr, victim_ptr);
        assert(krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.dom().contains(krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.addr())) by {
            krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.wf_map_at(krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.addr());
        };
    }
    let (in_interrupt, ctn_ptr) = {
        let caller = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_perm));
        match caller.state { ThreadState::WAITING_REPLY { in_interrupt } => (in_interrupt, caller.owning_ctn), _ => (false, caller.owning_ctn) }
    };
    proof { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, ctn_ptr); }
    let sched_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().sched_ptr;
    let Tracked(shard_perm) = krnl.wlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx));
    proof {
        thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, sched_ptr, cpu_id, caller_ptr); scheduler_queue_len_bounded(&*krnl, sched_ptr, cpu_id);
        scheduler_objects_wf_at(krnl.sched_mp, sched_ptr);
    }
    let ghost pre = *krnl;
    let ghost pre_lctx = *lctx;
    proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); }
    let ghost old_caller_lock_id = krnl.thrd_mp.lock_id_by_key(caller_ptr);
    let result = if in_interrupt { RetValueType::EndThread } else { RetValueType::ErrorIpcCalleeExited };
    let (node_addr, node_perm) = {
        let caller = krnl.thrd_mp.borrow_mut_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_perm));
        caller.waiting_reply_to_scheduled(caller_ptr, cpu_id, result)
    };
    proof { lctx.update_lock_id(KernelObjId::Thread(caller_ptr), old_caller_lock_id, krnl.thrd_mp.lock_id_by_key(caller_ptr)); }
    scheduler_map_enqueue_scheduled_thread(&mut krnl.sched_mp, sched_ptr, cpu_id, caller_ptr, node_addr, node_perm, Tracked(&*lctx), Tracked(&shard_perm));
    let (victim_node_addr, quota_4k, quota_2m, quota_1g) = {
        let victim = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&victim_lock_perm));
        (victim.prc_linkedlist_node.addr(), victim.quota_4k, victim.quota_2m, victim.quota_1g)
    };
    let victim_node_perm = {
        let process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_lock_perm));
        process.remove_killed_thread(victim_node_addr, quota_4k, quota_2m, quota_1g)
    };
    let ghost old_victim_lock_id = krnl.thrd_mp.lock_id_by_key(victim_ptr);
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&victim_lock_perm));
        victim.release_caller();
        victim.waiting_reply_to_dangling(victim_node_perm);
    }
    proof {
        lctx.update_lock_id(KernelObjId::Thread(victim_ptr), old_victim_lock_id, krnl.thrd_mp.lock_id_by_key(victim_ptr));
        reveal(kill_cut_victim_caller_eof_transition_framing);
        assert(krnl.inv()) by { reveal(LockedMap::typed_lock_map_aligned); kill_cut_victim_caller_eof(pre, *krnl, prc_ptr, victim_ptr, caller_ptr, sched_ptr, cpu_id, pre_lctx.thread_id()); };
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
    }
    krnl.wunlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx), Tracked(shard_perm));
    krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_perm));
    krnl.wunlock_thread(victim_ptr, Tracked(&mut *lctx), Tracked(victim_lock_perm));
    proof { assert(lctx.scheduler_lock_map() =~= old(lctx).scheduler_lock_map()); assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map().remove(caller_ptr).remove(victim_ptr)); }
}

/// With the page, 4K cache, and quota locks of `lock_dead_thread_page` held: the write-held waiting victim `victim_ptr` drops its
/// write-held dead caller `caller_ptr`, which is freed (`free_dead_caller_commit`), and leaves the write-held marked process `prc_ptr`,
/// which absorbs its quota, as a dangling thread; then the quota, cache, page, and victim are released. Returns the state right after
/// the commit.
fn kill_free_victim_dead_caller(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    pg_idx: PageIndex, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, to_killer_process: bool, Tracked(process_lock_perm): Tracked<&LockPerm>,
    Tracked(victim_lock_perm): Tracked<LockPerm>, Tracked(caller_perm): Tracked<LockPerm>, Tracked(page_perm): Tracked<LockPerm>, Tracked(cache_perm): Tracked<LockPerm>,
    Tracked(quota_perm): Tracked<Option<LockPerm>>, killer_prc_ptr: Option<RwLockProcessPtr>, Tracked(killer_process_perm): Tracked<Option<&LockPerm>>,
) -> (committed: Ghost<KernelK>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        (killer_prc_ptr is Some) == (killer_process_perm is Some),
        killer_prc_ptr != Some(prc_ptr),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)]
            old(lctx).thread_lock_map().dom().contains(t) ==> t == victim_ptr || t == caller_ptr || old(krnl).thrd_mp.spec_index(t).view().state is RUNNING,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Killing,
        old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().caller == Some(caller_ptr),
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[j] is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(caller_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        caller_perm.state() is WriteLock,
        caller_perm.thread_id() == old(lctx).thread_id(),
        caller_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        pg_idx == page_ptr2page_index(caller_ptr),
        index_valid(NUM_PAGES, pg_idx),
        old(krnl).pg_arr.spec_index(pg_idx).view().view().owning_ctn == owner,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_perm.state() is WriteLock,
        page_perm.thread_id() == old(lctx).thread_id(),
        page_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_perm.state() is WriteLock,
        cache_perm.thread_id() == old(lctx).thread_id(),
        cache_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        to_killer_process == (killer_prc_ptr matches Some(p) && old(krnl).prc_mp.spec_index(p).view_rodata().view().owning_ctn == owner),
        (quota_perm is Some) == !to_killer_process,
        !to_killer_process ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_perm->Some_0.state() is WriteLock
            &&& quota_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        killer_prc_ptr matches Some(p) ==> {
            &&& old(krnl).prc_mp.dom().contains(p)
            &&& !old(krnl).prc_mp.spec_index(p).view().zombie
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), p, TypedLockMode::Write)
            &&& killer_process_perm->Some_0.state() is WriteLock
            &&& killer_process_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& killer_process_perm->Some_0.token() == old(krnl).prc_mp.spec_index(p).locking_thread()->Write_lock_id
        },
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(caller_ptr).remove(victim_ptr),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().remove(pg_idx),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map().remove((allc_ptr, cpu_id)),
        final(lctx).allocator_quota_4k_lock_map() == if to_killer_process { old(lctx).allocator_quota_4k_lock_map() } else { old(lctx).allocator_quota_4k_lock_map().remove(allc_ptr) },
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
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
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        kernel_dead_caller_freed_fields(old(krnl), &committed.view(), victim_ptr, caller_ptr, killer_prc_ptr),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..committed.view() }),
        kernel_container_nonlock_fields_and_quotas_unchanged(&committed.view(), final(krnl)),
        committed.view().prc_mp.dom().contains(prc_ptr),
        committed.view().prc_mp.spec_index(prc_ptr) == old(krnl).prc_mp.spec_index(prc_ptr),
        committed.view().thrd_mp.dom().contains(victim_ptr),
        committed.view().thrd_mp.spec_index(victim_ptr).view() == (Thread { caller: None, call_depth: Ghost(0), ..old(krnl).thrd_mp.spec_index(victim_ptr).view() }),
        committed.view().thrd_mp.spec_index(victim_ptr).being_killed() == old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        final(krnl).prc_mp.unchanged_except(&committed.view().prc_mp, prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == (Process {
            quota_4k: (committed.view().prc_mp.spec_index(prc_ptr).view().quota_4k + committed.view().thrd_mp.spec_index(victim_ptr).view().quota_4k) as usize,
            quota_2m: (committed.view().prc_mp.spec_index(prc_ptr).view().quota_2m + committed.view().thrd_mp.spec_index(victim_ptr).view().quota_2m) as usize,
            quota_1g: (committed.view().prc_mp.spec_index(prc_ptr).view().quota_1g + committed.view().thrd_mp.spec_index(victim_ptr).view().quota_1g) as usize,
            owned_thrds: final(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds, ..committed.view().prc_mp.spec_index(prc_ptr).view()
        }),
        final(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view() == committed.view().prc_mp.spec_index(prc_ptr).view().owned_thrds.view().remove_value(victim_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == committed.view().prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_ghost() == committed.view().prc_mp.spec_index(prc_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == committed.view().prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).being_killed() == committed.view().prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == committed.view().prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == committed.view().prc_mp.spec_index(prc_ptr).control(),
        final(krnl).thrd_mp.dom() == committed.view().thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)] committed.view().thrd_mp.dom().contains(t) && t != victim_ptr ==> {
            &&& final(krnl).thrd_mp.spec_index(t).view() == committed.view().thrd_mp.spec_index(t).view()
            &&& final(krnl).thrd_mp.spec_index(t).locking_thread() == committed.view().thrd_mp.spec_index(t).locking_thread()
            &&& final(krnl).thrd_mp.spec_index(t).being_killed() == committed.view().thrd_mp.spec_index(t).being_killed()
        },
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == (Thread {
            state: ThreadState::DANGLING, quota_4k: 0, quota_2m: 0, quota_1g: 0, prc_linkedlist_node: final(krnl).thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node,
            ..committed.view().thrd_mp.spec_index(victim_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() is None,
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == committed.view().thrd_mp.spec_index(victim_ptr).being_killed(),
        final(krnl).cpu_arr == old(krnl).cpu_arr,
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) && t != victim_ptr && t != caller_ptr ==> {
            &&& final(krnl).thrd_mp.dom().contains(t)
            &&& final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view()
            &&& final(krnl).thrd_mp.spec_index(t).locking_thread() == old(krnl).thrd_mp.spec_index(t).locking_thread()
            &&& final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed()
        },
        forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) ==> {
            &&& final(krnl).prc_mp.dom().contains(p)
            &&& final(krnl).prc_mp.spec_index(p).view().children == old(krnl).prc_mp.spec_index(p).view().children
            &&& final(krnl).prc_mp.spec_index(p).view_rodata() == old(krnl).prc_mp.spec_index(p).view_rodata()
            &&& final(krnl).prc_mp.spec_index(p).view_lock() == old(krnl).prc_mp.spec_index(p).view_lock()
            &&& final(krnl).prc_mp.spec_index(p).is_init() == old(krnl).prc_mp.spec_index(p).is_init()
            &&& final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread()
            &&& final(krnl).prc_mp.spec_index(p).control() == old(krnl).prc_mp.spec_index(p).control()
            &&& p != prc_ptr && killer_prc_ptr != Some(p) ==> final(krnl).prc_mp.spec_index(p).view() == old(krnl).prc_mp.spec_index(p).view()
        },
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& final(krnl).prc_mp.spec_index(killer_prc_ptr).view() == (Process { quota_4k: final(krnl).prc_mp.spec_index(killer_prc_ptr).view().quota_4k, ..old(krnl).prc_mp.spec_index(killer_prc_ptr).view() })
            &&& final(krnl).prc_mp.spec_index(killer_prc_ptr).view().quota_4k >= old(krnl).prc_mp.spec_index(killer_prc_ptr).view().quota_4k
        },
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) ==> {
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
            &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& final(krnl).ctn_mp.spec_index(c).control() == old(krnl).ctn_mp.spec_index(c).control()
        },
{
    let ghost pre = *krnl;
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr); thread_objects_wf_at(krnl.thrd_mp, caller_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_held_in_dom(lctx.thread_lock_map(), lctx.thread_id()); krnl.prc_mp.typed_lock_map_aligned_held_in_dom(lctx.process_lock_map(), lctx.thread_id());
        krnl.ctn_mp.typed_lock_map_aligned_held_in_dom(lctx.container_lock_map(), lctx.thread_id());
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller_ptr);
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, prc_ptr);
        process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, victim_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr);
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, victim_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        container_process_thread_quota_sums_bounded(&*krnl, krnl.thrd_mp.spec_index(victim_ptr).view().owning_ctn, prc_ptr, victim_ptr);
        assert(krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.dom().contains(krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.addr())) by {
            krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.wf_map_at(krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.addr());
        };
    }
    let tracked quota_ref = if to_killer_process { None } else { Some(quota_perm.tracked_borrow()) };
    let cache_node_addr = free_dead_caller_commit(krnl, Tracked(&mut *lctx), cpu_id, victim_ptr, caller_ptr, pg_idx, owner, allc_ptr, Tracked(&victim_lock_perm),
        Tracked(caller_perm), Tracked(&page_perm), Tracked(&cache_perm), Tracked(quota_ref), killer_prc_ptr, Tracked(killer_process_perm));
    let ghost mid = *krnl;
    let (node_addr, quota_4k, quota_2m, quota_1g) = {
        let victim = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&victim_lock_perm));
        (victim.prc_linkedlist_node.addr(), victim.quota_4k, victim.quota_2m, victim.quota_1g)
    };
    let node_perm = {
        let process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_lock_perm));
        process.remove_killed_thread(node_addr, quota_4k, quota_2m, quota_1g)
    };
    let ghost old_victim_lock_id = krnl.thrd_mp.lock_id_by_key(victim_ptr);
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&victim_lock_perm));
        victim.waiting_reply_to_dangling(node_perm);
    }
    proof {
        lctx.update_lock_id(KernelObjId::Thread(victim_ptr), old_victim_lock_id, krnl.thrd_mp.lock_id_by_key(victim_ptr));
        assert(kill_leave_process_eof_transition_framing(mid, *krnl, prc_ptr, victim_ptr)) by { reveal(kill_leave_process_eof_transition_framing); };
        assert(krnl.inv()) by {
            reveal(LockedMap::typed_lock_map_aligned);
            kill_free_victim_dead_caller_eof(pre, mid, *krnl, cpu_id, prc_ptr, victim_ptr, caller_ptr, owner, allc_ptr, cache_node_addr, killer_prc_ptr, lctx.thread_id());
        };
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
    }
    proof { assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }; }
    kill_free_victim_dead_caller_unlock(krnl, Tracked(&mut *lctx), cpu_id, victim_ptr, pg_idx, allc_ptr, to_killer_process, Tracked(victim_lock_perm), Tracked(page_perm),
        Tracked(cache_perm), Tracked(quota_perm), Ghost(mid));
    proof {
        reveal(kill_leave_process_eof_transition_framing);
        assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map().remove(caller_ptr).remove(victim_ptr));
        assert(lctx.page_lock_map() =~= old(lctx).page_lock_map().remove(pg_idx));
        assert(lctx.allocator_cache_4k_lock_map() =~= old(lctx).allocator_cache_4k_lock_map().remove((allc_ptr, cpu_id)));
    }
    Ghost(mid)
}

/// The unlocks after a dead caller was freed into the victim's slot: the 4K quota of `allc_ptr` unless the refund went to the
/// killer's process (`to_killer_process`), shard `cpu_id` of its cache, the caller's page `pg_idx`, and the victim `victim_ptr`;
/// `mid` is the state whose container fields and quotas the state at entry keeps.
#[inline(always)]
fn kill_free_victim_dead_caller_unlock(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, victim_ptr: RwLockThreadPtr, pg_idx: PageIndex, allc_ptr: RwLockPageAllocatorPtr,
    to_killer_process: bool, Tracked(victim_lock_perm): Tracked<LockPerm>, Tracked(page_perm): Tracked<LockPerm>, Tracked(cache_perm): Tracked<LockPerm>,
    Tracked(quota_perm): Tracked<Option<LockPerm>>, Ghost(mid): Ghost<KernelK>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&mid, old(krnl)),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        (quota_perm is Some) == !to_killer_process,
        !to_killer_process ==> {
            &&& typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write)
            &&& quota_perm->Some_0.state() is WriteLock
            &&& quota_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& quota_perm->Some_0.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id
        },
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_perm.state() is WriteLock,
        cache_perm.thread_id() == old(lctx).thread_id(),
        cache_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        index_valid(NUM_PAGES, pg_idx),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), pg_idx, TypedLockMode::Write),
        page_perm.state() is WriteLock,
        page_perm.thread_id() == old(lctx).thread_id(),
        page_perm.token() == old(krnl).pg_arr.spec_index(pg_idx).view().locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        !old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        !(old(krnl).thrd_mp.spec_index(victim_ptr).view().state is IPC_TRANSIT),
        !(old(krnl).thrd_mp.spec_index(victim_ptr).view().state is KILLED),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(victim_ptr).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&mid, final(krnl)),
        *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, pg_arr: final(krnl).pg_arr, allc_4k_mp: final(krnl).allc_4k_mp, ..*old(krnl) }),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, victim_ptr),
        final(krnl).thrd_mp.spec_index(victim_ptr).view() == old(krnl).thrd_mp.spec_index(victim_ptr).view(),
        final(krnl).thrd_mp.spec_index(victim_ptr).locking_thread() is None,
        final(krnl).thrd_mp.spec_index(victim_ptr).being_killed() == old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map().remove(victim_ptr),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().remove(pg_idx),
        final(lctx).allocator_cache_4k_lock_map() == old(lctx).allocator_cache_4k_lock_map().remove((allc_ptr, cpu_id)),
        final(lctx).allocator_quota_4k_lock_map() == if to_killer_process { old(lctx).allocator_quota_4k_lock_map() } else { old(lctx).allocator_quota_4k_lock_map().remove(allc_ptr) },
        final(lctx).allocator_global_pool_4k_lock_map() == old(lctx).allocator_global_pool_4k_lock_map(),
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
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
{
    if !to_killer_process { krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_perm.tracked_unwrap())); }
    krnl.wunlock_allocator_cache_4k(allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(cache_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_perm));
    krnl.wunlock_thread(victim_ptr, Tracked(&mut *lctx), Tracked(victim_lock_perm));
    proof {
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(lctx.thread_lock_map() =~= old(lctx).thread_lock_map().remove(victim_ptr));
        assert(lctx.page_lock_map() =~= old(lctx).page_lock_map().remove(pg_idx));
        assert(lctx.allocator_cache_4k_lock_map() =~= old(lctx).allocator_cache_4k_lock_map().remove((allc_ptr, cpu_id)));
    }
}
} // verus!
