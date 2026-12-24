use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_victim_eof::*;

verus! {
/// The write-held thread `victim_ptr`, waiting for a reply or killed, leaves the write-held marked process `prc_ptr`,
/// which absorbs its quota and hands back its process node; a thread waiting for a reply becomes a dangling thread.
pub(crate) fn kill_leave_process(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr, Tracked(process_lock_perm): Tracked<&LockPerm>,
    Tracked(victim_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Killing,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(victim_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY || old(krnl).thrd_mp.spec_index(victim_ptr).view().state is KILLED,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().caller is None,
        old(lctx).lock_phase() is Release,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY ==> forall|i: int| #![trigger old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[i]]
            0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(victim_ptr).view().edp_descriptors.view()[i] is None,
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is KILLED ==> old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().reserved_pcid.view() is None,
        forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)]
            old(lctx).thread_lock_map().dom().contains(t) ==> !(old(krnl).thrd_mp.spec_index(t).view().state is KILLED) || old(krnl).thrd_mp.spec_index(t).being_killed(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        kill_leave_process_eof_transition_framing(*old(krnl), *final(krnl), prc_ptr, victim_ptr),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        // A waiting victim's id moves from the waiting to the dangling major; a killed victim's id stays.
        typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(victim_ptr), TypedHeldLock { lock_id: final(krnl).thrd_mp.lock_id_by_key(victim_ptr), mode: TypedLockMode::Write }),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is KILLED ==> final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr),
        final(krnl).prc_mp.lock_id_by_key(prc_ptr) == old(krnl).prc_mp.lock_id_by_key(prc_ptr),
{
    let ghost pre = *krnl;
    proof {
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        process_objects_wf_at(krnl.prc_mp, prc_ptr);
        assert({
            &&& krnl.thrd_mp.dom().contains(victim_ptr)
            &&& krnl.thrd_mp.spec_index(victim_ptr).view().owning_prc == prc_ptr
            &&& !krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.is_init()
        }) by { process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, victim_ptr); };
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, victim_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr);
        assert(krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.dom().contains(krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.addr())) by {
            krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.wf_map_at(krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.addr());
        };
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, victim_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        container_process_thread_quota_sums_bounded(&*krnl, krnl.thrd_mp.spec_index(victim_ptr).view().owning_ctn, prc_ptr, victim_ptr);
    }
    let (node_addr, quota_4k, quota_2m, quota_1g, waiting_reply) = {
        let victim = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        (victim.prc_linkedlist_node.addr(), victim.quota_4k, victim.quota_2m, victim.quota_1g, match victim.state { ThreadState::WAITING_REPLY { .. } => true, _ => false })
    };
    let node_perm = {
        let process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_lock_perm));
        process.remove_killed_thread(node_addr, quota_4k, quota_2m, quota_1g)
    };
    let ghost old_victim_lock_id = krnl.thrd_mp.lock_id_by_key(victim_ptr);
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        if waiting_reply { victim.waiting_reply_to_dangling(node_perm); } else { victim.killed_leave_process(node_perm); }
    }
    proof {
        lctx.update_lock_id(KernelObjId::Thread(victim_ptr), old_victim_lock_id, krnl.thrd_mp.lock_id_by_key(victim_ptr));
        assert(kill_leave_process_eof_transition_framing(pre, *krnl, prc_ptr, victim_ptr)) by { reveal(kill_leave_process_eof_transition_framing); };
        assert(krnl.inv()) by { reveal(LockedMap::typed_lock_map_aligned); kill_leave_process_eof(pre, *krnl, prc_ptr, victim_ptr, lctx.thread_id()); };
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
    }
}

/// Take the write-held marked thread `victim_ptr` off the scheduler shard it is queued on and kill it, write-locking and
/// releasing the shard.
pub(crate) fn kill_dequeue_scheduled_victim(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, victim_ptr: RwLockThreadPtr, Tracked(victim_lock_perm): Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is SCHEDULED,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)]
            old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
            ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED) || old(krnl).thrd_mp.spec_index(held_thread).being_killed(),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ({
            let victim = old(krnl).thrd_mp.spec_index(victim_ptr);
            let ctn_ptr = victim.view().owning_ctn;
            let sched_ptr = old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr;
            let shard = victim.view().state->SCHEDULED_cpu_id;
            let after = final(krnl).thrd_mp.spec_index(victim_ptr);
            &&& index_valid(NUM_CPUS, shard)
            &&& old(krnl).ctn_mp.dom().contains(ctn_ptr)
            &&& *final(krnl) == (KernelK { sched_mp: final(krnl).sched_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).sched_mp.unchanged_except(&old(krnl).sched_mp, sched_ptr)
            &&& scheduler_shards_of(final(krnl).sched_mp.spec_index(sched_ptr))
                == scheduler_shards_of(old(krnl).sched_mp.spec_index(sched_ptr)).update(shard as int, scheduler_shards_of(old(krnl).sched_mp.spec_index(sched_ptr))[shard as int].remove_value(victim_ptr))
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, victim_ptr)
            &&& after.view() == (Thread { state: ThreadState::KILLED, pending_ret: None, sched_linkedlist_node: after.view().sched_linkedlist_node, ..victim.view() })
            &&& after.locking_thread() == victim.locking_thread()
            &&& after.being_killed() == victim.being_killed()
            &&& final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr)
        }),
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, victim_ptr); container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, victim_ptr);
        assert(!krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.is_init()) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr); process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr); };
        container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, krnl.thrd_mp.spec_index(victim_ptr).view().owning_ctn);
        container_objects_wf_at(krnl.ctn_mp, krnl.thrd_mp.spec_index(victim_ptr).view().owning_ctn);
        assert(index_valid(NUM_CPUS, krnl.thrd_mp.spec_index(victim_ptr).view().state->SCHEDULED_cpu_id)) by { thread_scheduler_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, victim_ptr); };
    }
    let (ctn_ptr, shard, node_addr) = {
        let victim = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        let shard = match victim.state { ThreadState::SCHEDULED { cpu_id } => cpu_id, _ => 0 };
        (victim.owning_ctn, shard, victim.sched_linkedlist_node.addr())
    };
    let sched_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().sched_ptr;
    let Tracked(shard_lock_perm) = krnl.wlock_scheduler_shard(sched_ptr, shard, Tracked(&mut *lctx));
    let ghost pre = *krnl;
    proof {
        assert(krnl.sched_mp.spec_index(sched_ptr).shard(shard).queue.map().dom().contains(node_addr) && krnl.sched_mp.spec_index(sched_ptr).shard(shard).queue.map().spec_index(node_addr) == victim_ptr)
            by { thread_scheduler_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, victim_ptr); };
        assert(krnl.sched_mp.spec_index(sched_ptr).shard(shard).queue.dom().contains(node_addr)) by { scheduler_objects_wf_at(krnl.sched_mp, sched_ptr); krnl.sched_mp.spec_index(sched_ptr).shard(shard).queue.wf_map_at(node_addr); };
    }
    let node_perm = scheduler_map_remove_scheduled_thread(&mut krnl.sched_mp, sched_ptr, shard, node_addr, Tracked(&*lctx), Tracked(&shard_lock_perm));
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        victim.scheduled_to_killed(node_perm);
    }
    proof {
        assert(kill_dequeue_scheduled_eof_transition_framing(pre, *krnl, victim_ptr, sched_ptr, shard)) by { reveal(kill_dequeue_scheduled_eof_transition_framing); };
        kill_dequeue_scheduled_eof(pre, *krnl, victim_ptr, sched_ptr, shard);
    }
    krnl.wunlock_scheduler_shard(sched_ptr, shard, Tracked(&mut *lctx), Tracked(shard_lock_perm));
    proof { assert(lctx.scheduler_lock_map() =~= old(lctx).scheduler_lock_map()); }
}

/// Take the write-held marked thread `victim_ptr` out of the queue of the endpoint it waits on and kill it,
/// write-locking and releasing the endpoint.
pub(crate) fn kill_dequeue_endpoint_victim(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, victim_ptr: RwLockThreadPtr, Tracked(victim_lock_perm): Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        ({
            let cpu = old(krnl).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
            killer_held_context(*old(krnl), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
        }),
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state.is_endpoint_waiting(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ({
            let victim = old(krnl).thrd_mp.spec_index(victim_ptr);
            let edp_ptr = victim.view().blocking_edp_ptr->Some_0;
            let before = old(krnl).edp_mp.spec_index(edp_ptr);
            let after_endpoint = final(krnl).edp_mp.spec_index(edp_ptr);
            let after = final(krnl).thrd_mp.spec_index(victim_ptr);
            &&& victim.view().blocking_edp_ptr is Some
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& !before.locked()
            &&& *final(krnl) == (KernelK { edp_mp: final(krnl).edp_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, edp_ptr)
            &&& after_endpoint.view().queue.view() == before.view().queue.view().remove_value(victim_ptr)
            &&& after_endpoint.view().queue_state == before.view().queue_state
            &&& after_endpoint.view().owning_thrds == before.view().owning_thrds
            &&& after_endpoint.view().owning_ctn == before.view().owning_ctn
            &&& after_endpoint.locking_thread() == before.locking_thread()
            &&& after_endpoint.being_killed() == before.being_killed()
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, victim_ptr)
            &&& after.view() == (Thread {
                state: ThreadState::KILLED, blocking_edp_ptr: None, blocking_edp_idx: None, edp_linkedlist_node: after.view().edp_linkedlist_node, ..victim.view()
            })
            &&& after.locking_thread() == victim.locking_thread()
            &&& after.being_killed() == victim.being_killed()
            &&& final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr)
        }),
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr); thread_endpoint_queue_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, victim_ptr);
        assert(!krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.is_init()) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr); process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr); };
    }
    let (edp_ptr, node_addr) = {
        let victim = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        (victim.blocking_edp_ptr.unwrap(), victim.edp_linkedlist_node.addr())
    };
    let Tracked(endpoint_lock_perm) = krnl.wlock_endpoint(edp_ptr, Tracked(&mut *lctx));
    let ghost pre = *krnl;
    proof {
        thread_endpoint_queue_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, victim_ptr); endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); endpoint_objects_wf_at(krnl.edp_mp, edp_ptr);
        assert(krnl.edp_mp.spec_index(edp_ptr).view().queue.dom().contains(node_addr)) by { krnl.edp_mp.spec_index(edp_ptr).view().queue.wf_map_at(node_addr); };
    }
    let node_perm = {
        let endpoint = krnl.edp_mp.borrow_mut_typed(edp_ptr, Ghost(lctx.endpoint_lock_map()), Tracked(&*lctx), Tracked(&endpoint_lock_perm));
        endpoint.remove_waiter(node_addr)
    };
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        victim.endpoint_waiter_to_killed(node_perm);
    }
    proof {
        assert(kill_dequeue_endpoint_eof_transition_framing(pre, *krnl, victim_ptr, edp_ptr)) by { reveal(kill_dequeue_endpoint_eof_transition_framing); };
        kill_dequeue_endpoint_eof(pre, *krnl, victim_ptr, edp_ptr);
    }
    krnl.wunlock_endpoint(edp_ptr, Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
    proof { assert(lctx.endpoint_lock_map() =~= old(lctx).endpoint_lock_map()); }
}

/// Kill the write-held marked zombie `victim_ptr`, which no cpu runs and no queue holds.
pub(crate) fn kill_zombie_victim(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, victim_ptr: RwLockThreadPtr, Tracked(victim_lock_perm): Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is ZOMBIE,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ({
            let victim = old(krnl).thrd_mp.spec_index(victim_ptr);
            let after = final(krnl).thrd_mp.spec_index(victim_ptr);
            &&& *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, victim_ptr)
            &&& after.view() == (Thread { state: ThreadState::KILLED, ..victim.view() })
            &&& after.locking_thread() == victim.locking_thread()
            &&& after.being_killed() == victim.being_killed()
            &&& final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr)
        }),
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, victim_ptr); enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(!krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.is_init()) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr); process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr); };
    }
    let ghost pre = *krnl;
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        victim.zombie_to_killed();
    }
    proof {
        assert(kill_zombie_victim_eof_transition_framing(pre, *krnl, victim_ptr)) by { reveal(kill_zombie_victim_eof_transition_framing); };
        kill_zombie_victim_eof(pre, *krnl, victim_ptr);
    }
}

/// Write-lock the remote cpu that runs the write-held marked thread `victim_ptr` and mark it with that thread's killer. The mark
/// ends the section: from the next recorded state on, every own-cpu acquisition of that cpu returns at once, until the later
/// section that forces it to idle and unmarks it (`kill_running_victim_cpu_to_idle`).
pub(crate) fn kill_mark_running_victim_cpu(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, victim_ptr: RwLockThreadPtr, Tracked(victim_lock_perm): Tracked<&LockPerm>)
    -> (ret: (CpuId, PageTableRoot, Tracked<LockPerm>))
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        ({
            let cpu = old(krnl).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
            let victim = old(krnl).thrd_mp.spec_index(victim_ptr).view();
            &&& killer_held_context(*old(krnl), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
            &&& victim.ctn_depth > cpu.ctn_depth || (victim.ctn_depth == cpu.ctn_depth && victim.prc_depth > cpu.prc_depth && !old(lctx).container_lock_map().dom().contains(cpu.owning_ctn))
        }),
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state is RUNNING,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
    ensures
        ret.0 == old(krnl).thrd_mp.spec_index(victim_ptr).view().state->RUNNING_cpu_id,
        index_valid(NUM_CPUS, ret.0),
        ret.0 != old(lctx).cpu_id(),
        ret.1 == old(krnl).dflt_pt.view().cr3,
        !old(krnl).cpu_arr.spec_index(ret.0).view().locked(),
        !old(krnl).cpu_arr.spec_index(ret.0).view().being_killed(),
        !(old(krnl).cpu_op.view().view()[ret.0 as int] is InStep),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Cpu(ret.0), TypedHeldLock { lock_id: final(krnl).cpu_arr.lock_id_by_index(ret.0), mode: TypedLockMode::Write }),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, ..*old(krnl) }),
        final(krnl).cpu_arr.unchanged_except(&old(krnl).cpu_arr, ret.0),
        ({
            let before = old(krnl).cpu_arr.spec_index(ret.0).view();
            let after = final(krnl).cpu_arr.spec_index(ret.0).view();
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == Some(old(lctx).cpu_id())
            &&& after.locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret.2.view().token() }
            &&& after.being_killed()
            &&& after.killer_info() == old(krnl).thrd_mp.spec_index(victim_ptr).killer_info()
            &&& after.lock_state_u() == (LockStateU::WriteLocked { writer: old(lctx).cpu_id() })
            &&& ret.2.view().state() is WriteLock
            &&& ret.2.view().thread_id() == final(lctx).thread_id()
            &&& ret.2.view().token() == after.locking_thread()->Write_lock_id
        }),
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, victim_ptr);
        let killer_cpu = lctx.cpu_id();
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, killer_cpu);
        let remote_cpu_id = krnl.thrd_mp.spec_index(victim_ptr).view().state->RUNNING_cpu_id;
        thread_cpu_wf_thread_at(krnl.thrd_mp, krnl.cpu_arr, victim_ptr); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, remote_cpu_id);
    }
    let remote_cpu_id = {
        let victim = krnl.thrd_mp.borrow_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        match victim.state { ThreadState::RUNNING { cpu_id } => cpu_id, _ => 0 }
    };
    proof {
        let victim = krnl.thrd_mp.spec_index(victim_ptr).view();
        assert(index_valid(NUM_CPUS, remote_cpu_id) && krnl.cpu_arr.spec_index(remote_cpu_id).view().view().view().state is Running
            && krnl.cpu_arr.spec_index(remote_cpu_id).view().view().view().current_thrd == Some(victim_ptr)
            && krnl.cpu_arr.spec_index(remote_cpu_id).view().view().view().ctn_depth == victim.ctn_depth
            && krnl.cpu_arr.spec_index(remote_cpu_id).view().view().view().prc_depth == victim.prc_depth) by {
            process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, remote_cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, remote_cpu_id);
            process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr);
            process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, victim.owning_prc, victim_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, victim.owning_prc);
        };
        let cpu = krnl.cpu_arr.spec_index(remote_cpu_id).view();
        assert(!cpu.being_killed()) by {
            assert(cpu.being_killed() ==> cpu.wlocked_by_thread(lctx.thread_id())) by {
                thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, remote_cpu_id); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
            };
            reveal(LockedArray::typed_lock_map_aligned);
        };
        cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, remote_cpu_id);
    }
    let Tracked(cpu_lock_perm) = krnl.wlock_cpu(remote_cpu_id, Tracked(&mut *lctx)).unwrap();
    let default_cr3 = krnl.dflt_pt.borrow().cr3;
    let ghost locked = *krnl;
    let ghost killer_info = krnl.thrd_mp.spec_index(victim_ptr).killer_info()->Some_0;
    proof {
        assert(krnl.cpu_arr.inv() && krnl.cpu_arr.spec_index(remote_cpu_id).view().is_init()) by {
            cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), remote_cpu_id);
        };
        lctx.enter_kernel_view_release();
    }
    assert(krnl.cpu_arr.spec_index(remote_cpu_id).view().wlocked_by(&*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
    krnl.cpu_arr.mark_kill(remote_cpu_id, Tracked(&*lctx), Ghost(killer_info));
    proof {
        assert(typed_lock_maps_aligned(krnl, &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
        thread_objects_wf_at(locked.thrd_mp, victim_ptr); locked.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), victim_ptr);
        assert(kill_mark_running_victim_cpu_eof_transition_framing(locked, *krnl, remote_cpu_id, killer_info)) by { reveal(kill_mark_running_victim_cpu_eof_transition_framing); };
        kill_mark_running_victim_cpu_eof(locked, *krnl, victim_ptr, remote_cpu_id, killer_info);
    }
    (remote_cpu_id, default_cr3, Tracked(cpu_lock_perm))
}

/// Force the remote cpu `remote_cpu_id`, which runs the write-held marked thread `victim_ptr` and which this thread write-holds
/// with `cpu_lock_perm` and marked in an earlier section, from running to idle and kill the thread: the running-to-idle IPI and
/// the unmark open the section, the cpu loads the default page table with the default PCID, goes idle, and is released here.
pub(crate) fn kill_running_victim_cpu_to_idle(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId,
    default_cr3: PageTableRoot, Tracked(victim_lock_perm): Tracked<&LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(krnl).thrd_mp.dom().contains(victim_ptr),
        old(krnl).thrd_mp.spec_index(victim_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        old(krnl).thrd_mp.spec_index(victim_ptr).view().syscall_progress.view() is None,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
        victim_lock_perm.state() is WriteLock,
        victim_lock_perm.thread_id() == old(lctx).thread_id(),
        victim_lock_perm.token() == old(krnl).thrd_mp.spec_index(victim_ptr).locking_thread()->Write_lock_id,
        index_valid(NUM_CPUS, remote_cpu_id),
        index_valid(NUM_CPUS, old(lctx).cpu_id()),
        remote_cpu_id != old(lctx).cpu_id(),
        old(lctx).cpu_lock_map().dom() =~= set![old(lctx).cpu_id(), remote_cpu_id],
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), old(lctx).cpu_id(), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), remote_cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(remote_cpu_id).view().being_killed(),
        default_cr3 == old(krnl).dflt_pt.view().cr3,
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(remote_cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Cpu(remote_cpu_id)),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ({
            let victim = old(krnl).thrd_mp.spec_index(victim_ptr);
            let after = final(krnl).thrd_mp.spec_index(victim_ptr);
            let after_cpu = final(krnl).cpu_arr.spec_index(remote_cpu_id).value.view().view();
            &&& !(old(krnl).cpu_op.view().view()[remote_cpu_id as int] is InStep)
            &&& final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int] == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int]
            &&& *final(krnl) == (KernelK {
                cpu_arr: final(krnl).cpu_arr, cpu_hw_cr3_pcid: final(krnl).cpu_hw_cr3_pcid, cpu_op: final(krnl).cpu_op, cpu_trap_frame: final(krnl).cpu_trap_frame, thrd_mp: final(krnl).thrd_mp,
                cpu_fp: final(krnl).cpu_fp, ..*old(krnl)
            })
            &&& final(krnl).cpu_fp.view().view() == old(krnl).cpu_fp.view().view().update(remote_cpu_id as int, fp_init_state())
            &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(remote_cpu_id as int, CpuOpState::Idle)
            &&& final(krnl).cpu_trap_frame.view().view() == old(krnl).cpu_trap_frame.view().view().remove(remote_cpu_id)
            &&& forall|c: CpuId| #![trigger final(krnl).cpu_arr.spec_index(c)] index_valid(NUM_CPUS, c) && c != remote_cpu_id ==> final(krnl).cpu_arr.spec_index(c) == old(krnl).cpu_arr.spec_index(c)
            &&& final(krnl).cpu_arr.spec_index(remote_cpu_id).value.lock_state_u() is Unlocked
            &&& !final(krnl).cpu_arr.spec_index(remote_cpu_id).value.being_killed()
            &&& after_cpu.state is Idle
            &&& after_cpu.current_prc is None
            &&& after_cpu.current_thrd is None
            &&& after_cpu.current_pcid == KERNEL_DEFAULT_PCID
            &&& after_cpu.owning_ctn == old(krnl).cpu_arr.spec_index(remote_cpu_id).value.view().view().owning_ctn
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, victim_ptr)
            &&& after.view() == (Thread { state: ThreadState::KILLED, trap_frame: after.view().trap_frame, ..victim.view() })
            &&& after.view().trap_frame.view()
                == Some(if old(krnl).cpu_op.view().view()[remote_cpu_id as int] is User { old(krnl).cpu_regs.view().view()[remote_cpu_id as int] } else { old(krnl).cpu_trap_frame.view().view()[remote_cpu_id].value() })
            &&& after.locking_thread() == victim.locking_thread()
            &&& after.being_killed() == victim.being_killed()
            &&& final(krnl).thrd_mp.lock_id_by_key(victim_ptr) == old(krnl).thrd_mp.lock_id_by_key(victim_ptr)
        }),
{
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, victim_ptr);
        assert(!krnl.thrd_mp.spec_index(victim_ptr).view().prc_linkedlist_node.is_init()) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, victim_ptr); process_thread_wf_process_at(krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(victim_ptr).view().owning_prc, victim_ptr); };
        thread_cpu_wf_thread_at(krnl.thrd_mp, krnl.cpu_arr, victim_ptr);
        assert(krnl.cpu_arr.inv() && krnl.cpu_arr.spec_index(remote_cpu_id).view().is_init() && krnl.cpu_arr.spec_index(remote_cpu_id).view().view().wf()) by {
            cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), remote_cpu_id);
        };
        assert(krnl.cpu_hw_cr3_pcid[remote_cpu_id as int].owner_cpu() == remote_cpu_id) by { cpu_hw_cr3_pcid_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), remote_cpu_id); };
        assert(krnl.cpu_arr.spec_index(remote_cpu_id).view().view().kernel_call_perm() == Some(remote_cpu_id) && !(krnl.cpu_op.view().view()[remote_cpu_id as int] is InStep)) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, remote_cpu_id); };
        cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, remote_cpu_id); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, victim_ptr);
    }
    let ghost pre = *krnl;
    let ghost pre_lctx = *lctx;
    let ghost old_cpu_lock_id = krnl.cpu_arr.lock_id_by_index(remote_cpu_id);
    assert(page_ptr_valid(default_cr3)) by { krnl.default_pagetable_wf_implies_view_inv(); };
    let frame = krnl.cpu_arr.ipi_remote_running_to_idle(remote_cpu_id, default_cr3, &mut krnl.cpu_hw_cr3_pcid, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&mut *lctx),
        Tracked(&cpu_lock_perm), Tracked(krnl.cpu_regs.borrow()), Tracked(krnl.cpu_trap_frame.borrow_mut()), Tracked(krnl.cpu_fp.borrow_mut()));
    proof {
        lctx.update_lock_id(KernelObjId::Cpu(remote_cpu_id), old_cpu_lock_id, krnl.cpu_arr.lock_id_by_index(remote_cpu_id));
    }
    {
        let victim = krnl.thrd_mp.borrow_mut_typed(victim_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(victim_lock_perm));
        victim.running_to_killed(frame);
    }
    proof {
        assert(kill_cpu_to_idle_eof_transition_framing(pre, *krnl, victim_ptr, remote_cpu_id, default_cr3)) by { reveal(kill_cpu_to_idle_eof_transition_framing); };
        kill_cpu_to_idle_eof(pre, *krnl, victim_ptr, remote_cpu_id, default_cr3);
    }
    krnl.wunlock_cpu(remote_cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof { assert(lctx.cpu_lock_map() =~= pre_lctx.cpu_lock_map().remove(remote_cpu_id)); }
}
} // verus!
