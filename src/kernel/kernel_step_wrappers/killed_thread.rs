use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;

verus! {
/// Releasing descriptor `index`, the lowest holding an endpoint, of the write-held killed thread `thrd_ptr` projects to
/// `kernel_u_killed_thread_descriptor_dropped`, a killed-thread reclaim step, changes the projection, and changes no thread outside `thrd_ptr`'s container.
pub proof fn kernel_killed_thread_descriptor_dropped_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, index: EndpointIdx)
    requires
        index < MAX_NUM_ENDPOINT_DESCRIPTORS,
        *after == (KernelK { thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        before.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().len() == MAX_NUM_ENDPOINT_DESCRIPTORS,
        before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[index as int] == Some(edp_ptr),
        forall|j: int| #![trigger before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j]]
            0 <= j < index ==> before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()[j] is None,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { edp_descriptors: after.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == before.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().update(index as int, None),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        before.edp_mp.dom().contains(edp_ptr),
        before.edp_mp.spec_index(edp_ptr).locking_thread() is None,
        before.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().len() > 1,
        after.edp_mp.unchanged_except(&before.edp_mp, edp_ptr),
        after.edp_mp.spec_index(edp_ptr).view().queue.view() == before.edp_mp.spec_index(edp_ptr).view().queue.view(),
        after.edp_mp.spec_index(edp_ptr).view().queue_state == before.edp_mp.spec_index(edp_ptr).view().queue_state,
        after.edp_mp.spec_index(edp_ptr).view().owning_ctn == before.edp_mp.spec_index(edp_ptr).view().owning_ctn,
        after.edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == before.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().remove((thrd_ptr, index)),
        after.edp_mp.spec_index(edp_ptr).locking_thread() == before.edp_mp.spec_index(edp_ptr).locking_thread(),
        after.edp_mp.spec_index(edp_ptr).being_killed() == before.edp_mp.spec_index(edp_ptr).being_killed(),
    ensures
        kernel_u_killed_thread_reclaim_step(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        kernel_u_killed_thread_descriptor_dropped(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp[t]]
                pre.thrd_mp.dom().contains(t) && (!post.thrd_mp.dom().contains(t) || post.thrd_mp[t] != pre.thrd_mp[t]) ==> pre.thrd_mp[t].owning_ctn == before.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_descriptor_dropped_implies_u_step(before, after, thrd_ptr, edp_ptr, index);
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr); kernel_endpoint_projection_at(before, edp_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let thread = pre.thrd_mp[thrd_ptr];
    assert_sets_equal!(pre.thrd_mp.dom().filter(|t: RwLockThreadPtr| post.thrd_mp[t] != pre.thrd_mp[t]), set![thrd_ptr]);
    assert_sets_equal!(Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| post.thrd_mp[thrd_ptr].edp_descriptors[j] != thread.edp_descriptors[j]), set![index as int]);
    reveal(kernel_u_killed_thread_descriptor_dropped);
}

/// Waking `caller_ptr`, the unlocked caller of the write-held killed thread `thrd_ptr` waiting for its reply in the same
/// container, projects to `kernel_u_killed_thread_caller_woken`, a killed-thread reclaim step, changes the projection, and changes no thread outside that
/// container.
pub proof fn kernel_killed_thread_caller_woken_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        after.inv(),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.dom().contains(caller_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        before.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        before.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        before.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        before.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        before.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        before.thrd_mp.spec_index(caller_ptr).view().owning_ctn == before.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        *after == (KernelK { thrd_mp: after.thrd_mp, sched_mp: after.sched_mp, ..*before }),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)]
            before.thrd_mp.dom().contains(t) && t != thrd_ptr && t != caller_ptr ==> after.thrd_mp.spec_index(t) == before.thrd_mp.spec_index(t),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        after.thrd_mp.spec_index(caller_ptr).view() == (Thread {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(before.thrd_mp.spec_index(caller_ptr).view().state)),
            sched_linkedlist_node: after.thrd_mp.spec_index(caller_ptr).view().sched_linkedlist_node, ..before.thrd_mp.spec_index(caller_ptr).view()
        }),
        after.thrd_mp.spec_index(caller_ptr).locking_thread() == before.thrd_mp.spec_index(caller_ptr).locking_thread(),
        after.thrd_mp.spec_index(caller_ptr).being_killed() == before.thrd_mp.spec_index(caller_ptr).being_killed(),
        after.sched_mp.dom() == before.sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == if s == before.ctn_mp.spec_index(before.thrd_mp.spec_index(caller_ptr).view().owning_ctn).view_rodata().view().sched_ptr {
                scheduler_shards_of(before.sched_mp.spec_index(s)).update(cpu_id as int, scheduler_shards_of(before.sched_mp.spec_index(s))[cpu_id as int].push(caller_ptr))
            } else { scheduler_shards_of(before.sched_mp.spec_index(s)) },
    ensures
        kernel_u_killed_thread_reclaim_step(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        kernel_u_killed_thread_caller_woken(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp[t]]
                pre.thrd_mp.dom().contains(t) && (!post.thrd_mp.dom().contains(t) || post.thrd_mp[t] != pre.thrd_mp[t]) ==> pre.thrd_mp[t].owning_ctn == before.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_caller_woken_implies_u_step(before, after, cpu_id, thrd_ptr, caller_ptr, callee_exited_result(before.thrd_mp.spec_index(caller_ptr).view().state));
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(before, caller_ptr); kernel_thread_projection_at(after, caller_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_sets_equal!(pre.thrd_mp.dom().filter(|t: RwLockThreadPtr| pre.thrd_mp[t].state is WAITING_REPLY && post.thrd_mp[t].state is SCHEDULED), set![caller_ptr]);
    reveal(kernel_u_killed_thread_caller_woken);
}

/// Taking over `caller_ptr`, the unlocked dangling thread of the killed caller of the write-held killed thread `thrd_ptr`
/// in the same container, projects to `kernel_u_killed_thread_dangling_caller_taken_over`, a killed-thread reclaim step, changes the projection, and changes no thread
/// outside that container.
pub proof fn kernel_killed_thread_dangling_caller_taken_over_implies_u_step(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, cpu_id: CpuId)
    requires
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.dom().contains(caller_ptr),
        thrd_ptr != caller_ptr,
        before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED,
        before.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        before.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        before.thrd_mp.spec_index(caller_ptr).view().state is DANGLING,
        before.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        before.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        before.thrd_mp.spec_index(caller_ptr).view().owning_ctn == before.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
        *after == (KernelK { thrd_mp: after.thrd_mp, ..*before }),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)]
            before.thrd_mp.dom().contains(t) && t != thrd_ptr && t != caller_ptr ==> after.thrd_mp.spec_index(t) == before.thrd_mp.spec_index(t),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { caller: None, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        after.thrd_mp.spec_index(caller_ptr).view() == (Thread { state: ThreadState::KILLED, callee: None, ..before.thrd_mp.spec_index(caller_ptr).view() }),
        after.thrd_mp.spec_index(caller_ptr).wlocked_by_thread(cpu_id),
        after.thrd_mp.spec_index(caller_ptr).being_killed() == before.thrd_mp.spec_index(caller_ptr).being_killed(),
    ensures
        kernel_u_killed_thread_reclaim_step(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        kernel_u_killed_thread_dangling_caller_taken_over(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp[t]]
                pre.thrd_mp.dom().contains(t) && (!post.thrd_mp.dom().contains(t) || post.thrd_mp[t] != pre.thrd_mp[t]) ==> pre.thrd_mp[t].owning_ctn == before.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_dangling_caller_taken_over_implies_u_step(before, after, thrd_ptr, caller_ptr, None, cpu_id);
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(before, caller_ptr); kernel_thread_projection_at(after, caller_ptr);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_sets_equal!(pre.thrd_mp.dom().filter(|t: RwLockThreadPtr| pre.thrd_mp[t].state is DANGLING && post.thrd_mp[t].state is KILLED), set![caller_ptr]);
    reveal(kernel_u_killed_thread_dangling_caller_taken_over);
}

/// A callee taking over its dangling caller `dangling_ptr` drops its caller link and turns the write-locked dangling thread into a
/// killed thread without a callee; the write-held `endpoint`, if any, is released.
pub proof fn kernel_dangling_caller_taken_over_implies_u_step(
    before: &KernelK, after: &KernelK, callee_ptr: RwLockThreadPtr, dangling_ptr: RwLockThreadPtr, endpoint: Option<RwLockEndpointPtr>, cpu_id: CpuId,
)
    requires
        before.thrd_mp.dom().contains(callee_ptr),
        before.thrd_mp.dom().contains(dangling_ptr),
        callee_ptr != dangling_ptr,
        *after == (KernelK { thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, ..*before }),
        !(before.thrd_mp.spec_index(dangling_ptr).view().state is RUNNING),
        match endpoint {
            Some(e) => before.edp_mp.dom().contains(e) && after.edp_mp.unchanged_except(&before.edp_mp, e) && wunlock_ensures(before.edp_mp.spec_index(e), after.edp_mp.spec_index(e)),
            None => after.edp_mp == before.edp_mp,
        },
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)]
            before.thrd_mp.dom().contains(t) && t != callee_ptr && t != dangling_ptr ==> after.thrd_mp.spec_index(t) == before.thrd_mp.spec_index(t),
        after.thrd_mp.spec_index(callee_ptr).view() == (Thread { caller: None, ..before.thrd_mp.spec_index(callee_ptr).view() }),
        after.thrd_mp.spec_index(callee_ptr).locking_thread() == before.thrd_mp.spec_index(callee_ptr).locking_thread(),
        after.thrd_mp.spec_index(callee_ptr).being_killed() == before.thrd_mp.spec_index(callee_ptr).being_killed(),
        after.thrd_mp.spec_index(dangling_ptr).view() == (Thread { state: ThreadState::KILLED, callee: None, ..before.thrd_mp.spec_index(dangling_ptr).view() }),
        after.thrd_mp.spec_index(dangling_ptr).wlocked_by_thread(cpu_id),
        after.thrd_mp.spec_index(dangling_ptr).being_killed() == before.thrd_mp.spec_index(dangling_ptr).being_killed(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                thrd_mp: pre.thrd_mp.insert(callee_ptr, ThreadU { caller: None, ..pre.thrd_mp[callee_ptr] }) .insert(dangling_ptr,
                    ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[dangling_ptr] }),
                edp_mp: match endpoint { Some(e) => pre.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..pre.edp_mp[e] }), None => pre.edp_mp },
                ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(callee_ptr, ThreadU { caller: None, ..pre.thrd_mp[callee_ptr] })
        .insert(dangling_ptr, ThreadU { state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[dangling_ptr] }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
    });
    assert_maps_equal!(post.edp_mp, match endpoint { Some(e) => pre.edp_mp.insert(e, EndpointU { lock_state: LockStateU::Unlocked, ..pre.edp_mp[e] }), None => pre.edp_mp }, e => {
        if before.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_container_maps_unchanged_implies_u_container_map(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
}

/// Releasing a held cpu and its running thread changes only their lock modes and the cpu's running state.
pub proof fn kernel_cpu_and_thread_unlocked_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        before.thrd_mp.dom().contains(thrd_ptr),
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, thrd_mp: after.thrd_mp, ..*before }),
        after.cpu_arr.entries_unchanged_except(&before.cpu_arr, cpu_id),
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> after.cpu_op.view().view()[i as int] == before.cpu_op.view().view()[i as int],
        (after.cpu_op.view().view()[cpu_id as int] is User) == (before.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(before.thrd_mp, before.cpu_arr),
        after.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        after.cpu_arr.spec_index(cpu_id).value.being_killed() == before.cpu_arr.spec_index(cpu_id).value.being_killed(),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        kernel_cpu_process_thread_nonlock_fields_unchanged(before, after),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_arr[cpu_id as int] }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thrd_mp[thrd_ptr] }),
                ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thrd_mp[thrd_ptr] }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
        thread_cpu_wf_thread_at(before.thrd_mp, before.cpu_arr, t);
    });
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    });
    kernel_container_maps_unchanged_implies_u_container_map(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Reclaiming a killed dangling thread that holds no descriptor projects to `kernel_u_dangling_thread_reclaimed`, a killed-thread reclaim step, where no
/// process lists the thread because every listed thread stays in `after`, and changes or removes no thread outside its
/// container.
pub proof fn kernel_dangling_thread_reclaimed_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, dangling_ptr: RwLockThreadPtr, killer_prc_ptr: Option<RwLockProcessPtr>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        ({
            let current = before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd;
            current is Some && before.thrd_mp.dom().contains(current->Some_0) && before.thrd_mp.spec_index(current->Some_0).view().syscall_progress.view() is Some
                && before.thrd_mp.spec_index(current->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
                ==> before.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some && killer_prc_ptr == before.cpu_arr.spec_index(cpu_id).view().view().view().current_prc
        }),
        killer_prc_ptr matches Some(killer_prc_ptr) ==> {
            &&& before.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(killer_prc_ptr)
            &&& before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is Some
            &&& before.thrd_mp.dom().contains(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0)
            &&& before.thrd_mp.spec_index(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view() is Some
            &&& before.thrd_mp.spec_index(before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0).view().syscall_progress.view()->Some_0 is KillProcess
            &&& before.prc_mp.spec_index(killer_prc_ptr).wlocked_by_thread(cpu_id)
            &&& before.ctn_mp.dom().contains(before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn)
        },
        kernel_dangling_thread_reclaimed_fields(before, after, dangling_ptr, killer_prc_ptr),
        before.thrd_mp.spec_index(dangling_ptr).wlocked_by_thread(cpu_id),
        process_thread_wf(after.prc_mp, after.thrd_mp),
        forall|j: int| #![trigger before.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view()[j]]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> before.thrd_mp.spec_index(dangling_ptr).view().edp_descriptors.view()[j] is None,
    ensures
        kernel_u_killed_thread_reclaim_step(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        kernel_u_dangling_thread_reclaimed(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id)
            || kernel_u_dangling_thread_reclaimed_refunding_killer_process(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu_id),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            forall|t: RwLockThreadPtr| #![trigger pre.thrd_mp[t]]
                pre.thrd_mp.dom().contains(t) && (!post.thrd_mp.dom().contains(t) || post.thrd_mp[t] != pre.thrd_mp[t]) ==> pre.thrd_mp[t].owning_ctn == before.thrd_mp.spec_index(dangling_ptr).view().owning_ctn
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    reveal(kernel_dangling_thread_reclaimed_fields);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_sets_equal!(pre.thrd_mp.dom().difference(post.thrd_mp.dom()), set![dangling_ptr]);
    kernel_thread_projection_at(before, dangling_ptr);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.remove(dangling_ptr), t => {
        if after.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
    });
    let dangling = pre.thrd_mp[dangling_ptr];
    let to_killer_process = killer_prc_ptr is Some && before.ctn_mp.spec_index(before.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(dangling_ptr);
    if to_killer_process {
        assert_maps_equal!(post.ctn_mp, Map::new(pre.ctn_mp.dom(), |c: RwLockContainerPtr| {
            let container = pre.ctn_mp[c];
            ContainerU {
                owned_thrds: if c == dangling.owning_ctn { container.owned_thrds.remove(dangling_ptr) } else { container.owned_thrds },
                ..container
            }
        }), c => {
            if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
        });
    } else {
        assert_maps_equal!(post.ctn_mp, Map::new(pre.ctn_mp.dom(), |c: RwLockContainerPtr| {
            let container = pre.ctn_mp[c];
            ContainerU {
                owned_thrds: if c == dangling.owning_ctn { container.owned_thrds.remove(dangling_ptr) } else { container.owned_thrds },
                quota_4k: if container.owned_pgs.contains(dangling_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k }, ..container
            }
        }), c => {
            if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
        });
    }
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after);
    if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr->Some_0;
        kernel_cpu_projection_at(before, cpu_id); kernel_process_projection_at(before, killer_prc_ptr); kernel_process_projection_at(after, killer_prc_ptr);
        kernel_thread_projection_at(before, before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0);
        kernel_container_projection_at(before, before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn);
        assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(killer_prc_ptr, ProcessU { quota_4k: (pre.prc_mp[killer_prc_ptr].quota_4k + 1) as usize, ..pre.prc_mp[killer_prc_ptr] }), p => {
            if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); }
        });
    } else { kernel_process_maps_unchanged_implies_u_process_map(before, after); }
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
    if to_killer_process {
        assert(kernel_u_dangling_thread_reclaimed_refunding_killer_process(pre, post, cpu_id)) by { reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process); reveal(kernel_k_to_kernel_u); reveal(process_thread_wf); };
    } else {
        assert(kernel_u_dangling_thread_reclaimed(pre, post, cpu_id)) by { reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_k_to_kernel_u); reveal(process_thread_wf); };
    }
    assert(kernel_u_killed_thread_reclaim_step(pre, post, cpu_id)) by {
        kernel_cpu_projection_at(before, cpu_id);
        let current = before.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd;
        if current is Some && before.thrd_mp.dom().contains(current->Some_0) {
            kernel_thread_projection_at(before, current->Some_0);
        }
        if let Some(killer_prc_ptr) = killer_prc_ptr {
            kernel_process_projection_at(before, killer_prc_ptr);
            let owner = before.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn;
            kernel_container_projection_at(before, owner);
        }
    };
}

/// The lock mode, kill mark, and owning container of process `ptr` in the user projection, without unfolding the rest
/// of its entry.
pub broadcast proof fn kernel_process_lock_state_projection_at(krnl: &KernelK, ptr: RwLockProcessPtr)
    requires krnl.prc_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).prc_mp.dom().contains(ptr),
        (#[trigger] kernel_k_to_kernel_u(*krnl).prc_mp[ptr]).lock_state == krnl.prc_mp.spec_index(ptr).lock_state_u(),
        kernel_k_to_kernel_u(*krnl).prc_mp[ptr].being_killed == krnl.prc_mp.spec_index(ptr).being_killed(),
        kernel_k_to_kernel_u(*krnl).prc_mp[ptr].owning_ctn == krnl.prc_mp.spec_index(ptr).view_rodata().view().owning_ctn,
        kernel_k_to_kernel_u(*krnl).prc_mp[ptr].depth == krnl.prc_mp.spec_index(ptr).view_rodata().view().depth,
{ kernel_process_projection_at(krnl, ptr); }

/// The lock mode and upper tree of container `ptr` in the user projection, without unfolding the rest of its entry.
pub broadcast proof fn kernel_container_lock_state_projection_at(krnl: &KernelK, ptr: RwLockContainerPtr)
    requires krnl.ctn_mp.dom().contains(ptr),
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(ptr),
        (#[trigger] kernel_k_to_kernel_u(*krnl).ctn_mp[ptr]).lock_state == krnl.ctn_mp.spec_index(ptr).lock_state_u(),
        kernel_k_to_kernel_u(*krnl).ctn_mp[ptr].uppertree_seq == krnl.ctn_mp.spec_index(ptr).view().uppertree_seq.view(),
{ kernel_container_projection_at(krnl, ptr); }

/// K states agreeing on the lock modes, kill marks, and owning containers of `processes` and on the lock modes and upper
/// trees of `containers` project to user states agreeing on them.
pub proof fn kernel_process_container_lock_states_equal_implies_projected_lock_states_equal(a: &KernelK, b: &KernelK, processes: Set<RwLockProcessPtr>, containers: Set<RwLockContainerPtr>)
    requires
        forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
            &&& a.prc_mp.dom().contains(p)
            &&& b.prc_mp.dom().contains(p)
            &&& a.prc_mp.spec_index(p).locking_thread() == b.prc_mp.spec_index(p).locking_thread()
            &&& a.prc_mp.spec_index(p).being_killed() == b.prc_mp.spec_index(p).being_killed()
            &&& a.prc_mp.spec_index(p).view_rodata().view().owning_ctn == b.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& a.prc_mp.spec_index(p).view_rodata().view().depth == b.prc_mp.spec_index(p).view_rodata().view().depth
        },
        forall|c: RwLockContainerPtr| #![trigger containers.contains(c)] containers.contains(c) ==> {
            &&& a.ctn_mp.dom().contains(c)
            &&& b.ctn_mp.dom().contains(c)
            &&& a.ctn_mp.spec_index(c).locking_thread() == b.ctn_mp.spec_index(c).locking_thread()
            &&& a.ctn_mp.spec_index(c).view().uppertree_seq == b.ctn_mp.spec_index(c).view().uppertree_seq
        },
    ensures
        forall|p: RwLockProcessPtr| #![trigger processes.contains(p)] processes.contains(p) ==> {
            &&& kernel_k_to_kernel_u(*a).prc_mp.dom().contains(p)
            &&& kernel_k_to_kernel_u(*a).prc_mp[p].lock_state == kernel_k_to_kernel_u(*b).prc_mp[p].lock_state
            &&& kernel_k_to_kernel_u(*a).prc_mp[p].being_killed == kernel_k_to_kernel_u(*b).prc_mp[p].being_killed
            &&& kernel_k_to_kernel_u(*a).prc_mp[p].owning_ctn == kernel_k_to_kernel_u(*b).prc_mp[p].owning_ctn
            &&& kernel_k_to_kernel_u(*a).prc_mp[p].depth == kernel_k_to_kernel_u(*b).prc_mp[p].depth
        },
        forall|c: RwLockContainerPtr| #![trigger containers.contains(c)] containers.contains(c) ==> {
            &&& kernel_k_to_kernel_u(*a).ctn_mp.dom().contains(c)
            &&& kernel_k_to_kernel_u(*a).ctn_mp[c].lock_state == kernel_k_to_kernel_u(*b).ctn_mp[c].lock_state
            &&& kernel_k_to_kernel_u(*a).ctn_mp[c].uppertree_seq == kernel_k_to_kernel_u(*b).ctn_mp[c].uppertree_seq
        },
{ broadcast use kernel_process_lock_state_projection_at, kernel_container_lock_state_projection_at; }
} // verus!
