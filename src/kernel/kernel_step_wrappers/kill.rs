// Module group: `kill`, `kill_victim_caller_cut`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

// ---- kill.rs ----
verus! {
/// Write-locking and marking the unmarked process `prc_ptr` changes only its lock mode, kill mark, and K-only state.
pub proof fn kernel_process_locked_and_marked_implies_u_step(before: &KernelK, after: &KernelK, prc_ptr: RwLockProcessPtr, cpu_id: CpuId)
    requires
        *after == (KernelK { prc_mp: after.prc_mp, ..*before }),
        before.prc_mp.dom().contains(prc_ptr),
        after.prc_mp.unchanged_except(&before.prc_mp, prc_ptr),
        after.prc_mp.spec_index(prc_ptr).view() == (Process { state: after.prc_mp.spec_index(prc_ptr).view().state, ..before.prc_mp.spec_index(prc_ptr).view() }),
        after.prc_mp.spec_index(prc_ptr).view_rodata() == before.prc_mp.spec_index(prc_ptr).view_rodata(),
        after.prc_mp.spec_index(prc_ptr).view_ghost() == before.prc_mp.spec_index(prc_ptr).view_ghost(),
        after.prc_mp.spec_index(prc_ptr).wlocked_by_thread(cpu_id),
        after.prc_mp.spec_index(prc_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).prc_mp.dom().contains(prc_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.prc_mp[prc_ptr] }), ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.prc_mp[prc_ptr] }), p => {
        if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_container_maps_unchanged_implies_u_container_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Write-locking and marking the unmarked thread `thrd_ptr` changes only its lock mode and kill mark, and changes the
/// projection.
pub proof fn kernel_thread_locked_and_marked_implies_u_step(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr, cpu_id: CpuId)
    requires
        *after == (KernelK { thrd_mp: after.thrd_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == before.thrd_mp.spec_index(thrd_ptr).view(),
        after.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        !before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.thrd_mp[thrd_ptr] }), ..pre
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.thrd_mp[thrd_ptr] }), t => {
        if t != thrd_ptr && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); } else {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_container_maps_unchanged_implies_u_container_map(before, after);
    kernel_process_maps_unchanged_implies_u_process_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// The thread `thrd_ptr` leaving the process `prc_ptr`, which absorbs its quota, changes only that process's
/// threads and quota and that thread's state and quota, whatever proof-only state other threads carry; a changed state changes
/// the projection.
pub proof fn kernel_thread_left_process_implies_u_step(before: &KernelK, after: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        *after == (KernelK { prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, ..*before }),
        before.prc_mp.dom().contains(prc_ptr),
        before.thrd_mp.dom().contains(thrd_ptr),
        after.prc_mp.unchanged_except(&before.prc_mp, prc_ptr),
        after.prc_mp.spec_index(prc_ptr).view() == (Process {
            quota_4k: (before.prc_mp.spec_index(prc_ptr).view().quota_4k + before.thrd_mp.spec_index(thrd_ptr).view().quota_4k) as usize,
            quota_2m: (before.prc_mp.spec_index(prc_ptr).view().quota_2m + before.thrd_mp.spec_index(thrd_ptr).view().quota_2m) as usize,
            quota_1g: (before.prc_mp.spec_index(prc_ptr).view().quota_1g + before.thrd_mp.spec_index(thrd_ptr).view().quota_1g) as usize,
            owned_thrds: after.prc_mp.spec_index(prc_ptr).view().owned_thrds, ..before.prc_mp.spec_index(prc_ptr).view()
        }),
        after.prc_mp.spec_index(prc_ptr).view().owned_thrds.view() == before.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().remove_value(thrd_ptr),
        after.prc_mp.spec_index(prc_ptr).view_rodata() == before.prc_mp.spec_index(prc_ptr).view_rodata(),
        after.prc_mp.spec_index(prc_ptr).view_ghost() == before.prc_mp.spec_index(prc_ptr).view_ghost(),
        after.prc_mp.spec_index(prc_ptr).locking_thread() == before.prc_mp.spec_index(prc_ptr).locking_thread(),
        after.prc_mp.spec_index(prc_ptr).being_killed() == before.prc_mp.spec_index(prc_ptr).being_killed(),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        !(before.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING),
        !(after.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING),
        (after.thrd_mp.spec_index(thrd_ptr).view().state is KILLED) == (before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
        (after.thrd_mp.spec_index(thrd_ptr).view().state is ZOMBIE) == (before.thrd_mp.spec_index(thrd_ptr).view().state is ZOMBIE),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) && t != thrd_ptr ==> {
            &&& after.thrd_mp.spec_index(t).view() == before.thrd_mp.spec_index(t).view()
            &&& after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread()
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
        },
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            state: after.thrd_mp.spec_index(thrd_ptr).view().state, quota_4k: 0, quota_2m: 0, quota_1g: 0,
            prc_linkedlist_node: after.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).prc_mp.dom().contains(prc_ptr),
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let process = pre.prc_mp[prc_ptr];
            let thread = pre.thrd_mp[thrd_ptr];
            kernel_k_to_kernel_u(*after) == (KernelU {
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
                    quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: after.thrd_mp.spec_index(thrd_ptr).view().state, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }),
                ..pre
            })
        }),
        after.thrd_mp.spec_index(thrd_ptr).view().state != before.thrd_mp.spec_index(thrd_ptr).view().state ==> {
            &&& kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after)
        },
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_process_projection_at(before, prc_ptr); kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr);
    kernel_thread_left_process_implies_u_process_map(before, after, prc_ptr, thrd_ptr); kernel_thread_left_process_implies_u_thread_map(before, after, thrd_ptr);
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); } });
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp, c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
    });
    assert_maps_equal!(post.edp_mp, pre.edp_mp, e => {
        if before.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
    });
}

/// The thread `thrd_ptr` leaving the process `prc_ptr`, which absorbs its quota, changes only that process's threads and
/// quota in the process map projection.
proof fn kernel_thread_left_process_implies_u_process_map(before: &KernelK, after: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        after.pt_mp == before.pt_mp,
        after.pt_lower == before.pt_lower,
        after.it_mp == before.it_mp,
        before.prc_mp.dom().contains(prc_ptr),
        before.thrd_mp.dom().contains(thrd_ptr),
        after.prc_mp.unchanged_except(&before.prc_mp, prc_ptr),
        after.prc_mp.spec_index(prc_ptr).view() == (Process {
            quota_4k: (before.prc_mp.spec_index(prc_ptr).view().quota_4k + before.thrd_mp.spec_index(thrd_ptr).view().quota_4k) as usize,
            quota_2m: (before.prc_mp.spec_index(prc_ptr).view().quota_2m + before.thrd_mp.spec_index(thrd_ptr).view().quota_2m) as usize,
            quota_1g: (before.prc_mp.spec_index(prc_ptr).view().quota_1g + before.thrd_mp.spec_index(thrd_ptr).view().quota_1g) as usize,
            owned_thrds: after.prc_mp.spec_index(prc_ptr).view().owned_thrds, ..before.prc_mp.spec_index(prc_ptr).view()
        }),
        after.prc_mp.spec_index(prc_ptr).view().owned_thrds.view() == before.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().remove_value(thrd_ptr),
        after.prc_mp.spec_index(prc_ptr).view_rodata() == before.prc_mp.spec_index(prc_ptr).view_rodata(),
        after.prc_mp.spec_index(prc_ptr).view_ghost() == before.prc_mp.spec_index(prc_ptr).view_ghost(),
        after.prc_mp.spec_index(prc_ptr).locking_thread() == before.prc_mp.spec_index(prc_ptr).locking_thread(),
        after.prc_mp.spec_index(prc_ptr).being_killed() == before.prc_mp.spec_index(prc_ptr).being_killed(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let process = pre.prc_mp[prc_ptr];
            let thread = pre.thrd_mp[thrd_ptr];
            kernel_k_to_kernel_u(*after).prc_mp == pre.prc_mp.insert(prc_ptr, ProcessU {
                owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
                quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_process_projection_at(before, prc_ptr); kernel_thread_projection_at(before, thrd_ptr);
    let process = pre.prc_mp[prc_ptr];
    let thread = pre.thrd_mp[thrd_ptr];
    assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(prc_ptr, ProcessU {
        owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
        quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
    }), p => {
        if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); }
    });
}

/// The thread `thrd_ptr` leaving its process, with its quota moved out and only its state otherwise changed, changes only
/// that thread's state and quota in the thread map projection.
proof fn kernel_thread_left_process_implies_u_thread_map(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        before.thrd_mp.dom().contains(thrd_ptr),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_fp.view().view() == before.cpu_fp.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        !(before.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING),
        !(after.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING),
        (after.thrd_mp.spec_index(thrd_ptr).view().state is KILLED) == (before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
        (after.thrd_mp.spec_index(thrd_ptr).view().state is ZOMBIE) == (before.thrd_mp.spec_index(thrd_ptr).view().state is ZOMBIE),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) && t != thrd_ptr ==> {
            &&& after.thrd_mp.spec_index(t).view() == before.thrd_mp.spec_index(t).view()
            &&& after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread()
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
        },
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            state: after.thrd_mp.spec_index(thrd_ptr).view().state, quota_4k: 0, quota_2m: 0, quota_1g: 0,
            prc_linkedlist_node: after.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).thrd_mp == pre.thrd_mp.insert(thrd_ptr, ThreadU {
                state: after.thrd_mp.spec_index(thrd_ptr).view().state, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..pre.thrd_mp[thrd_ptr]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, thrd_ptr);
    let thread = pre.thrd_mp[thrd_ptr];
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: after.thrd_mp.spec_index(thrd_ptr).view().state, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
    });
}

/// The scheduled thread `thrd_ptr` leaving shard `shard` of its container's scheduler `sched_ptr` and becoming
/// killed changes only that shard and the thread's state and error code, and changes the projection.
pub proof fn kernel_scheduled_thread_killed_implies_u_step(
    before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, sched_ptr: RwLockSchedulerPtr, shard: CpuId,
)
    requires
        index_valid(NUM_CPUS, shard),
        container_scheduler_wf(before.ctn_mp, before.sched_mp),
        *after == (KernelK { sched_mp: after.sched_mp, thrd_mp: after.thrd_mp, ..*before }),
        before.ctn_mp.dom().contains(ctn_ptr),
        before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr == sched_ptr,
        after.sched_mp.unchanged_except(&before.sched_mp, sched_ptr),
        scheduler_shards_of(after.sched_mp.spec_index(sched_ptr)) == scheduler_shards_of(before.sched_mp.spec_index(sched_ptr)).update(shard as int, scheduler_shards_of(before.sched_mp.spec_index(sched_ptr))[shard as int].remove_value(thrd_ptr)),
        before.thrd_mp.dom().contains(thrd_ptr),
        !(before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
        !(before.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            state: ThreadState::KILLED, pending_ret: None, sched_linkedlist_node: after.thrd_mp.spec_index(thrd_ptr).view().sched_linkedlist_node, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).ctn_mp.dom().contains(ctn_ptr),
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let container = pre.ctn_mp[ctn_ptr];
            kernel_k_to_kernel_u(*after) == (KernelU {
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU {
                    run_queues: container.run_queues.update(shard as int, container.run_queues[shard as int].remove_value(thrd_ptr)), ..container
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, pending_ret: None, fp: None, ..pre.thrd_mp.spec_index(thrd_ptr) }),
                ..pre
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_container_projection_at(before, ctn_ptr); kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr);
    let container = pre.ctn_mp[ctn_ptr];
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(ctn_ptr, ContainerU {
        run_queues: container.run_queues.update(shard as int, container.run_queues[shard as int].remove_value(thrd_ptr)), ..container
    }), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c);
            if c != ctn_ptr { container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, c); container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, ctn_ptr); }
        }
    });
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, pending_ret: None, fp: None, ..pre.thrd_mp[thrd_ptr] }), t => {
        if t != thrd_ptr && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); } else {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// The thread `thrd_ptr` leaving the queue of the endpoint `edp_ptr` it waits on and becoming killed changes only
/// that queue and the thread's state and blocking endpoint, and changes the projection.
pub proof fn kernel_endpoint_waiter_killed_implies_u_step(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr)
    requires
        *after == (KernelK { edp_mp: after.edp_mp, thrd_mp: after.thrd_mp, ..*before }),
        before.edp_mp.dom().contains(edp_ptr),
        after.edp_mp.unchanged_except(&before.edp_mp, edp_ptr),
        after.edp_mp.spec_index(edp_ptr).view().queue.view() == before.edp_mp.spec_index(edp_ptr).view().queue.view().remove_value(thrd_ptr),
        after.edp_mp.spec_index(edp_ptr).view().queue_state == before.edp_mp.spec_index(edp_ptr).view().queue_state,
        after.edp_mp.spec_index(edp_ptr).view().owning_thrds.view() == before.edp_mp.spec_index(edp_ptr).view().owning_thrds.view(),
        after.edp_mp.spec_index(edp_ptr).view().owning_ctn == before.edp_mp.spec_index(edp_ptr).view().owning_ctn,
        after.edp_mp.spec_index(edp_ptr).locking_thread() == before.edp_mp.spec_index(edp_ptr).locking_thread(),
        after.edp_mp.spec_index(edp_ptr).being_killed() == before.edp_mp.spec_index(edp_ptr).being_killed(),
        before.thrd_mp.dom().contains(thrd_ptr),
        !(before.thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
        !(before.thrd_mp.spec_index(thrd_ptr).view().state is RUNNING),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            state: ThreadState::KILLED, blocking_edp_ptr: None, blocking_edp_idx: None,
            edp_linkedlist_node: after.thrd_mp.spec_index(thrd_ptr).view().edp_linkedlist_node, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).edp_mp.dom().contains(edp_ptr),
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                edp_mp: pre.edp_mp.insert(edp_ptr, EndpointU { queue: pre.edp_mp[edp_ptr].queue.remove_value(thrd_ptr), ..pre.edp_mp[edp_ptr] }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, blocking_edp_ptr: None, fp: None, ..pre.thrd_mp.spec_index(thrd_ptr) }),
                ..pre
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_endpoint_projection_at(before, edp_ptr); kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr);
    assert_maps_equal!(post.edp_mp, pre.edp_mp.insert(edp_ptr, EndpointU { queue: pre.edp_mp[edp_ptr].queue.remove_value(thrd_ptr), ..pre.edp_mp[edp_ptr] }), e => {
        if before.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); }
    });
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, blocking_edp_ptr: None, fp: None, ..pre.thrd_mp[thrd_ptr] }), t => {
        if t != thrd_ptr && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); } else {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_container_maps_unchanged_implies_u_container_map(before, after);
    kernel_process_maps_unchanged_implies_u_process_map(before, after);
}

/// Write-locking the unmarked remote cpu `remote_cpu_id` for cpu `cpu_id` and marking it, with nothing else changed, changes
/// only that cpu's lock state and mark in the projection.
pub proof fn kernel_remote_cpu_wlocked_and_marked_implies_u_step(before: &KernelK, after: &KernelK, remote_cpu_id: CpuId, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, remote_cpu_id),
        *after == (KernelK { cpu_arr: after.cpu_arr, ..*before }),
        after.cpu_arr.unchanged_except(&before.cpu_arr, remote_cpu_id),
        !before.cpu_arr.spec_index(remote_cpu_id).value.being_killed(),
        after.cpu_arr.spec_index(remote_cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        after.cpu_arr.spec_index(remote_cpu_id).value.being_killed(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                cpu_arr: pre.cpu_arr.update(remote_cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.cpu_arr[remote_cpu_id as int] }),
                ..pre
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(remote_cpu_id as int,
        CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.cpu_arr[remote_cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
    kernel_cpu_projection_at(before, remote_cpu_id); kernel_cpu_projection_at(after, remote_cpu_id);
    kernel_container_maps_unchanged_implies_u_container_map(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Forcing the remote cpu `remote_cpu_id` running the thread `thrd_ptr`, write-held for cpu `cpu_id` and marked, from running to
/// idle leaves it without a process or thread, unmarked and unlocked, and kills the thread, and changes the projection; the cpu,
/// now on the default PCID, shows nothing under another PCID marked for a flush.
pub proof fn kernel_running_thread_cpu_to_idle_implies_u_step(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr, remote_cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, remote_cpu_id),
        *after == (KernelK {
            cpu_arr: after.cpu_arr, cpu_hw_cr3_pcid: after.cpu_hw_cr3_pcid, cpu_op: after.cpu_op, cpu_trap_frame: after.cpu_trap_frame, thrd_mp: after.thrd_mp, cpu_fp: after.cpu_fp, ..*before
        }),
        before.cpu_op.view().view().len() == NUM_CPUS,
        after.cpu_op.view().view() == before.cpu_op.view().view().update(remote_cpu_id as int, CpuOpState::Idle),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view().remove(remote_cpu_id),
        after.cpu_fp.view().view() == before.cpu_fp.view().view().update(remote_cpu_id as int, fp_init_state()),
        thread_cpu_wf(before.thrd_mp, before.cpu_arr),
        forall|c: CpuId| #![trigger after.cpu_arr.spec_index(c)] index_valid(NUM_CPUS, c) && c != remote_cpu_id ==> after.cpu_arr.spec_index(c) == before.cpu_arr.spec_index(c),
        after.cpu_arr.spec_index(remote_cpu_id).value.lock_state_u() is Unlocked,
        !after.cpu_arr.spec_index(remote_cpu_id).value.being_killed(),
        after.cpu_arr.spec_index(remote_cpu_id).value.view().view().state is Idle,
        after.cpu_arr.spec_index(remote_cpu_id).value.view().view().current_prc is None,
        after.cpu_arr.spec_index(remote_cpu_id).value.view().view().current_thrd is None,
        after.cpu_arr.spec_index(remote_cpu_id).value.view().view().owning_ctn == before.cpu_arr.spec_index(remote_cpu_id).value.view().view().owning_ctn,
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: remote_cpu_id }),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { state: ThreadState::KILLED, trap_frame: after.thrd_mp.spec_index(thrd_ptr).view().trap_frame, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).view().trap_frame.view()
            == Some(if before.cpu_op.view().view()[remote_cpu_id as int] is User { before.cpu_regs.view().view()[remote_cpu_id as int] } else { before.cpu_trap_frame.view().view()[remote_cpu_id].value() }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        after.cpu_arr.spec_index(remote_cpu_id).value.view().view().current_pcid == KERNEL_DEFAULT_PCID,
    ensures
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                cpu_arr: pre.cpu_arr.update(remote_cpu_id as int, CpuU {
                    lock_state: LockStateU::Unlocked, being_killed: false, state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..pre.cpu_arr[remote_cpu_id as int]
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, fp: None, ..pre.thrd_mp.spec_index(thrd_ptr) }),
                cpu_tlb: cpu_tlb_to_u(*after),
                ..pre
            })
        }),
        kernel_u_cpu_tlbs_noncurrent_dropped(kernel_k_to_kernel_u(*after), kernel_k_to_kernel_u(*before).cpu_tlb, remote_cpu_id, KERNEL_DEFAULT_PCID),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr); thread_cpu_wf_thread_at(before.thrd_mp, before.cpu_arr, thrd_ptr);
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(remote_cpu_id as int, CpuU {
        lock_state: LockStateU::Unlocked, being_killed: false, state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..pre.cpu_arr[remote_cpu_id as int]
    }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, fp: None, ..pre.thrd_mp[thrd_ptr] }), t => {
        let c = before.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); thread_cpu_wf_thread_at(before.thrd_mp, before.cpu_arr, t); }
        if c != remote_cpu_id { vstd::map::axiom_map_remove_different(before.cpu_trap_frame.view().view(), c, remote_cpu_id); }
    });
    kernel_container_maps_unchanged_implies_u_container_map(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// The running thread `thrd_ptr` of `cpu_id` becomes a zombie with its frame back in its page, and `cpu_id` goes idle, with every lock as
/// at `before`; at most the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB entry is flushed, when `flushed_default_pcid`, and the cpu, now on
/// the default PCID, shows nothing under another PCID marked for a flush.
pub proof fn kernel_running_thread_to_zombie_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool)
    requires
        index_valid(NUM_CPUS, cpu_id),
        thread_cpu_wf(before.thrd_mp, before.cpu_arr),
        before.cpu_op.view().view().len() == NUM_CPUS,
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        before.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == Some(thrd_ptr),
        !(before.cpu_op.view().view()[cpu_id as int] is User),
        *after == (KernelK {
            cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, cpu_trap_frame: after.cpu_trap_frame, cpu_tlb: after.cpu_tlb, pcid_needflush: after.pcid_needflush,
            cpu_hw_cr3_pcid: after.cpu_hw_cr3_pcid, thrd_mp: after.thrd_mp, ctn_mp: after.ctn_mp, prc_mp: after.prc_mp, cpu_fp: after.cpu_fp, ..*before
        }),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)] before.ctn_mp.dom().contains(c) ==> after.ctn_mp.spec_index(c) == before.ctn_mp.spec_index(c),
        after.prc_mp.dom() == before.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==> after.prc_mp.spec_index(p) == before.prc_mp.spec_index(p),
        after.cpu_op.view().view() == before.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view().remove(cpu_id),
        after.cpu_fp.view().view() == if before.cpu_arr.spec_index(cpu_id).value.view().view().fp_on {
            before.cpu_fp.view().view().update(cpu_id as int, fp_init_state())
        } else { before.cpu_fp.view().view() },
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==> after.cpu_arr.spec_index(i) == before.cpu_arr.spec_index(i),
        after.cpu_arr.spec_index(cpu_id).value.lock_state_u() == before.cpu_arr.spec_index(cpu_id).value.lock_state_u(),
        after.cpu_arr.spec_index(cpu_id).value.being_killed() == before.cpu_arr.spec_index(cpu_id).value.being_killed(),
        ({
            let a = before.cpu_arr.spec_index(cpu_id).value.view().view();
            let b = after.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == CpuState::Idle
            &&& b.current_prc is None
            &&& b.current_thrd is None
            &&& b.current_pcid == KERNEL_DEFAULT_PCID
        }),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { state: ThreadState::ZOMBIE, trap_frame: after.thrd_mp.spec_index(thrd_ptr).view().trap_frame, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).view().trap_frame.view() == Some(before.cpu_trap_frame.view().view()[cpu_id].value()),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        after.cpu_tlb.view() == if flushed_default_pcid {
            before.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { before.cpu_tlb.view() },
        pcid_needflush_bits_unchanged_except(after.pcid_needflush, before.pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..pre.cpu_arr[cpu_id as int] }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, fp: None, ..pre.thrd_mp.spec_index(thrd_ptr) }),
                cpu_tlb: cpu_tlb_to_u(*after),
                ..pre
            })
        }),
        kernel_u_cpu_tlbs_noncurrent_dropped(kernel_k_to_kernel_u(*after), if flushed_default_pcid {
            kernel_k_to_kernel_u(*before).cpu_tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { kernel_k_to_kernel_u(*before).cpu_tlb }, cpu_id, KERNEL_DEFAULT_PCID),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, thrd_ptr);
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..pre.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::ZOMBIE, fp: None, ..pre.thrd_mp[thrd_ptr] }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); thread_cpu_wf_thread_at(before.thrd_mp, before.cpu_arr, t); }
    });
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp, c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
    });
    assert_maps_equal!(post.prc_mp, pre.prc_mp, p => { if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); } });
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// The zombie `thrd_ptr`, which no cpu runs and no queue holds, becomes killed, and changes the projection.
pub proof fn kernel_zombie_thread_killed_implies_u_step(before: &KernelK, after: &KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        *after == (KernelK { thrd_mp: after.thrd_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.spec_index(thrd_ptr).view().state is ZOMBIE,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread { state: ThreadState::KILLED, ..before.thrd_mp.spec_index(thrd_ptr).view() }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() == before.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        kernel_k_to_kernel_u(*after) == (KernelU {
            thrd_mp: kernel_k_to_kernel_u(*before).thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, ..kernel_k_to_kernel_u(*before).thrd_mp[thrd_ptr] }),
            ..kernel_k_to_kernel_u(*before)
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(after, thrd_ptr);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::KILLED, ..pre.thrd_mp[thrd_ptr] }), t => {
        if t != thrd_ptr && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); } else {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_container_maps_unchanged_implies_u_container_map(before, after);
    kernel_process_maps_unchanged_implies_u_process_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}
} // verus!

// ---- kill_victim_caller_cut.rs ----
verus! {
/// The thread `thrd_ptr`, waiting for a reply, leaving the process `prc_ptr`, which absorbs its quota, as a dangling thread without a
/// caller while its live caller `caller_ptr` is scheduled on shard `cpu_id` of its container with `callee_exited_result` changes only
/// that process, the two threads, and that shard.
pub proof fn kernel_thread_left_process_caller_woken_implies_u_step(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
)
    requires
        after.inv(),
        *after == (KernelK { prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, sched_mp: after.sched_mp, ..*before }),
        before.prc_mp.dom().contains(prc_ptr),
        before.thrd_mp.dom().contains(thrd_ptr),
        before.thrd_mp.dom().contains(caller_ptr),
        thrd_ptr != caller_ptr,
        after.prc_mp.unchanged_except(&before.prc_mp, prc_ptr),
        after.prc_mp.spec_index(prc_ptr).view() == (Process {
            quota_4k: (before.prc_mp.spec_index(prc_ptr).view().quota_4k + before.thrd_mp.spec_index(thrd_ptr).view().quota_4k) as usize,
            quota_2m: (before.prc_mp.spec_index(prc_ptr).view().quota_2m + before.thrd_mp.spec_index(thrd_ptr).view().quota_2m) as usize,
            quota_1g: (before.prc_mp.spec_index(prc_ptr).view().quota_1g + before.thrd_mp.spec_index(thrd_ptr).view().quota_1g) as usize,
            owned_thrds: after.prc_mp.spec_index(prc_ptr).view().owned_thrds, ..before.prc_mp.spec_index(prc_ptr).view()
        }),
        after.prc_mp.spec_index(prc_ptr).view().owned_thrds.view() == before.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().remove_value(thrd_ptr),
        after.prc_mp.spec_index(prc_ptr).view_rodata() == before.prc_mp.spec_index(prc_ptr).view_rodata(),
        after.prc_mp.spec_index(prc_ptr).view_ghost() == before.prc_mp.spec_index(prc_ptr).view_ghost(),
        after.prc_mp.spec_index(prc_ptr).locking_thread() == before.prc_mp.spec_index(prc_ptr).locking_thread(),
        after.prc_mp.spec_index(prc_ptr).being_killed() == before.prc_mp.spec_index(prc_ptr).being_killed(),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        before.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        before.thrd_mp.spec_index(caller_ptr).view().state is WAITING_REPLY,
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) && t != thrd_ptr && t != caller_ptr ==> {
            &&& after.thrd_mp.spec_index(t).view() == before.thrd_mp.spec_index(t).view()
            &&& after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread()
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
        },
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            state: ThreadState::DANGLING, caller: None, call_depth: Ghost(0), quota_4k: 0, quota_2m: 0, quota_1g: 0,
            prc_linkedlist_node: after.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node, ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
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
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let process = pre.prc_mp[prc_ptr];
            let thread = pre.thrd_mp[thrd_ptr];
            let caller = pre.thrd_mp[caller_ptr];
            let container = pre.ctn_mp[caller.owning_ctn];
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(caller_ptr)
            &&& pre.ctn_mp.dom().contains(caller.owning_ctn)
            &&& kernel_k_to_kernel_u(*after) == (KernelU {
                ctn_mp: pre.ctn_mp.insert(caller.owning_ctn, ContainerU {
                    run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
                }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
                    quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }).insert(caller_ptr, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
                }),
                ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_process_projection_at(before, prc_ptr); kernel_thread_projection_at(before, thrd_ptr); kernel_thread_projection_at(before, caller_ptr);
    let process = pre.prc_mp[prc_ptr];
    let thread = pre.thrd_mp[thrd_ptr];
    let caller = pre.thrd_mp[caller_ptr];
    let ctn_ptr = caller.owning_ctn;
    let container = pre.ctn_mp[ctn_ptr];
    assert(before.ctn_mp.dom().contains(ctn_ptr)) by { reveal(container_thread_wf); };
    kernel_container_projection_at(before, ctn_ptr);
    assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(prc_ptr, ProcessU {
        owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
        quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
    }), p => { if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); } });
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread })
        .insert(caller_ptr, ThreadU { state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
    });
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(ctn_ptr, ContainerU {
        run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
    }), c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
        reveal(container_scheduler_wf);
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Write-locking the thread `thrd_ptr`, or keeping it write-locked, by `cpu_id`, with nothing else changed, projects to that thread
/// write-locked by `cpu_id`.
pub proof fn kernel_thread_write_locked_implies_u_held(before: &KernelK, after: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        *after == (KernelK { thrd_mp: after.thrd_mp, ..*before }),
        before.thrd_mp.dom().contains(thrd_ptr),
        after.thrd_mp.unchanged_except(&before.thrd_mp, thrd_ptr),
        after.thrd_mp.spec_index(thrd_ptr).view() == before.thrd_mp.spec_index(thrd_ptr).view(),
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
        after.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
    ensures
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thrd_ptr),
        kernel_k_to_kernel_u(*after) == (KernelU {
            thrd_mp: kernel_k_to_kernel_u(*before).thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..kernel_k_to_kernel_u(*before).thrd_mp[thrd_ptr] }),
            ..kernel_k_to_kernel_u(*before)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, thrd_ptr);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[thrd_ptr] }), t => {
        if t != thrd_ptr && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); } else {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_container_maps_unchanged_implies_u_container_map(before, after);
    kernel_process_maps_unchanged_implies_u_process_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// The thread `thrd_ptr`, waiting for a reply without a caller, unlocked or write-held, leaving the process `prc_ptr`, which absorbs its
/// quota, as an unlocked dangling thread, with pages and 4K allocators changing only in what the projection hides, changes only that
/// process and that thread.
pub proof fn kernel_waiting_thread_left_process_implies_u_step(before: &KernelK, after: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        *after == (KernelK { prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, pg_arr: after.pg_arr, allc_4k_mp: after.allc_4k_mp, ..*before }),
        kernel_container_nonlock_fields_and_quotas_unchanged(before, after),
        before.prc_mp.dom().contains(prc_ptr),
        before.thrd_mp.dom().contains(thrd_ptr),
        after.prc_mp.unchanged_except(&before.prc_mp, prc_ptr),
        after.prc_mp.spec_index(prc_ptr).view() == (Process {
            quota_4k: (before.prc_mp.spec_index(prc_ptr).view().quota_4k + before.thrd_mp.spec_index(thrd_ptr).view().quota_4k) as usize,
            quota_2m: (before.prc_mp.spec_index(prc_ptr).view().quota_2m + before.thrd_mp.spec_index(thrd_ptr).view().quota_2m) as usize,
            quota_1g: (before.prc_mp.spec_index(prc_ptr).view().quota_1g + before.thrd_mp.spec_index(thrd_ptr).view().quota_1g) as usize,
            owned_thrds: after.prc_mp.spec_index(prc_ptr).view().owned_thrds, ..before.prc_mp.spec_index(prc_ptr).view()
        }),
        after.prc_mp.spec_index(prc_ptr).view().owned_thrds.view() == before.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().remove_value(thrd_ptr),
        after.prc_mp.spec_index(prc_ptr).view_rodata() == before.prc_mp.spec_index(prc_ptr).view_rodata(),
        after.prc_mp.spec_index(prc_ptr).view_ghost() == before.prc_mp.spec_index(prc_ptr).view_ghost(),
        after.prc_mp.spec_index(prc_ptr).locking_thread() == before.prc_mp.spec_index(prc_ptr).locking_thread(),
        after.prc_mp.spec_index(prc_ptr).being_killed() == before.prc_mp.spec_index(prc_ptr).being_killed(),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        before.thrd_mp.spec_index(thrd_ptr).view().state is WAITING_REPLY,
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) && t != thrd_ptr ==> {
            &&& after.thrd_mp.spec_index(t).view() == before.thrd_mp.spec_index(t).view()
            &&& after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread()
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
        },
        after.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            state: ThreadState::DANGLING, quota_4k: 0, quota_2m: 0, quota_1g: 0, prc_linkedlist_node: after.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node,
            ..before.thrd_mp.spec_index(thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        after.thrd_mp.spec_index(thrd_ptr).being_killed() == before.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let process = pre.prc_mp[prc_ptr];
            let thread = pre.thrd_mp[thrd_ptr];
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& kernel_k_to_kernel_u(*after) == (KernelU {
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
                    quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
                }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }),
                ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_process_projection_at(before, prc_ptr); kernel_thread_projection_at(before, thrd_ptr);
    let process = pre.prc_mp[prc_ptr];
    let thread = pre.thrd_mp[thrd_ptr];
    assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(prc_ptr, ProcessU {
        owned_thrds: process.owned_thrds.remove_value(thrd_ptr), quota_4k: (process.quota_4k + thread.quota_4k) as usize,
        quota_2m: (process.quota_2m + thread.quota_2m) as usize, quota_1g: (process.quota_1g + thread.quota_1g) as usize, ..process
    }), p => { if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); } });
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thrd_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..thread }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
    });
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp, c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Write-locking the threads `t1` and `t2`, or keeping them write-locked, by `cpu_id`, with pages and 4K allocators changing only in
/// what the projection hides and nothing else changed, projects to those two threads write-locked by `cpu_id`.
pub proof fn kernel_threads_write_locked_implies_u_held(before: &KernelK, after: &KernelK, cpu_id: CpuId, t1: RwLockThreadPtr, t2: RwLockThreadPtr)
    requires
        *after == (KernelK { thrd_mp: after.thrd_mp, pg_arr: after.pg_arr, allc_4k_mp: after.allc_4k_mp, ..*before }),
        kernel_container_nonlock_fields_and_quotas_unchanged(before, after),
        before.thrd_mp.dom().contains(t1),
        before.thrd_mp.dom().contains(t2),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) && t != t1 && t != t2 ==> after.thrd_mp.spec_index(t) == before.thrd_mp.spec_index(t),
        after.thrd_mp.spec_index(t1).view() == before.thrd_mp.spec_index(t1).view(),
        after.thrd_mp.spec_index(t1).being_killed() == before.thrd_mp.spec_index(t1).being_killed(),
        after.thrd_mp.spec_index(t1).wlocked_by_thread(cpu_id),
        after.thrd_mp.spec_index(t2).view() == before.thrd_mp.spec_index(t2).view(),
        after.thrd_mp.spec_index(t2).being_killed() == before.thrd_mp.spec_index(t2).being_killed(),
        after.thrd_mp.spec_index(t2).wlocked_by_thread(cpu_id),
    ensures
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(t1),
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(t2),
        kernel_k_to_kernel_u(*after) == (KernelU {
            thrd_mp: kernel_k_to_kernel_u(*before).thrd_mp.insert(t1, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..kernel_k_to_kernel_u(*before).thrd_mp[t1] })
                .insert(t2, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..kernel_k_to_kernel_u(*before).thrd_mp[t2] }),
            ..kernel_k_to_kernel_u(*before)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_thread_projection_at(before, t1); kernel_thread_projection_at(before, t2);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(t1, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[t1] })
        .insert(t2, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp[t2] }), t => {
            if t != t1 && t != t2 && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); } else {
            if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); }
            }
        });
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp, c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}
} // verus!
