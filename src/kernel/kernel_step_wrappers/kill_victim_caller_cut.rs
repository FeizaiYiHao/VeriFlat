use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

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
        reveal(container_thread_wf); reveal(container_scheduler_wf);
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
