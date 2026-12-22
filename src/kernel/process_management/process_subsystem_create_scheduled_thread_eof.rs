use vstd::prelude::*;
use crate::*;

verus! {
#[verifier::opaque]
pub open spec fn process_subsystem_create_scheduled_thread_eof_transition_framing(
    pre_process: ProcessLockedMap, post_process: ProcessLockedMap,
    pre_thread: ThreadLockedMap, post_thread: ThreadLockedMap,
    pre_scheduler: SchedulerUnLockedMap, post_scheduler: SchedulerUnLockedMap,
    pre_lctx: &LocalContext, post_lctx: &LocalContext,
    pg_ptr: PagePtr, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, thread_value: Thread, process_node_addr: usize, sched_node_addr: usize,
) -> bool {
    &&& post_process.dom() == pre_process.dom()
    &&& post_process.unchanged_except(&pre_process, prc_ptr)
    &&& post_process.spec_index(prc_ptr).view() == (Process { owned_thrds: post_process.spec_index(prc_ptr).view().owned_thrds, state: Ghost(ProcessState::Running), ..pre_process.spec_index(prc_ptr).view() })
    &&& post_process.spec_index(prc_ptr).view().owned_thrds.view() == pre_process.spec_index(prc_ptr).view().owned_thrds.view().push(pg_ptr)
    &&& post_process.spec_index(prc_ptr).view().owned_thrds.dom() == pre_process.spec_index(prc_ptr).view().owned_thrds.dom().insert(process_node_addr)
    &&& post_process.spec_index(prc_ptr).view().owned_thrds.map() == pre_process.spec_index(prc_ptr).view().owned_thrds.map().insert(process_node_addr, pg_ptr)
    &&& post_process.spec_index(prc_ptr).view_rodata() == pre_process.spec_index(prc_ptr).view_rodata()
    &&& post_process.spec_index(prc_ptr).view_ghost() == pre_process.spec_index(prc_ptr).view_ghost()
    &&& post_process.spec_index(prc_ptr).locking_thread() == pre_process.spec_index(prc_ptr).locking_thread()
    &&& post_process.spec_index(prc_ptr).being_killed() == pre_process.spec_index(prc_ptr).being_killed()
    &&& forall|ptr: RwLockProcessPtr| #![trigger post_process.spec_index(ptr)] pre_process.dom().contains(ptr) && ptr != prc_ptr ==> post_process.spec_index(ptr) == pre_process.spec_index(ptr)
    &&& post_thread.dom() =~= pre_thread.dom().insert(pg_ptr)
    &&& post_thread.spec_index(pg_ptr).view() == thread_value
    &&& thread_value.sched_linkedlist_node.addr() == thread_scheduler_node_addr(pg_ptr)
    &&& thread_value.prc_linkedlist_node.addr() == thread_process_node_addr(pg_ptr)
    &&& thread_value.edp_linkedlist_node.addr() == thread_endpoint_node_addr(pg_ptr)
    &&& thread_value.trap_frame.addr() == thread_trap_frame_addr(pg_ptr)
    &&& thread_value.fp_area.addr() == thread_fp_area_addr(pg_ptr)
    &&& post_thread.spec_index(pg_ptr).is_init()
    &&& !post_thread.spec_index(pg_ptr).being_killed()
    &&& post_thread.spec_index(staging_thrd_ptr).view() == (Thread { quota_4k: post_thread.spec_index(staging_thrd_ptr).view().quota_4k,
        temp_allc_cache_4k: post_thread.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k, ..pre_thread.spec_index(staging_thrd_ptr).view() })
    &&& post_thread.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() == pre_thread.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view().remove(pg_ptr)
    &&& post_thread.spec_index(staging_thrd_ptr).view().quota_4k == pre_thread.spec_index(staging_thrd_ptr).view().quota_4k - 1
    &&& post_thread.spec_index(staging_thrd_ptr).locking_thread() == pre_thread.spec_index(staging_thrd_ptr).locking_thread()
    &&& post_thread.spec_index(staging_thrd_ptr).being_killed() == pre_thread.spec_index(staging_thrd_ptr).being_killed()
    &&& post_thread.spec_index(staging_thrd_ptr).killer_info() == pre_thread.spec_index(staging_thrd_ptr).killer_info()
    &&& post_thread.spec_index(staging_thrd_ptr).view_ghost() == pre_thread.spec_index(staging_thrd_ptr).view_ghost()
    &&& forall|ptr: RwLockThreadPtr| #![trigger post_thread.spec_index(ptr)] pre_thread.dom().contains(ptr) && ptr != staging_thrd_ptr ==> post_thread.spec_index(ptr) == pre_thread.spec_index(ptr)
    &&& post_scheduler.unchanged_except(&pre_scheduler, sched_ptr)
    &&& post_scheduler.spec_index(sched_ptr).owning_ctn == pre_scheduler.spec_index(sched_ptr).owning_ctn
    &&& post_scheduler.spec_index(sched_ptr).shards.entries_unchanged_except(&pre_scheduler.spec_index(sched_ptr).shards, cpu_id)
    &&& post_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.view() == pre_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.view().push(pg_ptr)
    &&& post_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.dom() == pre_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.dom().insert(sched_node_addr)
    &&& post_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.map() == pre_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.map().insert(sched_node_addr, pg_ptr)
    &&& post_scheduler.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread() == pre_scheduler.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()
    &&& post_scheduler.spec_index(sched_ptr).shards.spec_index(cpu_id).view().being_killed() == pre_scheduler.spec_index(sched_ptr).shards.spec_index(cpu_id).view().being_killed()
    &&& scheduler_shards_of(post_scheduler.spec_index(sched_ptr))
        == scheduler_shards_of(pre_scheduler.spec_index(sched_ptr)).update(cpu_id as int, scheduler_shards_of(pre_scheduler.spec_index(sched_ptr))[cpu_id as int].push(pg_ptr))
    &&& post_lctx.cpu_id() == pre_lctx.cpu_id()
    &&& post_lctx.thread_id() == pre_lctx.thread_id()
    &&& post_lctx.lock_phase() is Release
    &&& typed_lock_maps_inserted(pre_lctx, post_lctx, KernelObjId::Thread(pg_ptr), TypedHeldLock { lock_id: post_thread.lock_id_by_key(pg_ptr), mode: TypedLockMode::Write })
}

} // verus!
