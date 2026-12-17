use vstd::prelude::*;
use crate::*;

verus! {
/// Schedules the caller `thrd_ptr` serves on shard `cpu_id` of the caller's scheduler with `result` and drops the callee's caller
/// link, call depth and callers record. Shared by reply, exit and kill.
#[verifier::opaque]
pub open spec fn wake_waiting_reply_caller_eof_transition_framing(
    pre: KernelK, post: KernelK, thrd_ptr: RwLockThreadPtr, caller_thrd_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, result: RetValueType,
) -> bool {
    &&& post == (KernelK { thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..pre })
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|key: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(key)] #![trigger post.thrd_mp.spec_index(key)]
        #![trigger pre.thrd_mp.spec_index(key).view().temp_allc_cache_2m] #![trigger post.thrd_mp.spec_index(key).view().temp_allc_cache_2m]
        #![trigger pre.thrd_mp.spec_index(key).view().temp_allc_cache_1g] #![trigger post.thrd_mp.spec_index(key).view().temp_allc_cache_1g]
        pre.thrd_mp.dom().contains(key) ==> {
            let before = pre.thrd_mp.spec_index(key);
            let after = post.thrd_mp.spec_index(key);
            &&& after.view().temp_allc_cache_2m == before.view().temp_allc_cache_2m
            &&& after.view().temp_allc_cache_1g == before.view().temp_allc_cache_1g
            &&& !(key == thrd_ptr || key == caller_thrd_ptr) ==> after == before
        }
    &&& {
        let before = pre.thrd_mp.spec_index(thrd_ptr);
        let after = post.thrd_mp.spec_index(thrd_ptr);
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.killer_info() == before.killer_info()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.view() == (Thread { caller: None, call_depth: Ghost(0), ..before.view() })
    }
    &&& {
        let before = pre.thrd_mp.spec_index(caller_thrd_ptr);
        let after = post.thrd_mp.spec_index(caller_thrd_ptr);
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.killer_info() == before.killer_info()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.view() == (Thread {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(result),
            sched_linkedlist_node: after.view().sched_linkedlist_node, ..before.view()
        })
        &&& after.view().sched_linkedlist_node.addr() == before.view().sched_linkedlist_node.addr()
        &&& !after.view().sched_linkedlist_node.is_init()
    }
    &&& post.sched_mp.dom() == pre.sched_mp.dom()
    &&& forall|key: RwLockSchedulerPtr| #![trigger pre.sched_mp.spec_index(key)] #![trigger post.sched_mp.spec_index(key)]
        pre.sched_mp.dom().contains(key) && key != sched_ptr ==> post.sched_mp.spec_index(key) == pre.sched_mp.spec_index(key)
    &&& {
        let before = pre.sched_mp.spec_index(sched_ptr);
        let after = post.sched_mp.spec_index(sched_ptr);
        let shard_before = before.shards.spec_index(cpu_id).view();
        let shard_after = after.shards.spec_index(cpu_id).view();
        let node_addr = pre.thrd_mp.spec_index(caller_thrd_ptr).view().sched_linkedlist_node.addr();
        &&& after.owning_ctn == before.owning_ctn
        &&& after.shards.entries_unchanged_except(&before.shards, cpu_id)
        &&& shard_after.is_init() == shard_before.is_init()
        &&& shard_after.view().queue.view() == shard_before.view().queue.view().push(caller_thrd_ptr)
        &&& shard_after.view().queue.length as int == shard_before.view().queue.length as int + 1
        &&& shard_after.view().queue.map() == shard_before.view().queue.map().insert(node_addr, caller_thrd_ptr)
        &&& shard_after.view().queue.dom() == shard_before.view().queue.dom().insert(node_addr)
    }
}
} // verus!
