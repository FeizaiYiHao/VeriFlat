use vstd::prelude::*;
use crate::*;

verus! {
/// The write-held thread `victim_ptr`, waiting for a reply or killed, leaves the write-held marked process `prc_ptr`,
/// which absorbs its quota, and takes back its process node; a thread waiting for a reply becomes a dangling thread.
#[verifier::opaque]
pub(crate) open spec fn kill_leave_process_eof_transition_framing(
    pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, victim_ptr: RwLockThreadPtr,
) -> bool {
    let process = pre.prc_mp.spec_index(prc_ptr);
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let node_addr = victim.view().prc_linkedlist_node.addr();
    let after_process = post.prc_mp.spec_index(prc_ptr);
    let after_victim = post.thrd_mp.spec_index(victim_ptr);
    &&& post == (KernelK { prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..pre })
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p).view().owned_thrds.view()]
        pre.prc_mp.dom().contains(p) && p != prc_ptr ==> post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
    &&& after_process.is_init() == process.is_init()
    &&& after_process.view_rodata() == process.view_rodata()
    &&& after_process.view_ghost() == process.view_ghost()
    &&& after_process.being_killed() == process.being_killed()
    &&& after_process.killer_info() == process.killer_info()
    &&& after_process.locking_thread() == process.locking_thread()
    &&& after_process.view() == (Process {
        quota_4k: (process.view().quota_4k + victim.view().quota_4k) as usize, quota_2m: (process.view().quota_2m + victim.view().quota_2m) as usize,
        quota_1g: (process.view().quota_1g + victim.view().quota_1g) as usize, owned_thrds: after_process.view().owned_thrds, ..process.view()
    })
    &&& after_process.view().owned_thrds.view() == process.view().owned_thrds.view().remove_value(victim_ptr)
    &&& after_process.view().owned_thrds.dom() == process.view().owned_thrds.dom().remove(node_addr)
    &&& after_process.view().owned_thrds.map() == process.view().owned_thrds.map().remove(node_addr)
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) && t != victim_ptr ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    &&& after_victim.is_init() == victim.is_init()
    &&& after_victim.view_rodata() == victim.view_rodata()
    &&& after_victim.view_ghost() == victim.view_ghost()
    &&& after_victim.being_killed() == victim.being_killed()
    &&& after_victim.killer_info() == victim.killer_info()
    &&& after_victim.locking_thread() == victim.locking_thread()
    &&& after_victim.view() == (Thread {
        state: if victim.view().state is WAITING_REPLY { ThreadState::DANGLING } else { victim.view().state }, quota_4k: 0, quota_2m: 0, quota_1g: 0,
        prc_linkedlist_node: after_victim.view().prc_linkedlist_node, ..victim.view()
    })
    &&& after_victim.view().prc_linkedlist_node.is_init()
    &&& after_victim.view().prc_linkedlist_node.addr() == node_addr
}

/// The write-held marked thread `victim_ptr` scheduled on shard `shard` of `sched_ptr` leaves the shard and becomes
/// killed.
#[verifier::opaque]
pub(crate) open spec fn kill_dequeue_scheduled_eof_transition_framing(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, sched_ptr: RwLockSchedulerPtr, shard: CpuId) -> bool {
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let after_victim = post.thrd_mp.spec_index(victim_ptr);
    let node_addr = victim.view().sched_linkedlist_node.addr();
    let before = pre.sched_mp.spec_index(sched_ptr);
    let after = post.sched_mp.spec_index(sched_ptr);
    &&& post == (KernelK { sched_mp: post.sched_mp, thrd_mp: post.thrd_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, victim_ptr)
    &&& after_victim.is_init() == victim.is_init()
    &&& after_victim.view_rodata() == victim.view_rodata()
    &&& after_victim.view_ghost() == victim.view_ghost()
    &&& after_victim.being_killed() == victim.being_killed()
    &&& after_victim.killer_info() == victim.killer_info()
    &&& after_victim.locking_thread() == victim.locking_thread()
    &&& after_victim.view() == (Thread { state: ThreadState::KILLED, pending_ret: None, sched_linkedlist_node: after_victim.view().sched_linkedlist_node, ..victim.view() })
    &&& after_victim.view().sched_linkedlist_node.is_init()
    &&& after_victim.view().sched_linkedlist_node.addr() == node_addr
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr)
    &&& after.owning_ctn == before.owning_ctn
    &&& after.shards.entries_unchanged_except(&before.shards, shard)
    &&& after.shards.spec_index(shard).view().locking_thread() == before.shards.spec_index(shard).view().locking_thread()
    &&& after.shards.spec_index(shard).view().being_killed() == before.shards.spec_index(shard).view().being_killed()
    &&& after.shard(shard).queue.view() == before.shard(shard).queue.view().remove_value(victim_ptr)
    &&& after.shard(shard).queue.map() == before.shard(shard).queue.map().remove(node_addr)
    &&& after.shard(shard).queue.dom() == before.shard(shard).queue.dom().remove(node_addr)
    &&& scheduler_shards_of(after) == scheduler_shards_of(before).update(shard as int, scheduler_shards_of(before)[shard as int].remove_value(victim_ptr))
}

/// The write-held marked thread `victim_ptr` waiting in the queue of the write-held endpoint `edp_ptr` leaves the
/// queue and becomes killed.
#[verifier::opaque]
pub(crate) open spec fn kill_dequeue_endpoint_eof_transition_framing(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr) -> bool {
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let after_victim = post.thrd_mp.spec_index(victim_ptr);
    let node_addr = victim.view().edp_linkedlist_node.addr();
    let before = pre.edp_mp.spec_index(edp_ptr);
    let after = post.edp_mp.spec_index(edp_ptr);
    &&& post == (KernelK { edp_mp: post.edp_mp, thrd_mp: post.thrd_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, victim_ptr)
    &&& after_victim.is_init() == victim.is_init()
    &&& after_victim.view_rodata() == victim.view_rodata()
    &&& after_victim.view_ghost() == victim.view_ghost()
    &&& after_victim.being_killed() == victim.being_killed()
    &&& after_victim.killer_info() == victim.killer_info()
    &&& after_victim.locking_thread() == victim.locking_thread()
    &&& after_victim.view() == (Thread {
        state: ThreadState::KILLED, blocking_edp_ptr: None, blocking_edp_idx: None, edp_linkedlist_node: after_victim.view().edp_linkedlist_node, ..victim.view()
    })
    &&& after_victim.view().edp_linkedlist_node.is_init()
    &&& after_victim.view().edp_linkedlist_node.addr() == node_addr
    &&& post.edp_mp.unchanged_except(&pre.edp_mp, edp_ptr)
    &&& after.is_init() == before.is_init()
    &&& after.view_rodata() == before.view_rodata()
    &&& after.view_ghost() == before.view_ghost()
    &&& after.being_killed() == before.being_killed()
    &&& after.locking_thread() == before.locking_thread()
    &&& after.view().queue.view() == before.view().queue.view().remove_value(victim_ptr)
    &&& after.view().queue.map() == before.view().queue.map().remove(node_addr)
    &&& after.view().queue.dom() == before.view().queue.dom().remove(node_addr)
    &&& after.view().queue.ctn_depth == before.view().queue.ctn_depth
    &&& after.view().queue.lock_minor() == before.view().queue.lock_minor()
    &&& after.view() == (Endpoint { queue: after.view().queue, ..before.view() })
}

/// The write-held marked zombie `victim_ptr`, which no cpu runs and no queue holds, becomes killed.
#[verifier::opaque]
pub(crate) open spec fn kill_zombie_victim_eof_transition_framing(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr) -> bool {
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let after_victim = post.thrd_mp.spec_index(victim_ptr);
    &&& post == (KernelK { thrd_mp: post.thrd_mp, ..pre })
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, victim_ptr)
    &&& after_victim.is_init() == victim.is_init()
    &&& after_victim.view_rodata() == victim.view_rodata()
    &&& after_victim.view_ghost() == victim.view_ghost()
    &&& after_victim.being_killed() == victim.being_killed()
    &&& after_victim.killer_info() == victim.killer_info()
    &&& after_victim.locking_thread() == victim.locking_thread()
    &&& after_victim.view() == (Thread { state: ThreadState::KILLED, ..victim.view() })
}

/// The write-held remote cpu `remote_cpu_id` is marked with `killer_info`; nothing else changes.
#[verifier::opaque]
pub(crate) open spec fn kill_mark_running_victim_cpu_eof_transition_framing(pre: KernelK, post: KernelK, remote_cpu_id: CpuId, killer_info: KillerInfo) -> bool {
    let before = pre.cpu_arr.spec_index(remote_cpu_id).view();
    let after = post.cpu_arr.spec_index(remote_cpu_id).view();
    &&& post == (KernelK { cpu_arr: post.cpu_arr, ..pre })
    &&& post.cpu_arr.inv()
    &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
    &&& post.cpu_arr.unchanged_except(&pre.cpu_arr, remote_cpu_id)
    &&& after.is_init() == before.is_init()
    &&& after.locking_thread() == before.locking_thread()
    &&& after.view_rodata() == before.view_rodata()
    &&& after.view_ghost() == before.view_ghost()
    &&& after.killer_info() == Some(killer_info)
}

/// The write-held marked remote cpu `remote_cpu_id` running the write-held marked thread `victim_ptr` is forced from running to
/// idle and unmarked: the cpu loads the default page table with the default PCID and goes idle, its running state becomes
/// Idle, its trap-frame slot is emptied, and the thread becomes killed with that slot's frame (the hardware registers if the
/// cpu was in user mode).
#[verifier::opaque]
pub(crate) open spec fn kill_cpu_to_idle_eof_transition_framing(pre: KernelK, post: KernelK, victim_ptr: RwLockThreadPtr, remote_cpu_id: CpuId, default_cr3: PageTableRoot) -> bool {
    let victim = pre.thrd_mp.spec_index(victim_ptr);
    let after_victim = post.thrd_mp.spec_index(victim_ptr);
    let before = pre.cpu_arr.spec_index(remote_cpu_id).view();
    let after = post.cpu_arr.spec_index(remote_cpu_id).view();
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, cpu_op: post.cpu_op, cpu_trap_frame: post.cpu_trap_frame, thrd_mp: post.thrd_mp, cpu_fp: post.cpu_fp, ..pre
    })
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view().update(remote_cpu_id as int, fp_init_state())
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(remote_cpu_id as int, CpuOpState::Idle)
    &&& post.cpu_op.view().store_buffers() == pre.cpu_op.view().store_buffers().insert(remote_cpu_id, Set::<PendingStore>::empty())
    &&& post.cpu_op.view().interrupts() == pre.cpu_op.view().interrupts()
    &&& post.cpu_op.view().halt_decided() == pre.cpu_op.view().halt_decided()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(remote_cpu_id)
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, victim_ptr)
    &&& after_victim.is_init() == victim.is_init()
    &&& after_victim.view_rodata() == victim.view_rodata()
    &&& after_victim.view_ghost() == victim.view_ghost()
    &&& after_victim.being_killed() == victim.being_killed()
    &&& after_victim.killer_info() == victim.killer_info()
    &&& after_victim.locking_thread() == victim.locking_thread()
    &&& after_victim.view() == (Thread { state: ThreadState::KILLED, trap_frame: after_victim.view().trap_frame, ..victim.view() })
    &&& after_victim.view().trap_frame.is_some()
    &&& after_victim.view().trap_frame.addr() == victim.view().trap_frame.addr()
    &&& after_victim.view().trap_frame.view()
        == Some(if pre.cpu_op.view().view()[remote_cpu_id as int] is User { pre.cpu_regs.view().view()[remote_cpu_id as int] } else { pre.cpu_trap_frame.view().view()[remote_cpu_id].value() })
    &&& post.cpu_arr.inv()
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, remote_cpu_id)
    &&& after.is_init()
    &&& after.view().wf()
    &&& after.locking_thread() == before.locking_thread()
    &&& !after.being_killed()
    &&& after.view_rodata() == before.view_rodata()
    &&& after.view_ghost() == before.view_ghost()
    &&& after.view().kernel_call_perm() == before.view().kernel_call_perm()
    &&& after.view().view() == (CpuView {
        state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None, current_cr3: default_cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false,
        ..before.view().view()
    })
    &&& post.cpu_hw_cr3_pcid[remote_cpu_id as int].inv()
    &&& post.cpu_hw_cr3_pcid[remote_cpu_id as int].view() == (default_cr3, KERNEL_DEFAULT_PCID)
    &&& post.cpu_hw_cr3_pcid[remote_cpu_id as int].owner_cpu() == pre.cpu_hw_cr3_pcid[remote_cpu_id as int].owner_cpu()
    &&& forall|c: CpuId| #![trigger post.cpu_hw_cr3_pcid[c as int]] index_valid(NUM_CPUS, c) && c != remote_cpu_id ==> post.cpu_hw_cr3_pcid[c as int] == pre.cpu_hw_cr3_pcid[c as int]
}
} // verus!
