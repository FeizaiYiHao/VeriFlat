use vstd::prelude::*;
use crate::*;
use super::syscall_schedule::ScheduleResult;

verus! {
/// The result of `syscall_schedule` from the state at entry: a cpu a killer marked goes idle at once without a state
/// change; a cpu whose running process and thread, if any, are alive switches to the live head of shard `cpu_id` of its container's
/// scheduler and carries that thread's pending IPC result; otherwise an Idle cpu stays Idle and a running
/// cpu continues.
pub open spec fn schedule_syscall_result(pre: KernelU, cpu_id: CpuId) -> ScheduleResult {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let queue = pre.ctn_mp.spec_index(cpu.owning_ctn).run_queues.spec_index(cpu_id as int);
    let next_thrd_ptr = queue.spec_index(0);
    if cpu.being_killed { ScheduleResult::Idle }
    else if (cpu.current_prc is Some ==> !pre.prc_mp.spec_index(cpu.current_prc->Some_0).being_killed && !pre.thrd_mp.spec_index(cpu.current_thrd->Some_0).being_killed)
        && queue.len() > 0 && !pre.thrd_mp.spec_index(next_thrd_ptr).being_killed {
        ScheduleResult::Switched { thrd_ptr: next_thrd_ptr, syscall_return: pre.thrd_mp.spec_index(next_thrd_ptr).pending_ret }
    } else if cpu.state is Idle { ScheduleResult::Idle }
    else { ScheduleResult::Continue }
}

/// Switches the CPU to the head of its scheduler shard and optionally requeues the previous thread there; a head of
/// another process than the CPU's current one also updates the affected PCID publication and TLB state.
#[verifier::opaque]
pub open spec fn scheduler_context_switch_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let old_cpu = cpu_before.view().view();
    let new_cpu = cpu_after.view().view();
    let previous = old_cpu.current_thrd;
    let next_prc_ptr = pre.thrd_mp.spec_index(next_thrd_ptr).view().owning_prc;
    let target = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view();
    let pcid = target.pcid;
    let dirty = cpu_before.view().tlb_dirty_map().spec_index(pcid);
    let same = old_cpu.current_prc == Some(next_prc_ptr);
    let flush = !same && (pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
        || (dirty is Some && (dirty->Some_0.prc_ptr != next_prc_ptr || dirty->Some_0.pt_ptr != target.pt_ptr)));
    let scheduler_before = pre.sched_mp.spec_index(sched_ptr);
    let scheduler_after = post.sched_mp.spec_index(sched_ptr);
    let shard_before = scheduler_before.shards.spec_index(cpu_id).view();
    let shard_after = scheduler_after.shards.spec_index(cpu_id).view();
    let queue_before = shard_before.view().queue;
    let queue_after = shard_after.view().queue;
    let next_node = pre.thrd_mp.spec_index(next_thrd_ptr).view().sched_linkedlist_node.addr();
    let needflush_before = pre.pcid_needflush.spec_index(cpu_id, pcid);
    let needflush_after = post.pcid_needflush.spec_index(cpu_id, pcid);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, sched_mp: post.sched_mp, thrd_mp: post.thrd_mp, cpu_tlb: post.cpu_tlb,
        cpu_trap_frame: post.cpu_trap_frame, ..pre
    })
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().insert(cpu_id, post.cpu_trap_frame.view().view().spec_index(cpu_id))
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).addr() == pre.thrd_mp.spec_index(next_thrd_ptr).view().trap_frame.addr()
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == pre.thrd_mp.spec_index(next_thrd_ptr).view().trap_frame.view()->Some_0
    &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
    &&& (forall|c: CpuId| #![trigger pre.cpu_arr.spec_index(c)] #![trigger post.cpu_arr.spec_index(c)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_arr.spec_index(c) == pre.cpu_arr.spec_index(c))
    &&& cpu_after.is_init() == cpu_before.is_init()
    &&& cpu_after.view_rodata() == cpu_before.view_rodata()
    &&& cpu_after.view_ghost() == cpu_before.view_ghost()
    &&& cpu_after.being_killed() == cpu_before.being_killed()
    &&& cpu_after.killer_info() == cpu_before.killer_info()
    &&& cpu_after.locking_thread() == cpu_before.locking_thread()
    &&& new_cpu == if same { CpuView { current_thrd: Some(next_thrd_ptr), ..old_cpu } } else {
        CpuView {
            state: CpuState::Running, current_prc: Some(next_prc_ptr),
            current_thrd: Some(next_thrd_ptr), current_pt: Some(target.pt_ptr),
            current_cr3: target.cr3, current_pcid: pcid, prc_depth: target.depth,
            tlb_dirty_map: new_cpu.tlb_dirty_map, ..old_cpu
        }
    }
    &&& cpu_after.view().wf()
    &&& cpu_after.view().kernel_call_perm() == cpu_before.view().kernel_call_perm()
    &&& cpu_after.view().tlb_dirty_map() == if same { cpu_before.view().tlb_dirty_map() } else {
        cpu_before.view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { prc_ptr: next_prc_ptr, pt_ptr: target.pt_ptr }))
    }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& (forall|ptr: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(ptr)] #![trigger post.thrd_mp.spec_index(ptr)] pre.thrd_mp.dom().contains(ptr) ==> {
        let before = pre.thrd_mp.spec_index(ptr);
        let after = post.thrd_mp.spec_index(ptr);
        &&& post.thrd_mp.view().spec_index(ptr).is_init() == pre.thrd_mp.view().spec_index(ptr).is_init()
        &&& post.thrd_mp.view().spec_index(ptr).addr() == pre.thrd_mp.view().spec_index(ptr).addr()
        &&& after.view().temp_allc_cache_1g == before.view().temp_allc_cache_1g
        &&& after.view().edp_descriptors == before.view().edp_descriptors
        &&& (ptr != next_thrd_ptr && previous != Some(ptr) ==> after == before)
        &&& (ptr == next_thrd_ptr || previous == Some(ptr) ==> {
            &&& after.is_init() == before.is_init()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == before.view_ghost()
            &&& after.being_killed() == before.being_killed()
            &&& after.locking_thread() == before.locking_thread()
            &&& after.view() == (Thread {
                state: if ptr == next_thrd_ptr { ThreadState::RUNNING { cpu_id } } else { ThreadState::SCHEDULED { cpu_id } },
                last_cpu: if ptr == next_thrd_ptr { cpu_id } else { before.view().last_cpu }, pending_ret: None, trap_frame: after.view().trap_frame, temp_allc_cache_1g: after.view().temp_allc_cache_1g,
                sched_linkedlist_node: after.view().sched_linkedlist_node, ..before.view()
            })
            &&& after.view().sched_linkedlist_node.addr() == before.view().sched_linkedlist_node.addr()
            &&& after.view().sched_linkedlist_node.is_init() == (ptr == next_thrd_ptr)
            &&& after.view().trap_frame.addr() == before.view().trap_frame.addr()
            &&& (ptr == next_thrd_ptr ==> after.view().trap_frame.is_none())
            &&& (previous == Some(ptr) ==> after.view().trap_frame.is_some() && after.view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value()))
        })
    })
    &&& post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr)
    &&& scheduler_after.owning_ctn == scheduler_before.owning_ctn
    &&& scheduler_after.shards.entries_unchanged_except(&scheduler_before.shards, cpu_id)
    &&& shard_after.is_init() == shard_before.is_init()
    &&& shard_after.view_rodata() == shard_before.view_rodata()
    &&& shard_after.view_ghost() == shard_before.view_ghost()
    &&& shard_after.being_killed() == shard_before.being_killed()
    &&& shard_after.locking_thread() == shard_before.locking_thread()
    &&& queue_after.view() == match previous { Some(prev) => queue_before.view().skip(1).push(prev), None => queue_before.view().skip(1) }
    &&& queue_after.length as int == queue_before.length as int - 1 + if previous is Some { 1int } else { 0int }
    &&& queue_after.map() == match previous {
        Some(prev) => queue_before.map().remove(next_node).insert(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr(), prev),
        None => queue_before.map().remove(next_node),
    }
    &&& queue_after.dom() == match previous {
        Some(prev) => queue_before.dom().remove(next_node).insert(pre.thrd_mp.spec_index(prev).view().sched_linkedlist_node.addr()),
        None => queue_before.dom().remove(next_node),
    }
    &&& needflush_after.view().index() == needflush_before.view().index()
    &&& needflush_after.is_init() == needflush_before.is_init()
    &&& needflush_after.view_rodata() == needflush_before.view_rodata()
    &&& needflush_after.view_ghost() == needflush_before.view_ghost()
    &&& needflush_after.being_killed() == needflush_before.being_killed()
    &&& needflush_after.locking_thread() == needflush_before.locking_thread()
    &&& needflush_after.view() == (PcidNeedFlush { needflush: same && needflush_before.view().needflush, ..needflush_before.view() })
    &&& (forall|c: CpuId, p: Pcid| #![trigger pre.pcid_needflush.spec_index(c, p)] #![trigger post.pcid_needflush.spec_index(c, p)]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
    &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu()
    &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == if same { pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() } else { (target.cr3, pcid) }
    &&& (forall|c: CpuId| #![trigger pre.cpu_hw_cr3_pcid.spec_index(c as int)] #![trigger post.cpu_hw_cr3_pcid.spec_index(c as int)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid.spec_index(c as int) == pre.cpu_hw_cr3_pcid.spec_index(c as int))
    &&& post.cpu_tlb.view() == if flush { pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))) } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flush { pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))) } else { pre.cpu_tlb.structure_caches() }
    &&& flush ==> single_tlb_subset_of_present_pagetable(post.cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pt_ptr))
    &&& flush ==> single_structure_cache_subset_of_present_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target.pt_ptr))
    &&& (forall|c: CpuId, p: Pcid| #![trigger pre.cpu_tlb.spec_index((c, p))] #![trigger post.cpu_tlb.spec_index((c, p))]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && !(flush && c == cpu_id && p == pcid) ==> post.cpu_tlb.spec_index((c, p)) == pre.cpu_tlb.spec_index((c, p)))
}

/// The cpu is not Off and shard `cpu_id` of its container's scheduler is non-empty with a live SCHEDULED head of that
/// container; a thread the cpu runs is live, RUNNING on it, differs from the head, and belongs to the cpu's live current
/// process. The cpu, the head, and any current thread and process are unlocked.
#[verifier::opaque]
pub open spec fn schedule_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    let next_thrd_ptr = container.run_queues.spec_index(cpu_id as int).spec_index(0);
    let next_thread = old_u.thrd_mp.spec_index(next_thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& !(cpu.state is Off)
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& container.run_queues.spec_index(cpu_id as int).len() > 0
    &&& old_u.thrd_mp.dom().contains(next_thrd_ptr)
    &&& next_thread.lock_state is Unlocked
    &&& !next_thread.being_killed
    &&& next_thread.state is SCHEDULED
    &&& next_thread.owning_ctn == cpu.owning_ctn
    &&& old_u.prc_mp.dom().contains(next_thread.owning_prc)
    &&& cpu.current_prc is Some == cpu.current_thrd is Some
    &&& (cpu.current_thrd is Some ==> {
        let prev_thrd_ptr = cpu.current_thrd->Some_0;
        let prc_ptr = cpu.current_prc->Some_0;
        let prev_thread = old_u.thrd_mp.spec_index(prev_thrd_ptr);
        &&& prev_thrd_ptr != next_thrd_ptr
        &&& old_u.thrd_mp.dom().contains(prev_thrd_ptr)
        &&& prev_thread.lock_state is Unlocked
        &&& !prev_thread.being_killed
        &&& prev_thread.state == (ThreadState::RUNNING { cpu_id })
        &&& prev_thread.owning_prc == prc_ptr
        &&& old_u.prc_mp.dom().contains(prc_ptr)
        &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
        &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
    })
}

/// User-visible scheduler switch step: `cpu_id` runs the head of shard `cpu_id` of its container's
/// scheduler, the previous thread is requeued at that shard's tail, and at most one PCID TLB entry is flushed: the next
/// thread's process's, only when that process is not the one running on `cpu_id`.
pub open spec fn schedule_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, flushed_pcid: Option<Pcid>) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    kernel_u_context_switch_changed(old_u, new_u, cpu_id, old_u.ctn_mp.spec_index(cpu.owning_ctn).run_queues.spec_index(cpu_id as int).spec_index(0), flushed_pcid)
}

/// Complete trace of one scheduling call: the switch step when it switched, a stutter otherwise.
#[verifier::opaque]
pub open spec fn schedule_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, switched: bool, flushed_pcid: Option<Pcid>) -> bool {
    if switched {
        &&& trace.len() == 1
        &&& trace.spec_index(0).old_u == pre
        &&& trace.spec_index(0).new_u == post
        &&& schedule_step_pre(pre, cpu_id)
        &&& schedule_step(pre, post, cpu_id, flushed_pcid)
    } else {
        &&& trace.len() == 0
        &&& post == pre
    }
}

/// The result and the complete trace of `syscall_schedule`, given the PCID that a switch flushes.
pub open spec fn schedule_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, ret: ScheduleResult, flushed_pcid: Option<Pcid>) -> bool {
    &&& schedule_syscall_trace(trace, pre, post, cpu_id, ret is Switched, flushed_pcid)
    &&& ret == schedule_syscall_result(pre, cpu_id)
}

/// What `syscall_schedule` ensures: `schedule_syscall_spec` on the projected states with the PCID that a switch flushes. It
/// switches exactly when the cpu, its process and thread, and the head of its run-queue shard are unmarked; on a switch the head
/// runs with its saved registers and pending return value and the previous thread goes to the shard's tail; otherwise the cpu is
/// unchanged; no other cpu changes.
pub open spec fn schedule_syscall_ensures(pre: &KernelK, post: &KernelK, trace: Seq<KernelStep>, cpu_id: CpuId, ret: ScheduleResult) -> bool {
    &&& schedule_syscall_spec(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), trace, cpu_id, ret,
        if ret is Switched { context_switch_flushed_pcid(*pre, cpu_id, ret->Switched_thrd_ptr) } else { None })
    &&& (ret is Switched) == {
        let cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
        let sched_ptr = pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr;
        let queue = scheduler_shards_of(pre.sched_mp.spec_index(sched_ptr)).spec_index(cpu_id as int);
        &&& !pre.cpu_arr.spec_index(cpu_id).view().being_killed()
        &&& (cpu.current_prc is Some ==> !pre.prc_mp.spec_index(cpu.current_prc->Some_0).being_killed() && !pre.thrd_mp.spec_index(cpu.current_thrd->Some_0).being_killed())
        &&& queue.len() > 0
        &&& !pre.thrd_mp.spec_index(queue.spec_index(0)).being_killed()
    }
    &&& ret is Idle ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Idle || pre.cpu_arr.spec_index(cpu_id).view().being_killed()
    &&& ret is Continue ==> post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
    &&& !(ret is Switched) ==> post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view()
    &&& forall|other_cpu: CpuId| #![trigger post.cpu_arr.spec_index(other_cpu)]
        index_valid(NUM_CPUS, other_cpu) && other_cpu != cpu_id ==> post.cpu_arr.spec_index(other_cpu).view().view().view() == pre.cpu_arr.spec_index(other_cpu).view().view().view()
    &&& ret is Switched ==> {
        let next_thrd_ptr = ret->Switched_thrd_ptr;
        let cpu = pre.cpu_arr.spec_index(cpu_id).view().view().view();
        let sched_ptr = pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr;
        let shards = scheduler_shards_of(pre.sched_mp.spec_index(sched_ptr));
        let queue = shards.spec_index(cpu_id as int);
        &&& next_thrd_ptr == queue.spec_index(0)
        &&& post.cpu_arr.spec_index(cpu_id).view().view().view().state is Running
        &&& post.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(next_thrd_ptr)
        &&& post.thrd_mp.spec_index(next_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
        &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == pre.thrd_mp.spec_index(next_thrd_ptr).view().trap_frame.view()->Some_0
        &&& ret->Switched_syscall_return == pre.thrd_mp.spec_index(next_thrd_ptr).view().pending_ret
        &&& post.thrd_mp.spec_index(next_thrd_ptr).view().pending_ret is None
        &&& scheduler_shards_of(post.sched_mp.spec_index(sched_ptr)) == shards.update(cpu_id as int, match cpu.current_thrd { Some(ptr) => queue.skip(1).push(ptr), None => queue.skip(1) })
        &&& (cpu.current_thrd is Some ==> {
            let prev_thrd_ptr = cpu.current_thrd->Some_0;
            &&& post.thrd_mp.spec_index(prev_thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id })
            &&& post.thrd_mp.spec_index(prev_thrd_ptr).view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value())
        })
    }
}
}
