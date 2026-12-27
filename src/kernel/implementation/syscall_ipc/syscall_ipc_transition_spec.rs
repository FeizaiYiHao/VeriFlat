use vstd::prelude::*;
use crate::*;

verus! {
/// Blocks the running caller on the write-held endpoint and idles its cpu on the default page table; no other object
/// changes.
#[verifier::opaque]
pub(super) open spec fn ipc_block_current_eof_transition_framing(
    pre: KernelK, post: KernelK, cpu_id: CpuId, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, default_cr3: PageTableRoot,
) -> bool {
    let thread_before = pre.thrd_mp.spec_index(current_thrd_ptr);
    let thread_after = post.thrd_mp.spec_index(current_thrd_ptr);
    let endpoint_before = pre.edp_mp.spec_index(edp_ptr);
    let endpoint_after = post.edp_mp.spec_index(edp_ptr);
    let node = thread_after.view().edp_linkedlist_node.addr();
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let flush_before = pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID);
    let flush_after = post.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID);
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid,
        cpu_trap_frame: post.cpu_trap_frame, cpu_fp: post.cpu_fp, ..pre
    })
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_fp.view().view() == if cpu_before.view().view().fp_on { pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state()) } else { pre.cpu_fp.view().view() }
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, current_thrd_ptr)
    &&& thread_after.locking_thread() == thread_before.locking_thread()
    &&& thread_after.being_killed() == thread_before.being_killed()
    &&& thread_after.view_ghost() == thread_before.view_ghost()
    &&& thread_after.view().non_ipc_fields_unchanged(&thread_before.view())
    &&& thread_after.view().caller == thread_before.view().caller
    &&& thread_after.view().syscall_progress == thread_before.view().syscall_progress
    &&& thread_after.view().callee == thread_before.view().callee
    &&& thread_after.view().pending_ret == thread_before.view().pending_ret
    &&& thread_after.view().state == waiting_state
    &&& thread_after.view().blocking_edp_ptr == Some(edp_ptr)
    &&& thread_after.view().blocking_edp_idx == Some(edp_idx)
    &&& thread_after.view().ipc_payload == payload
    &&& thread_after.view().trap_frame.is_some()
    &&& thread_after.view().trap_frame.addr() == thread_before.view().trap_frame.addr()
    &&& thread_after.view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view()[cpu_id].value())
    &&& thread_after.view().fp_area.addr() == thread_before.view().fp_area.addr()
    &&& thread_before.view().uses_fp ==> thread_after.view().fp_area.valid() && thread_after.view().fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int)
    &&& !thread_before.view().uses_fp ==> thread_after.view().fp_area == thread_before.view().fp_area
    &&& post.edp_mp.unchanged_except(&pre.edp_mp, edp_ptr)
    &&& endpoint_after.is_init() == endpoint_before.is_init()
    &&& endpoint_after.view_rodata() == endpoint_before.view_rodata()
    &&& endpoint_after.view_ghost() == endpoint_before.view_ghost()
    &&& endpoint_after.locking_thread() == endpoint_before.locking_thread()
    &&& endpoint_after.being_killed() == endpoint_before.being_killed()
    &&& endpoint_after.view().queue.wf()
    &&& endpoint_after.view().queue.ctn_depth == endpoint_before.view().queue.ctn_depth
    &&& endpoint_after.view().queue.lock_minor() == endpoint_before.view().queue.lock_minor()
    &&& endpoint_after.view().queue.length as int == endpoint_before.view().queue.length as int + 1
    &&& endpoint_after.view().queue.dom() == endpoint_before.view().queue.dom().insert(node)
    &&& endpoint_after.view().rf_counter == endpoint_before.view().rf_counter
    &&& endpoint_after.view().owning_thrds == endpoint_before.view().owning_thrds
    &&& endpoint_after.view().owning_ctn == endpoint_before.view().owning_ctn
    &&& endpoint_after.view().queue.view() == endpoint_before.view().queue.view().push(current_thrd_ptr)
    &&& endpoint_after.view().queue.map() == endpoint_before.view().queue.map().insert(node, current_thrd_ptr)
    &&& !endpoint_before.view().queue.map().dom().contains(node)
    &&& endpoint_after.view().queue_state == if endpoint_before.view().queue.length == 0 {
        match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
    } else {
        endpoint_before.view().queue_state
    }
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id)
    &&& cpu_after.is_init()
    &&& cpu_after.view().wf()
    &&& cpu_after.locking_thread() == cpu_before.locking_thread()
    &&& cpu_after.being_killed() == cpu_before.being_killed()
    &&& cpu_after.killer_info() == cpu_before.killer_info()
    &&& cpu_after.view_rodata() == cpu_before.view_rodata()
    &&& cpu_after.view_ghost() == cpu_before.view_ghost()
    &&& cpu_after.view().kernel_call_perm() == cpu_before.view().kernel_call_perm()
    &&& cpu_after.view().view() == (CpuView {
        state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None, current_cr3: default_cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false, ..cpu_before.view().view()
    })
    &&& post.cpu_tlb.view() == if flush_before.view().needflush { pre.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }) } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flush_before.view().needflush {
        pre.cpu_tlb.structure_caches().insert((cpu_id, KERNEL_DEFAULT_PCID), post.cpu_tlb.structure_cache((cpu_id, KERNEL_DEFAULT_PCID)))
    } else { pre.cpu_tlb.structure_caches() }
    &&& forall|c: CpuId, p: Pcid| #![trigger post.cpu_tlb.spec_index((c, p))] #![trigger pre.cpu_tlb.spec_index((c, p))]
        index_valid(NUM_CPUS, c) && pcid_valid(p) ==> post.cpu_tlb.spec_index((c, p)) == if flush_before.view().needflush && c == cpu_id && p == KERNEL_DEFAULT_PCID {
            SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }
        } else { pre.cpu_tlb.spec_index((c, p)) }
    &&& flush_after.view() == (PcidNeedFlush { needflush: false, ..flush_before.view() })
    &&& flush_after.is_init()
    &&& flush_after.locking_thread() == flush_before.locking_thread()
    &&& flush_after.view_ghost() == flush_before.view_ghost()
    &&& flush_after.view_rodata() == flush_before.view_rodata()
    &&& flush_after.being_killed() == flush_before.being_killed()
    &&& post.pcid_needflush.entries_unchanged_except(&pre.pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID)
    &&& post.cpu_hw_cr3_pcid[cpu_id as int].view() == (default_cr3, KERNEL_DEFAULT_PCID)
    &&& post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == pre.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu()
    &&& forall|c: CpuId| #![trigger post.cpu_hw_cr3_pcid[c as int]] #![trigger pre.cpu_hw_cr3_pcid[c as int]]
        index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid[c as int] == pre.cpu_hw_cr3_pcid[c as int]
}

/// Dequeues the endpoint waiter and schedules it on `wake_cpu_id`; no other object changes.
#[verifier::opaque]
pub(super) open spec fn ipc_schedule_waiting_peer_eof_transition_framing(
    pre: KernelK, post: KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId, peer_result: RetValueType, thread_id: LockThreadId,
) -> bool {
    &&& post.pt_mp == pre.pt_mp
    &&& post.pt_lower == pre.pt_lower
    &&& post.it_mp == pre.it_mp
    &&& post.irt == pre.irt
    &&& post.pg_arr == pre.pg_arr
    &&& post.ctn_mp == pre.ctn_mp
    &&& post.prc_mp == pre.prc_mp
    &&& post.cpu_arr == pre.cpu_arr
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.cpu_hw_cr3_pcid == pre.cpu_hw_cr3_pcid
    &&& post.pcid_allc_mp == pre.pcid_allc_mp
    &&& post.pcid_counters_mp == pre.pcid_counters_mp
    &&& post.allc_4k_mp == pre.allc_4k_mp
    &&& post.allc_2m_mp == pre.allc_2m_mp
    &&& post.allc_1g_mp == pre.allc_1g_mp
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& cpu_op_unchanged_or_wake_raised(pre.cpu_op.view(), post.cpu_op.view(), wake_cpu_id)
    &&& post.cpu_regs == pre.cpu_regs
    &&& post.cpu_trap_frame == pre.cpu_trap_frame
    &&& post.cpu_fp == pre.cpu_fp
    &&& post.cpu_tlb == pre.cpu_tlb
    &&& post.iommu_tlb == pre.iommu_tlb
    &&& post.rt_ctn == pre.rt_ctn
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|key: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(key)] #![trigger post.thrd_mp.spec_index(key)]
        #![trigger pre.thrd_mp.spec_index(key).view().temp_allc_cache_2m] #![trigger post.thrd_mp.spec_index(key).view().temp_allc_cache_2m]
        #![trigger pre.thrd_mp.spec_index(key).view().temp_allc_cache_1g] #![trigger post.thrd_mp.spec_index(key).view().temp_allc_cache_1g]
        pre.thrd_mp.dom().contains(key) ==> {
            let before = pre.thrd_mp.spec_index(key);
            let after = post.thrd_mp.spec_index(key);
            &&& post.thrd_mp.view().spec_index(key).is_init() == pre.thrd_mp.view().spec_index(key).is_init()
            &&& post.thrd_mp.view().spec_index(key).addr() == pre.thrd_mp.view().spec_index(key).addr()
            &&& after.view().temp_allc_cache_2m == before.view().temp_allc_cache_2m
            &&& after.view().temp_allc_cache_1g == before.view().temp_allc_cache_1g
            &&& !(key == peer_thrd_ptr) ==> after == before
        }
    &&& {
        let before = pre.thrd_mp.spec_index(peer_thrd_ptr);
        let after = post.thrd_mp.spec_index(peer_thrd_ptr);
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.view() == Thread { state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_edp_ptr: None, blocking_edp_idx: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(peer_result),
            edp_linkedlist_node: after.view().edp_linkedlist_node, sched_linkedlist_node: after.view().sched_linkedlist_node, ..before.view() }
        &&& after.view().edp_linkedlist_node.addr() == before.view().edp_linkedlist_node.addr()
        &&& after.view().sched_linkedlist_node.addr() == before.view().sched_linkedlist_node.addr()
        &&& after.view().edp_linkedlist_node.is_init()
        &&& !after.view().sched_linkedlist_node.is_init()
    }
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& forall|key: RwLockEndpointPtr| #![trigger pre.edp_mp.spec_index(key)] #![trigger post.edp_mp.spec_index(key)] pre.edp_mp.dom().contains(key) ==> {
        let before = pre.edp_mp.spec_index(key);
        let after = post.edp_mp.spec_index(key);
        &&& post.edp_mp.view().spec_index(key).is_init() == pre.edp_mp.view().spec_index(key).is_init()
        &&& post.edp_mp.view().spec_index(key).addr() == pre.edp_mp.view().spec_index(key).addr()
        &&& !(key == edp_ptr) ==> after == before
    }
    &&& {
        let before = pre.edp_mp.spec_index(edp_ptr);
        let after = post.edp_mp.spec_index(edp_ptr);
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.view() == Endpoint { queue: after.view().queue, ..before.view() }
        &&& after.view().queue.ctn_depth == before.view().queue.ctn_depth
        &&& after.view().queue.lock_minor() == before.view().queue.lock_minor()
        &&& after.view().queue.view() == before.view().queue.view().skip(1)
        &&& after.view().queue.length as int == before.view().queue.length as int - 1
        &&& after.view().queue.map() == before.view().queue.map().remove(pre.thrd_mp.spec_index(peer_thrd_ptr).view().edp_linkedlist_node.addr())
        &&& after.view().queue.dom() == before.view().queue.dom().remove(pre.thrd_mp.spec_index(peer_thrd_ptr).view().edp_linkedlist_node.addr())
    }
    &&& post.sched_mp.dom() == pre.sched_mp.dom()
    &&& forall|key: RwLockSchedulerPtr| #![trigger pre.sched_mp.spec_index(key)] #![trigger post.sched_mp.spec_index(key)] pre.sched_mp.dom().contains(key) ==> {
        let before = pre.sched_mp.spec_index(key);
        let after = post.sched_mp.spec_index(key);
        &&& post.sched_mp.view().spec_index(key).is_init() == pre.sched_mp.view().spec_index(key).is_init()
        &&& post.sched_mp.view().spec_index(key).addr() == pre.sched_mp.view().spec_index(key).addr()
        &&& !(key == peer_sched_ptr) ==> after == before
    }
    &&& {
        let before = pre.sched_mp.spec_index(peer_sched_ptr);
        let after = post.sched_mp.spec_index(peer_sched_ptr);
        let shard_before = before.shards.spec_index(wake_cpu_id).view();
        let shard_after = after.shards.spec_index(wake_cpu_id).view();
        &&& after.owning_ctn == before.owning_ctn
        &&& after.shards.entries_unchanged_except(&before.shards, wake_cpu_id)
        &&& shard_after.is_init() == shard_before.is_init()
        &&& shard_after.view_rodata() == shard_before.view_rodata()
        &&& shard_after.view_ghost() == shard_before.view_ghost()
        &&& shard_after.being_killed() == shard_before.being_killed()
        &&& shard_after.locking_thread() is Write
        &&& shard_after.locking_thread()->Write_thrd_id == thread_id
        &&& shard_after.view().queue.view() == shard_before.view().queue.view().push(peer_thrd_ptr)
        &&& shard_after.view().queue.length as int == shard_before.view().queue.length as int + 1
        &&& shard_after.view().queue.map() == shard_before.view().queue.map().insert(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr(), peer_thrd_ptr)
        &&& shard_after.view().queue.dom() == shard_before.view().queue.dom().insert(pre.thrd_mp.spec_index(peer_thrd_ptr).view().sched_linkedlist_node.addr())
        &&& scheduler_shards_of(after) == scheduler_shards_of(before).update(wake_cpu_id as int, scheduler_shards_of(before)[wake_cpu_id as int].push(peer_thrd_ptr))
    }
}
} // verus!
