use vstd::prelude::*;
use crate::*;

verus! {
/// Dequeues and schedules the endpoint waiter and, on success, moves the Off
/// CPU between the source and target CPU sets, preserving PCID and hardware cr3/pcid word.
#[verifier::opaque]
pub(super) open spec fn ipc_cpu_rendezvous_eof_transition_framing(
    pre: KernelK, post: KernelK, peer_thrd_ptr: RwLockThreadPtr,
    edp_ptr: RwLockEndpointPtr, peer_sched_ptr: RwLockSchedulerPtr, wake_cpu_id: CpuId,
    source_container: RwLockContainerPtr, target_container: RwLockContainerPtr,
    source_cpu_set: RwLockCpuSetPtr, target_cpu_set: RwLockCpuSetPtr,
    transfer_cpu_id: CpuId, transferred: bool, peer_result: RetValueType, thread_id: LockThreadId,
) -> bool {
    &&& post.pt_mp == pre.pt_mp
    &&& post.pt_lower == pre.pt_lower
    &&& post.it_mp == pre.it_mp
    &&& post.irt == pre.irt
    &&& post.pg_arr == pre.pg_arr
    &&& post.ctn_mp == pre.ctn_mp
    &&& post.prc_mp == pre.prc_mp
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.cpu_hw_cr3_pcid == pre.cpu_hw_cr3_pcid
    &&& post.pcid_allc_mp == pre.pcid_allc_mp
    &&& post.pcid_cnt_mp == pre.pcid_cnt_mp
    &&& post.allc_4k_mp == pre.allc_4k_mp
    &&& post.allc_2m_mp == pre.allc_2m_mp
    &&& post.allc_1g_mp == pre.allc_1g_mp
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_op == pre.cpu_op
    &&& post.cpu_regs == pre.cpu_regs
    &&& post.cpu_trap_frame == pre.cpu_trap_frame
    &&& post.cpu_tlb == pre.cpu_tlb
    &&& post.iommu_tlb == pre.iommu_tlb
    &&& post.rt_ctn == pre.rt_ctn
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
    &&& forall|cpu_i: CpuId| #![trigger pre.cpu_arr.spec_index(cpu_i)] #![trigger post.cpu_arr.spec_index(cpu_i)]
        index_valid(NUM_CPUS, cpu_i) && (!transferred || cpu_i != transfer_cpu_id) ==> post.cpu_arr.spec_index(cpu_i) == pre.cpu_arr.spec_index(cpu_i)
    &&& transferred ==> {
        let before = pre.cpu_arr.spec_index(transfer_cpu_id).view();
        let after = post.cpu_arr.spec_index(transfer_cpu_id).view();
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& !before.locked()
        &&& after.view_ghost() is Some
        &&& after.view().kernel_call_perm() == before.view().kernel_call_perm()
        &&& after.being_killed() == before.being_killed() && !after.being_killed()
        &&& after.locking_thread() is Write
        &&& after.locking_thread()->Write_thread_id == thread_id
        &&& after.view().view() == CpuView { owning_container: target_container, container_depth: pre.ctn_mp.spec_index(target_container).view_rodata().view().depth, ..before.view().view() }
        &&& after.view().wf()
    }
    &&& post.cpu_set_mp.dom() == pre.cpu_set_mp.dom()
    &&& forall|key: RwLockCpuSetPtr| #![trigger pre.cpu_set_mp.spec_index(key)] #![trigger post.cpu_set_mp.spec_index(key)] pre.cpu_set_mp.dom().contains(key) ==> {
        let before = pre.cpu_set_mp.spec_index(key);
        let after = post.cpu_set_mp.spec_index(key);
        &&& !(key == source_cpu_set || key == target_cpu_set) ==> after == before
        &&& (key == source_cpu_set || key == target_cpu_set) ==> {
            &&& after.is_init() == before.is_init()
            &&& after.view_rodata() == before.view_rodata()
            &&& after.view_ghost() == before.view_ghost()
            &&& after.being_killed() == before.being_killed()
            &&& after.locking_thread() is Write
            &&& after.locking_thread()->Write_thread_id == thread_id
            &&& after.view().owning_container == before.view().owning_container
            &&& after.view().container_depth == before.view().container_depth
            &&& !transferred ==> after.view().owned_cpus == before.view().owned_cpus
            &&& transferred ==> {
                &&& after.view().owned_cpus.view() == if key == source_cpu_set { before.view().owned_cpus.view().remove(transfer_cpu_id) } else { before.view().owned_cpus.view().insert(transfer_cpu_id) }
                &&& after.view().owned_cpus.off_view() == if key == source_cpu_set { before.view().owned_cpus.off_view().remove(transfer_cpu_id) } else { before.view().owned_cpus.off_view().insert(transfer_cpu_id) }
                &&& after.view().owned_cpus.data.view() == before.view().owned_cpus.data.view().update(transfer_cpu_id as int, key == target_cpu_set)
                &&& after.view().owned_cpus.off.view() == before.view().owned_cpus.off.view().update(transfer_cpu_id as int, key == target_cpu_set)
                &&& after.view().owned_cpus.len as int == before.view().owned_cpus.len as int + if key == source_cpu_set { -1int } else { 1int }
            }
        }
    }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|key: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(key)] #![trigger post.thrd_mp.spec_index(key)]
        #![trigger pre.thrd_mp.spec_index(key).view().temp_alloc_cache_2m] #![trigger post.thrd_mp.spec_index(key).view().temp_alloc_cache_2m]
        #![trigger pre.thrd_mp.spec_index(key).view().temp_alloc_cache_1g] #![trigger post.thrd_mp.spec_index(key).view().temp_alloc_cache_1g]
        pre.thrd_mp.dom().contains(key) ==> {
            let before = pre.thrd_mp.spec_index(key);
            let after = post.thrd_mp.spec_index(key);
            &&& post.thrd_mp.view().spec_index(key).is_init() == pre.thrd_mp.view().spec_index(key).is_init()
            &&& post.thrd_mp.view().spec_index(key).addr() == pre.thrd_mp.view().spec_index(key).addr()
            &&& after.view().temp_alloc_cache_2m == before.view().temp_alloc_cache_2m
            &&& after.view().temp_alloc_cache_1g == before.view().temp_alloc_cache_1g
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
        &&& after.view() == Thread { state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_endpoint_ptr: None, blocking_endpoint_index: None, ipc_payload: IpcPayload::Empty, error_code: Some(peer_result),
            endpoint_linkedlist_node: after.view().endpoint_linkedlist_node, scheduler_linkedlist_node: after.view().scheduler_linkedlist_node, ..before.view() }
        &&& after.view().endpoint_linkedlist_node.addr() == before.view().endpoint_linkedlist_node.addr()
        &&& after.view().scheduler_linkedlist_node.addr() == before.view().scheduler_linkedlist_node.addr()
        &&& after.view().endpoint_linkedlist_node.is_init()
        &&& !after.view().scheduler_linkedlist_node.is_init()
    }
    &&& post.ep_mp.dom() == pre.ep_mp.dom()
    &&& forall|key: RwLockEndpointPtr| #![trigger pre.ep_mp.spec_index(key)] #![trigger post.ep_mp.spec_index(key)] pre.ep_mp.dom().contains(key) ==> {
        let before = pre.ep_mp.spec_index(key);
        let after = post.ep_mp.spec_index(key);
        &&& post.ep_mp.view().spec_index(key).is_init() == pre.ep_mp.view().spec_index(key).is_init()
        &&& post.ep_mp.view().spec_index(key).addr() == pre.ep_mp.view().spec_index(key).addr()
        &&& !(key == edp_ptr) ==> after == before
    }
    &&& {
        let before = pre.ep_mp.spec_index(edp_ptr);
        let after = post.ep_mp.spec_index(edp_ptr);
        &&& after.is_init() == before.is_init()
        &&& after.view_rodata() == before.view_rodata()
        &&& after.view_ghost() == before.view_ghost()
        &&& after.being_killed() == before.being_killed()
        &&& after.locking_thread() == before.locking_thread()
        &&& after.view() == Endpoint { queue: after.view().queue, ..before.view() }
        &&& after.view().queue.container_depth == before.view().queue.container_depth
        &&& after.view().queue.lock_minor() == before.view().queue.lock_minor()
        &&& after.view().queue.view() == before.view().queue.view().skip(1)
        &&& after.view().queue.length as int == before.view().queue.length as int - 1
        &&& after.view().queue.map() == before.view().queue.map().remove(pre.thrd_mp.spec_index(peer_thrd_ptr).view().endpoint_linkedlist_node.addr())
        &&& after.view().queue.dom() == before.view().queue.dom().remove(pre.thrd_mp.spec_index(peer_thrd_ptr).view().endpoint_linkedlist_node.addr())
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
        &&& after.owning_container == before.owning_container
        &&& after.shards.entries_unchanged_except(&before.shards, wake_cpu_id)
        &&& shard_after.is_init() == shard_before.is_init()
        &&& shard_after.view_rodata() == shard_before.view_rodata()
        &&& shard_after.view_ghost() == shard_before.view_ghost()
        &&& shard_after.being_killed() == shard_before.being_killed()
        &&& shard_after.locking_thread() is Write
        &&& shard_after.locking_thread()->Write_thread_id == thread_id
        &&& shard_after.view().queue.view() == shard_before.view().queue.view().push(peer_thrd_ptr)
        &&& shard_after.view().queue.length as int == shard_before.view().queue.length as int + 1
        &&& shard_after.view().queue.map() == shard_before.view().queue.map().insert(pre.thrd_mp.spec_index(peer_thrd_ptr).view().scheduler_linkedlist_node.addr(), peer_thrd_ptr)
        &&& shard_after.view().queue.dom() == shard_before.view().queue.dom().insert(pre.thrd_mp.spec_index(peer_thrd_ptr).view().scheduler_linkedlist_node.addr())
    }
}
}
